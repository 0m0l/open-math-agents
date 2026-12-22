import OMAStatements.S_mo_487625

namespace OMA.S_mo_487625

/-! ### Part 1: `I_1` Picard-Lefschetz Monodromy -/

private theorem part1 :
    (∀ p : int2AbGrp.Carrier, i1Monodromy.toFun (i1MonodromyInv.toFun p) = p ∧
      i1MonodromyInv.toFun (i1Monodromy.toFun p) = p) ∧
    (∀ a b : Int, i1Incl.toFun a = i1Incl.toFun b → a = b) ∧
    (∀ p : int2AbGrp.Carrier, i1Delta.toFun p = int2AbGrp.zero ↔ ∃ a : Int, i1Incl.toFun a = p) ∧
    (∀ p : int2AbGrp.Carrier, i1Proj.toFun p = intAbGrp.zero ↔ ∃ q : int2AbGrp.Carrier, i1Delta.toFun q = p) ∧
    (∀ b : Int, ∃ p : int2AbGrp.Carrier, i1Proj.toFun p = b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    cases p with
    | mk a b =>
      constructor <;> apply Prod.ext <;> dsimp [i1Monodromy, i1MonodromyInv] <;> omega
  · intro a b h
    exact congrArg Prod.fst h
  · intro p
    cases p with
    | mk a b =>
      constructor
      · intro h
        have hb : b = 0 := congrArg Prod.fst h
        subst hb
        exact ⟨a, rfl⟩
      · rintro ⟨a', ha'⟩
        have hb : 0 = b := congrArg Prod.snd ha'
        subst hb
        rfl
  · intro p
    cases p with
    | mk a b =>
      constructor
      · intro h
        have hb : b = 0 := h
        subst hb
        exact ⟨(0, a), rfl⟩
      · rintro ⟨q, hq⟩
        have hb : 0 = b := congrArg Prod.snd hq
        exact hb.symm
  · intro b
    exact ⟨(0, b), rfl⟩

/-! ### Part 2 & 3: Abelian Group Helpers, Mayer-Vietoris, and Kodaira Exponential -/

private theorem abGrp_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem abGrp_add_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add]

private theorem abGrp_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply abGrp_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, abGrp_add_zero]

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply abGrp_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, abGrp_add_neg, abHom_map_zero, abGrp_add_neg]

private theorem part2 {H1BStar H1UStar H2B H2U H2BStar : AbGrp}
    (MV : MayerVietorisDisk H1BStar H1UStar H2B H2U H2BStar)
    (hsurj : ∀ y : H1UStar.Carrier, ∃ z : H1BStar.Carrier, MV.res.toFun z = y)
    (hU : H2U.IsTrivial) (hBStar : H2BStar.IsTrivial) : H2B.IsTrivial := by
  intro x
  have h1 : MV.r1.toFun x = H2U.zero := hU _
  have h2 : MV.r2.toFun x = H2BStar.zero := hBStar _
  rcases (MV.exact_at_H2B x).mp ⟨h1, h2⟩ with ⟨y, hy⟩
  rcases hsurj y with ⟨z, hz⟩
  rw [← hy, ← hz, MV.delta_comp_res]

private theorem part3 {H1O H1J H2Lam H2O : AbGrp} (E : ExpExactSeq H1O H1J H2Lam H2O)
    (h1 : H1O.IsTrivial) (h2 : H2O.IsTrivial) :
    E.conn.IsIso ∧ (H2Lam.IsTrivial → H1J.IsTrivial) := by
  have hiso : E.conn.IsIso := by
    constructor
    · intro x y hxy
      have hdiff : E.conn.toFun (H1J.add x (H1J.neg y)) = H2Lam.zero := by
        rw [E.conn.map_add, abHom_map_neg, hxy, abGrp_add_neg]
      rcases (E.exact_at_H1J _).mp hdiff with ⟨a, ha⟩
      have ha0 : a = H1O.zero := h1 a
      rw [ha0, abHom_map_zero] at ha
      have h3 := congrArg (fun t => H1J.add t y) ha.symm
      rw [H1J.add_assoc, H1J.neg_add, abGrp_add_zero, H1J.zero_add] at h3
      exact h3
    · intro b
      exact (E.exact_at_H2Lam b).mp (h2 _)
  refine ⟨hiso, fun hLam x => ?_⟩
  apply hiso.1
  rw [hLam (E.conn.toFun x), abHom_map_zero]

/-! ### Part 4: Concrete non-vacuous Mayer-Vietoris & Exponential datum -/

private def unitAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add := fun _ => rfl

private theorem part4 :
    ∃ (H2B H2U H2BStar H1O H1J H2O : AbGrp),
      Nonempty (MayerVietorisDisk intAbGrp intAbGrp H2B H2U H2BStar) ∧
      Nonempty (ExpExactSeq H1O H1J H2B H2O) ∧
      H2U.IsTrivial ∧ H2BStar.IsTrivial ∧ H1O.IsTrivial ∧ H2O.IsTrivial := by
  refine ⟨unitAbGrp, unitAbGrp, unitAbGrp, unitAbGrp, unitAbGrp, unitAbGrp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{
      res := { toFun := fun x => x, map_add := fun _ _ => rfl }
      delta := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      r1 := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      r2 := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      exact_at_H2B := fun _ => ⟨fun _ => ⟨intAbGrp.zero, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      delta_comp_res := fun _ => rfl }⟩
  · exact ⟨{
      expMap := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      conn := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      incl := { toFun := fun _ => (), map_add := fun _ _ => rfl }
      exact_at_H1J := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
      exact_at_H2Lam := fun _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩ }⟩
  · intro x; cases x; rfl
  · intro x; cases x; rfl
  · intro x; cases x; rfl
  · intro x; cases x; rfl

/-! ### Part 5: CommRing0 Helpers and Formal Implicit Function Theorem (Hensel Lifting) -/

private theorem ring_add_zero (R : CommRing0) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg (R : CommRing0) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add]

private theorem ring_mul_one (R : CommRing0) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRing0) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_add_left_cancel (R : CommRing0) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_mul_zero (R : CommRing0) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (R : CommRing0) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_neg (R : CommRing0) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (a := R.mul a b)
  rw [← R.left_distrib, ring_add_neg, ring_mul_zero, ring_add_neg]

private theorem ringSum_ext (R : CommRing0) (k : Nat) (f g : Nat → R.Carrier)
    (h : ∀ i, i < k → f i = g i) : ringSum R k f = ringSum R k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ringSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem ringSum_shift (R : CommRing0) (k : Nat) (f : Nat → R.Carrier) :
    ringSum R (k + 1) f = R.add (f 0) (ringSum R k (fun i => f (i + 1))) := by
  induction k with
  | zero => simp only [ringSum, R.zero_add, ring_add_zero]
  | succ k ih =>
    rw [ringSum, ih, ringSum, R.add_assoc]

private theorem ringNsmul_mul (R : CommRing0) (k : Nat) (a b : R.Carrier) :
    R.mul (ringNsmul R k a) b = ringNsmul R k (R.mul a b) := by
  induction k with
  | zero => simp only [ringNsmul, ring_zero_mul]
  | succ k ih => simp only [ringNsmul, ring_right_distrib, ih]

private theorem polyDeriv0Aux_succ (R : CommRing0) :
    ∀ (k : Nat) (cs : PolyFPS R) (y0 : R.Carrier),
      polyDeriv0Aux R (k + 1) cs y0 =
      R.add (R.mul (ringPow R y0 k) (polyEval0 R cs y0))
            (R.mul y0 (polyDeriv0Aux R k cs y0))
  | _, [], _ => by
    simp only [polyDeriv0Aux, polyEval0, ring_mul_zero, R.zero_add]
  | 0, c :: cs, y0 => by
    simp only [polyDeriv0Aux, polyEval0, ringNsmul, Nat.zero_add, Nat.sub_self, ringPow,
      R.zero_add, R.one_mul, ring_mul_one, ring_zero_mul]
    have ih := polyDeriv0Aux_succ R 1 cs y0
    rw [ih]
    simp only [ringPow, R.one_mul]
    rw [← R.add_assoc]
  | k + 1, c :: cs, y0 => by
    simp only [polyDeriv0Aux, polyEval0, Nat.add_sub_cancel]
    have ih := polyDeriv0Aux_succ R (k + 2) cs y0
    rw [ih]
    have h1 : R.mul (ringNsmul R (k + 2) (c 0)) (ringPow R y0 (k + 1)) =
        R.add (R.mul (ringPow R y0 (k + 1)) (c 0))
              (R.mul y0 (R.mul (ringNsmul R (k + 1) (c 0)) (ringPow R y0 k))) := by
      rw [ringNsmul, ring_right_distrib, R.add_comm, R.mul_comm (c 0) (ringPow R y0 (k + 1))]
      congr 1
      rw [ringPow, R.mul_comm y0, R.mul_assoc]
    rw [h1, R.left_distrib, R.left_distrib]
    -- Rearrange: (A + B) + (C + D) = (A + C') + (B + D) where C = C'
    have hC : R.mul (ringPow R y0 (k + 2)) (polyEval0 R cs y0) =
        R.mul (ringPow R y0 (k + 1)) (R.mul y0 (polyEval0 R cs y0)) := by
      simp only [ringPow]
      rw [R.mul_assoc]
    rw [hC]
    -- Abelian group rearrangement (A + B) + (C + D) = (A + C) + (B + D)
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (R.mul y0 _), R.add_assoc]

private theorem polyDeriv0_cons (R : CommRing0) (c : FPS R) (cs : PolyFPS R) (y0 : R.Carrier) :
    polyDeriv0 R (c :: cs) y0 =
    R.add (polyEval0 R cs y0) (R.mul y0 (polyDeriv0 R cs y0)) := by
  cases cs with
  | nil => simp only [polyDeriv0, polyDeriv0Aux, polyEval0, ring_mul_zero, R.zero_add]
  | cons c1 cs' =>
    simp only [polyDeriv0, polyDeriv0Aux, polyEval0, ringNsmul, Nat.sub_self, ringPow, R.zero_add, ring_mul_one]
    rw [polyDeriv0Aux_succ R 1 cs' y0]
    simp only [ringPow, R.one_mul, R.add_assoc]

private theorem polyEvalFPS_zero (R : CommRing0) (P : PolyFPS R) (y : FPS R) :
    polyEvalFPS R P y 0 = polyEval0 R P (y 0) := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyEvalFPS, polyEval0, fpsAdd, fpsMul, ringSum, R.zero_add, Nat.sub_zero, ih]

private def fpsTrunc (R : CommRing0) (n : Nat) (y : FPS R) : FPS R :=
  fun k => if k < n then y k else R.zero

private theorem polyEvalFPS_congr (R : CommRing0) (P : PolyFPS R) (y1 y2 : FPS R) (m : Nat)
    (h : ∀ k, k ≤ m → y1 k = y2 k) :
    polyEvalFPS R P y1 m = polyEvalFPS R P y2 m := by
  induction P generalizing m with
  | nil => rfl
  | cons c cs ih =>
    simp only [polyEvalFPS, fpsAdd, fpsMul]
    congr 1
    apply ringSum_ext
    intro i hi
    have him : i ≤ m := by omega
    have hsub : m - i ≤ m := Nat.sub_le m i
    rw [h i him, ih (m - i) (fun k hk => h k (Nat.le_trans hk hsub))]

private theorem polyEvalFPS_step_linear (R : CommRing0) (P : PolyFPS R) (y : FPS R) (n : Nat)
    (hn : 1 ≤ n) :
    polyEvalFPS R P y n =
    R.add (polyEvalFPS R P (fpsTrunc R n y) n)
          (R.mul (polyDeriv0 R P (y 0)) (y n)) := by
  induction P with
  | nil =>
    simp only [polyEvalFPS, fpsZero, polyDeriv0, ring_zero_mul, R.zero_add]
  | cons c cs ih =>
    simp only [polyEvalFPS, fpsAdd, fpsMul]
    -- Split ringSum R (n + 1) into i = 0, 1 ≤ i ≤ n - 1, and i = n
    have hsplit : ∀ (f : FPS R) (g : FPS R),
        ringSum R (n + 1) (fun i => R.mul (f i) (g (n - i))) =
        R.add (R.add (R.mul (f 0) (g n))
                     (ringSum R (n - 1) (fun i => R.mul (f (i + 1)) (g (n - (i + 1))))))
              (R.mul (f n) (g 0)) := by
      intro f g
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [ringSum, Nat.sub_self, ringSum_shift, Nat.sub_zero]
    rw [hsplit y (polyEvalFPS R cs y), hsplit (fpsTrunc R n y) (polyEvalFPS R cs (fpsTrunc R n y))]
    have h0n : 0 < n := by omega
    have h0_tr : fpsTrunc R n y 0 = y 0 := by simp [fpsTrunc, h0n]
    have hn_tr : fpsTrunc R n y n = R.zero := by simp [fpsTrunc]
    have hmid : ringSum R (n - 1) (fun i => R.mul (y (i + 1)) (polyEvalFPS R cs y (n - (i + 1)))) =
        ringSum R (n - 1) (fun i => R.mul (fpsTrunc R n y (i + 1)) (polyEvalFPS R cs (fpsTrunc R n y) (n - (i + 1)))) := by
      apply ringSum_ext
      intro i hi
      have hlt : i + 1 < n := by omega
      have hsub_lt : n - (i + 1) < n := by omega
      have hf : fpsTrunc R n y (i + 1) = y (i + 1) := by simp [fpsTrunc, hlt]
      rw [hf]
      congr 1
      apply polyEvalFPS_congr
      intro k hk
      have hklt : k < n := by omega
      simp [fpsTrunc, hklt]
    have hcs0 : polyEvalFPS R cs y 0 = polyEval0 R cs (y 0) := polyEvalFPS_zero R cs y
    have hdc : polyDeriv0 R (c :: cs) (y 0) = R.add (polyEval0 R cs (y 0)) (R.mul (y 0) (polyDeriv0 R cs (y 0))) :=
      polyDeriv0_cons R c cs (y 0)
    rw [h0_tr, hn_tr, ring_zero_mul, ring_add_zero, hmid, ih, hcs0, hdc,
        R.left_distrib, ring_right_distrib]
    -- Pure abelian-group + associativity rearrangement
    -- LHS: c n + (((y 0 * Q_tr n + y 0 * (d' * y n)) + M) + y n * Q0)
    -- RHS: (c n + (y 0 * Q_tr n + M)) + (Q0 * y n + (y 0 * d') * y n)
    rw [R.mul_comm (y n) (polyEval0 R cs (y 0)), R.mul_assoc (y 0) (polyDeriv0 R cs (y 0)) (y n)]
    -- Rearrange LHS:
    -- Let A = c n, B = y 0 * Q_tr n, C = y 0 * (d' * y n), M = mid, D = Q0 * y n
    -- LHS: A + (((B + C) + M) + D)
    -- RHS: (A + (B + M)) + (D + C)
    rw [R.add_assoc (R.mul (y 0) (polyEvalFPS R cs (fpsTrunc R n y) n)),
        R.add_comm (R.mul (y 0) (R.mul (polyDeriv0 R cs (y 0)) (y n))),
        ← R.add_assoc (R.mul (y 0) (polyEvalFPS R cs (fpsTrunc R n y) n)),
        R.add_assoc (R.add (R.mul (y 0) (polyEvalFPS R cs (fpsTrunc R n y) n)) _),
        R.add_comm (R.mul (y 0) (R.mul (polyDeriv0 R cs (y 0)) (y n))),
        ← R.add_assoc (c n)]

private def henselStep (R : CommRing0) (P : PolyFPS R) (y0 inv : R.Carrier) : Nat → R.Carrier
  | 0 => y0
  | n + 1 =>
    R.neg (R.mul inv (polyEvalFPS R P (fun k => if k < n + 1 then henselStep R P y0 inv k else R.zero) (n + 1)))

private theorem part5 (R : CommRing0) (P : PolyFPS R) (y0 : R.Carrier)
    (h0 : polyEval0 R P y0 = R.zero)
    (hu : R.IsUnit (polyDeriv0 R P y0)) :
    ∃ y : FPS R, y 0 = y0 ∧ polyEvalFPS R P y = fpsZero R ∧
      ∀ y' : FPS R, y' 0 = y0 → polyEvalFPS R P y' = fpsZero R → y' = y := by
  rcases hu with ⟨inv, hinv⟩
  let y : FPS R := henselStep R P y0 inv
  have hy0 : y 0 = y0 := by simp [y, henselStep]
  have hyeval : polyEvalFPS R P y = fpsZero R := by
    funext n
    cases n with
    | zero =>
      rw [polyEvalFPS_zero, hy0, h0]; rfl
    | succ n =>
      rw [polyEvalFPS_step_linear R P y (n + 1) (Nat.succ_pos n), hy0]
      have hyn : y (n + 1) = R.neg (R.mul inv (polyEvalFPS R P (fpsTrunc R (n + 1) y) (n + 1))) := by
        dsimp only [y]; rw [henselStep]; rfl
      rw [hyn, ring_mul_neg, ← R.mul_assoc, hinv, R.one_mul, ring_add_neg]; rfl
  refine ⟨y, hy0, hyeval, fun y' hy'0 hy'eval => ?_⟩
  funext n
  -- Strong induction on n
  have hstrong : ∀ k, ∀ m, m < k → y' m = y m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      by_cases hmk : m < k
      · exact ih m hmk
      · have hmeq : m = k := by omega
        subst m
        cases k with
        | zero => rw [hy'0, hy0]
        | succ k' =>
          have h1 := congrFun hy'eval (k' + 1)
          have h2 := congrFun hyeval (k' + 1)
          rw [polyEvalFPS_step_linear R P y' (k' + 1) (Nat.succ_pos k'), hy'0] at h1
          rw [polyEvalFPS_step_linear R P y (k' + 1) (Nat.succ_pos k'), hy0] at h2
          have htr : fpsTrunc R (k' + 1) y' = fpsTrunc R (k' + 1) y := by
            funext j
            simp only [fpsTrunc]
            by_cases hj : j < k' + 1
            · simp [hj, ih j hj]
            · simp [hj]
          rw [htr] at h1
          have h3 : R.mul (polyDeriv0 R P y0) (y' (k' + 1)) = R.mul (polyDeriv0 R P y0) (y (k' + 1)) :=
            ring_add_left_cancel R (h1.trans h2.symm)
          have h4 := congrArg (R.mul inv) h3
          rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm inv (polyDeriv0 R P y0), hinv, R.one_mul, R.one_mul] at h4
          exact h4
  exact hstrong (n + 1) n (Nat.lt_succ_self n)

/-! ### Part 6: Concrete Nodal `I_1` Cubic Family -/

private theorem part6 :
    (nodalF0 0 0 = 0 ∧ nodalFx 0 0 = 0 ∧ nodalFy 0 0 = 0 ∧ nodalHessian 0 = -5) ∧
    (nodalF0 (-1) 0 = 0 ∧ intRing.IsUnit (nodalFy (-1) 0)) ∧
    (∃ y : FPS intRing, y 0 = (0 : Int) ∧ polyEvalFPS intRing nodalSlicePoly y = fpsZero intRing ∧
      y 1 = (-1 : Int) ∧ y 2 = (1 : Int) ∧ y 3 = (-2 : Int) ∧
      ∀ y' : FPS intRing, y' 0 = (0 : Int) → polyEvalFPS intRing nodalSlicePoly y' = fpsZero intRing → y' = y) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ⟨(-1 : Int), rfl⟩⟩, ?_⟩
  have h0 : polyEval0 intRing nodalSlicePoly (0 : Int) = intRing.zero := rfl
  have hu : intRing.IsUnit (polyDeriv0 intRing nodalSlicePoly (0 : Int)) := ⟨(-1 : Int), rfl⟩
  rcases part5 intRing nodalSlicePoly (0 : Int) h0 hu with ⟨y, hy0, hyeval, hyuniq⟩
  have hneg : ∀ a : Int, Int.neg a = -a := fun _ => rfl
  let a1 : Int := y 1
  let a2 : Int := y 2
  let a3 : Int := y 3
  have h1 : a1 = -1 := by
    have he := congrFun hyeval 1
    simp [polyEvalFPS, nodalSlicePoly, fpsAdd, fpsMul, fpsNeg, fpsT, fpsConst, fpsOne, fpsZero,
      ringSum, intRing, hy0, hneg] at he
    have he' : (-1 : Int) + a1 * (-1 : Int) = 0 := he
    omega
  have h2 : a2 = 1 := by
    have he := congrFun hyeval 2
    simp [polyEvalFPS, nodalSlicePoly, fpsAdd, fpsMul, fpsNeg, fpsT, fpsConst, fpsOne, fpsZero,
      ringSum, intRing, hy0, hneg] at he
    have he' : a1 * (a1 * 1) + a2 * (-1 : Int) = 0 := he
    rw [h1] at he'
    omega
  have h3 : a3 = -2 := by
    have he := congrFun hyeval 3
    simp [polyEvalFPS, nodalSlicePoly, fpsAdd, fpsMul, fpsNeg, fpsT, fpsConst, fpsOne, fpsZero,
      ringSum, intRing, hy0, hneg] at he
    have he' : a1 * (a1 * (a1 * 0) + a2 * 1) + a2 * (a1 * 1) + a3 * (-1 : Int) = 0 := he
    rw [h1, h2] at he'
    omega
  exact ⟨y, hy0, hyeval, h1, h2, h3, hyuniq⟩

/-! ### Part 7: Multiplicity `m ≥ 2` Obstruction -/

private theorem fpsPow_zero (R : CommRing0) (a : FPS R) :
    ∀ m : Nat, fpsPow R a m 0 = ringPow R (a 0) m
  | 0 => rfl
  | m + 1 => by
    simp only [fpsPow, fpsMul, ringSum, Nat.sub_zero, ringPow, R.zero_add, fpsPow_zero R a m]

private theorem ringPow_int_eq_zero (x : Int) :
    ∀ m : Nat, 1 ≤ m → ringPow intRing x m = intRing.zero → x = (0 : Int)
  | 0, hm, _ => by omega
  | 1, _, h => by
    have h1 : 1 * x = (0 : Int) := h
    rw [Int.one_mul] at h1
    exact h1
  | m + 2, _, h => by
    have hmul : Int.mul (ringPow intRing x (m + 1)) x = (0 : Int) := h
    cases Int.mul_eq_zero.mp hmul with
    | inl h1 => exact ringPow_int_eq_zero x (m + 1) (Nat.succ_pos m) h1
    | inr h2 => exact h2

private theorem fpsPow_one_of_zero (R : CommRing0) (a : FPS R) (ha0 : a 0 = R.zero) :
    ∀ m : Nat, 2 ≤ m → fpsPow R a m 1 = R.zero
  | 0, hm => by omega
  | 1, hm => by omega
  | m + 2, _ => by
    have h0 : fpsPow R a (m + 1) 0 = R.zero := by
      rw [fpsPow_zero]
      simp only [ringPow, ha0, ring_mul_zero]
    change ringSum R 2 (fun i => R.mul (fpsPow R a (m + 1) i) (a (1 - i))) = R.zero
    simp only [ringSum, R.zero_add]
    rw [h0, ha0, ring_zero_mul, ring_mul_zero, R.zero_add]

private theorem part7 (m : Nat) (hm : 2 ≤ m) :
    (¬ ∃ a : FPS intRing, fpsPow intRing a m = fpsT intRing) ∧
    (¬ ∃ k : Nat, m * k = 1) := by
  constructor
  · rintro ⟨a, ha⟩
    have h0 := congrFun ha 0
    rw [fpsPow_zero] at h0
    have ha0 : a 0 = intRing.zero := ringPow_int_eq_zero (a 0) m (by omega) h0
    have h1 := congrFun ha 1
    rw [fpsPow_one_of_zero intRing a ha0 m hm] at h1
    have hne : (0 : Int) ≠ (1 : Int) := by omega
    exact hne h1
  · rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : 2 ≤ m * (k' + 1) := by
        rw [Nat.mul_succ]; omega
      omega

end OMA.S_mo_487625

theorem OMA.solution : type_of% @OMA.S_mo_487625.main :=
  ⟨OMA.S_mo_487625.part1,
   fun MV => OMA.S_mo_487625.part2 MV,
   fun E => OMA.S_mo_487625.part3 E,
   OMA.S_mo_487625.part4,
   OMA.S_mo_487625.part5,
   OMA.S_mo_487625.part6,
   OMA.S_mo_487625.part7⟩
