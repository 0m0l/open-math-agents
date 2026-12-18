import OMAStatements.S_mo_153344

open OMA.S_mo_153344

/-!
# Proof of MO 153344: Complexes of sheaves with locally constant cohomology versus `C_*(ΩM)`-modules

First-principles proof for every sphere `S^{d+1}` (`d ≥ 1`):
- Section 1: Elementary `Rat`, `QVec`, `qCast`, `signInt`, and `prodQVec` lemmas.
- Section 2: Free 2-term `A_d`-dg-module resolution `resMod d hd` (`P_d`) and augmentation
  `augHom d hd : P_d → trivMod d hd`, proving `IsQuasiIso ε.toChMap` (Part 1).
- Section 3: Universal description of `dgHom A_d P_d M` via evaluation on the two free generators
  `e_0 ∈ P_d^0` and `e_1 ∈ P_d^{-d-1}`.
- Section 4: Heart-level mapping complex `Φ : dgHom A_d P_d k → B_d` and post-composition
  `ε_* : dgHom A_d P_d P_d → dgHom A_d P_d k` are quasi-isomorphisms (Part 2).
- Section 5: Constructive conservativity of `dgHom A_d P_d (-)` on bounded-below `A_d`-dg-modules
  and nilpotence of `u` on bounded `A_d`-dg-modules (Part 3).
- Section 6: Laurent `A_d`-dg-module `laurentMod d hd` (`ℚ[u, u⁻¹]`) — non-acyclic, zero
  differential, `dim ≤ 1` in every degree, `u`-invertible, yet `dgHom A_d P_d N` is acyclic (Part 4).
-/

/-! ## Section 1: Basic `Rat`, `QVec`, `qCast`, `signInt`, and `prodQVec` Helpers -/

private theorem rat_neg_one_mul_neg_one : (-1 : Rat) * -1 = 1 := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]

private theorem signInt_add (x y : Int) : signInt (x + y) = signInt x * signInt y := by
  unfold signInt
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 1 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy, rat_neg_one_mul_neg_one]

private theorem signInt_zero : signInt 0 = 1 := rfl

private theorem signInt_sq (n : Int) : signInt n * signInt n = 1 := by
  unfold signInt; split <;> simp [rat_neg_one_mul_neg_one]

private theorem signInt_succ (n : Int) : signInt (n + 1) = -(signInt n) := by
  unfold signInt
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [hn, h1]

private theorem qvec_neg_eq_smul (V : QVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
  have h1 := V.add_smul 1 (-1) x
  have h10 : (1 : Rat) + -1 = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
  rw [h10, V.zero_smul, V.one_smul] at h1
  have h2 := congrArg (V.add (V.neg x)) h1
  rw [V.add_zero, ← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private theorem qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
  rw [qvec_neg_eq_smul, V.smul_zero]

private theorem qvec_add_right_neg (V : QVec) (x : V.Carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem int_add_le_zero_of_neg_mod_zero {d : Nat} {m : Int}
    (h1 : m ≤ 0) (h2 : m % (d : Int) = 0) (hm0 : m ≠ 0) : m + (d : Int) ≤ 0 := by
  by_cases h : m + (d : Int) ≤ 0
  · exact h
  · have hmod1 : (m + (d : Int)) % (d : Int) = m + (d : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : (m + (d : Int)) % (d : Int) = 0 := by
      rw [Int.add_emod_right, h2]
    omega

private theorem qCast_zero {F : Int → QVec} {i j : Int} (h : i = j) :
    qCast h (F i).zero = (F j).zero := by
  subst h; rfl

private theorem qCast_add {F : Int → QVec} {i j : Int} (h : i = j) (x y : (F i).Carrier) :
    qCast h ((F i).add x y) = (F j).add (qCast h x) (qCast h y) := by
  subst h; rfl

private theorem qCast_smul {F : Int → QVec} {i j : Int} (h : i = j) (r : Rat) (x : (F i).Carrier) :
    qCast h ((F i).smul r x) = (F j).smul r (qCast h x) := by
  subst h; rfl

private theorem qCast_trans {F : Int → QVec} {i j k : Int} (h1 : i = j) (h2 : j = k) (x : (F i).Carrier) :
    qCast h2 (qCast h1 x) = qCast (h1.trans h2) x := by
  subst h1; subst h2; rfl

private theorem qCast_d {C : Ch} {i j : Int} (h : i = j) (x : (C.deg i).Carrier) :
    qCast (congrArg (· + 1) h) ((C.d i).fn x) = (C.d j).fn (qCast h x) := by
  subst h; rfl

private theorem qCast_act_right {A : DGAlg} (M : DGMod A) (p : Int) {q1 q2 : Int} (hq : q1 = q2)
    (a : (A.toCh.deg p).Carrier) (m : (M.toCh.deg q1).Carrier) :
    qCast (congrArg (p + ·) hq) (M.act p q1 a m) = M.act p q2 a (qCast hq m) := by
  subst hq; rfl

private theorem qCast_act_left {A : DGAlg} (M : DGMod A) {p1 p2 : Int} (hp : p1 = p2) (q : Int)
    (a : (A.toCh.deg p1).Carrier) (m : (M.toCh.deg q).Carrier) :
    qCast (congrArg (· + q) hp) (M.act p1 q a m) = M.act p2 q (qCast hp a) m := by
  subst hp; rfl

private theorem qCast_subQVec_val {P : Int → Prop} {i j : Int} (h : i = j)
    (x : (subQVec (P i)).Carrier) :
    (qCast (F := fun k => subQVec (P k)) h x).1 = x.1 := by
  subst h; rfl

private theorem qCast_trivMod_val {d : Nat} {hd : 0 < d} {i j : Int} (h : i = j)
    (x : ((trivMod d hd).toCh.deg i).Carrier) :
    (qCast (F := (trivMod d hd).toCh.deg) h x).1 = x.1 := by
  subst h; rfl

private theorem gradedModMap_ext {A : DGAlg} {M N : DGMod A} {n : Int}
    {f g : GradedModMap M N n} (h : ∀ k m, (f.fn k).fn m = (g.fn k).fn m) : f = g := by
  cases f with
  | mk fn1 _ =>
    cases g with
    | mk fn2 _ =>
      congr 1; funext k
      have hk : fn1 k = fn2 k := by
        cases h1 : fn1 k
        cases h2 : fn2 k
        congr 1; funext m
        have hm := h k m
        dsimp only at hm
        rw [h1, h2] at hm
        exact hm
      exact hk

private theorem subQVec_val_eq_zero {P : Prop} (hnp : ¬ P) (x : (subQVec P).Carrier) : x.1 = 0 := by
  rcases x.2 with hp | hz
  · exact absurd hp hnp
  · exact hz

private theorem act_zero_left {A : DGAlg} (M : DGMod A) (p q : Int) (m : (M.toCh.deg q).Carrier) :
    M.act p q (A.toCh.deg p).zero m = (M.toCh.deg (p + q)).zero := by
  have h := M.act_smul_left p q 0 (A.toCh.deg p).zero m
  rw [(A.toCh.deg p).zero_smul, (M.toCh.deg (p + q)).zero_smul] at h
  exact h

private theorem act_zero_right {A : DGAlg} (M : DGMod A) (p q : Int) (a : (A.toCh.deg p).Carrier) :
    M.act p q a (M.toCh.deg q).zero = (M.toCh.deg (p + q)).zero := by
  have h := M.act_smul_right p q 0 a (M.toCh.deg q).zero
  rw [(M.toCh.deg q).zero_smul, (M.toCh.deg (p + q)).zero_smul] at h
  exact h

/-- Direct product of two `ℚ`-vector spaces. -/
private abbrev prodQVec (V W : QVec) : QVec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add x y := (V.add x.1 y.1, W.add x.2 y.2)
  neg x := (V.neg x.1, W.neg x.2)
  smul r x := (V.smul r x.1, W.smul r x.2)
  add_assoc x y z := Prod.ext (V.add_assoc x.1 y.1 z.1) (W.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (V.zero_add x.1) (W.zero_add x.2)
  add_zero x := Prod.ext (V.add_zero x.1) (W.add_zero x.2)
  add_left_neg x := Prod.ext (V.add_left_neg x.1) (W.add_left_neg x.2)
  add_comm x y := Prod.ext (V.add_comm x.1 y.1) (W.add_comm x.2 y.2)
  smul_add r x y := Prod.ext (V.smul_add r x.1 y.1) (W.smul_add r x.2 y.2)
  add_smul r s x := Prod.ext (V.add_smul r s x.1) (W.add_smul r s x.2)
  mul_smul r s x := Prod.ext (V.mul_smul r s x.1) (W.mul_smul r s x.2)
  one_smul x := Prod.ext (V.one_smul x.1) (W.one_smul x.2)
  zero_smul x := Prod.ext (V.zero_smul x.1) (W.zero_smul x.2)
  smul_zero r := Prod.ext (V.smul_zero r) (W.smul_zero r)

/-! ## Section 2: Free 2-Term Resolution `P_d = resMod d hd` and Augmentation `ε = augHom d hd` -/

/-- Free 2-term `A_d`-dg-module resolution `P_d = Cone(A_d[d] —(· u)→ A_d)` of the trivial
module `trivMod d hd`. In degree `n`, `P_d^n = A_d^n × A_d^{n + d + 1}` with differential
`d(a, b) = (u · b, 0)` and left action `c · (a, b) = (c · a, (-1)^{|c|} c · b)`. -/
private abbrev resModCh (d : Nat) : Ch where
  deg n :=
    prodQVec (subQVec (n ≤ 0 ∧ n % (d : Int) = 0))
      (subQVec (n + (d : Int) + 1 ≤ 0 ∧ (n + (d : Int) + 1) % (d : Int) = 0))
  d n :=
    { fn := fun x =>
        (⟨x.2.1, by
          rcases x.2.2 with ⟨h1, h2⟩ | hz
          · refine Or.inl ⟨by omega, ?_⟩
            have hmod : (n + 1) % (d : Int) = (n + (d : Int) + 1) % (d : Int) := by
              have hsplit : n + (d : Int) + 1 = (n + 1) + (d : Int) := by omega
              rw [hsplit, Int.add_emod_right]
            rw [hmod, h2]
          · exact Or.inr hz⟩,
         ⟨0, Or.inr rfl⟩)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl (Subtype.ext (Rat.add_zero 0).symm)
      map_smul := fun r _ => Prod.ext rfl (Subtype.ext (Rat.mul_zero r).symm) }
  d_sq _ _ := rfl

private theorem qCast_resModCh_fst {d : Nat} {i j : Int} (h : i = j)
    (u : ((resModCh d).deg i).Carrier) :
    (qCast (F := (resModCh d).deg) h u).1.1 = u.1.1 := by
  subst h; rfl

private theorem qCast_resModCh_snd {d : Nat} {i j : Int} (h : i = j)
    (u : ((resModCh d).deg i).Carrier) :
    (qCast (F := (resModCh d).deg) h u).2.1 = u.2.1 := by
  subst h; rfl

private abbrev resMod (d : Nat) (hd : 0 < d) : DGMod (loopChainAlg d hd) where
  toCh := resModCh d
  act p q c x :=
    (⟨c.1 * x.1.1, by
      rcases c.2 with ⟨hp1, hp2⟩ | hc
      · rcases x.1.2 with ⟨hq1, hq2⟩ | hx
        · exact Or.inl ⟨by omega, by rw [Int.add_emod, hp2, hq2]; exact Int.zero_emod _⟩
        · exact Or.inr (by rw [hx, Rat.mul_zero])
      · exact Or.inr (by rw [hc, Rat.zero_mul])⟩,
     ⟨signInt p * (c.1 * x.2.1), by
      rcases c.2 with ⟨hp1, hp2⟩ | hc
      · rcases x.2.2 with ⟨hq1, hq2⟩ | hx
        · refine Or.inl ⟨by omega, ?_⟩
          have hsp : p + q + (d : Int) + 1 = p + (q + (d : Int) + 1) := by omega
          rw [hsp, Int.add_emod, hp2, hq2]; exact Int.zero_emod _
        · exact Or.inr (by rw [hx, Rat.mul_zero, Rat.mul_zero])
      · exact Or.inr (by rw [hc, Rat.zero_mul, Rat.mul_zero])⟩)
  act_add_left p _ a b x :=
    Prod.ext
      (Subtype.ext (Rat.add_mul a.1 b.1 x.1.1))
      (Subtype.ext (by
        change signInt p * ((a.1 + b.1) * x.2.1) = signInt p * (a.1 * x.2.1) + signInt p * (b.1 * x.2.1)
        rw [Rat.add_mul, Rat.mul_add]))
  act_add_right p _ a x1 x2 :=
    Prod.ext
      (Subtype.ext (Rat.mul_add a.1 x1.1.1 x2.1.1))
      (Subtype.ext (by
        change signInt p * (a.1 * (x1.2.1 + x2.2.1)) = signInt p * (a.1 * x1.2.1) + signInt p * (a.1 * x2.2.1)
        rw [Rat.mul_add, Rat.mul_add]))
  act_smul_left p _ r a x :=
    Prod.ext
      (Subtype.ext (Rat.mul_assoc r a.1 x.1.1))
      (Subtype.ext (by
        change signInt p * (r * a.1 * x.2.1) = r * (signInt p * (a.1 * x.2.1))
        rw [Rat.mul_assoc r a.1 x.2.1, ← Rat.mul_assoc, Rat.mul_comm (signInt p) r, Rat.mul_assoc]))
  act_smul_right p _ r a x :=
    Prod.ext
      (Subtype.ext (by
        change a.1 * (r * x.1.1) = r * (a.1 * x.1.1)
        rw [← Rat.mul_assoc, Rat.mul_comm a.1 r, Rat.mul_assoc]))
      (Subtype.ext (by
        change signInt p * (a.1 * (r * x.2.1)) = r * (signInt p * (a.1 * x.2.1))
        rw [← Rat.mul_assoc a.1 r, Rat.mul_comm a.1 r, Rat.mul_assoc r a.1,
          ← Rat.mul_assoc, Rat.mul_comm (signInt p) r, Rat.mul_assoc]))
  act_assoc p q r a b x := by
    apply Prod.ext
    · apply Subtype.ext; rw [qCast_resModCh_fst]; exact Rat.mul_assoc a.1 b.1 x.1.1
    · apply Subtype.ext; rw [qCast_resModCh_snd]
      change signInt (p + q) * (a.1 * b.1 * x.2.1) = signInt p * (a.1 * (signInt q * (b.1 * x.2.1)))
      rw [signInt_add, Rat.mul_assoc a.1 b.1 x.2.1,
        ← Rat.mul_assoc a.1 (signInt q), Rat.mul_comm a.1 (signInt q), Rat.mul_assoc (signInt q) a.1,
        ← Rat.mul_assoc (signInt p) (signInt q)]
  one_act q x := by
    apply Prod.ext
    · apply Subtype.ext; rw [qCast_resModCh_fst]; exact Rat.one_mul x.1.1
    · apply Subtype.ext; rw [qCast_resModCh_snd]
      change signInt 0 * (1 * x.2.1) = x.2.1
      rw [signInt_zero, Rat.one_mul, Rat.one_mul]
  d_act p q a x := by
    apply Prod.ext
    · apply Subtype.ext
      change signInt p * (a.1 * x.2.1) = (qCast (F := (resModCh d).deg) _ _).1.1 + (qCast (F := (resModCh d).deg) _ _).1.1
      rw [qCast_resModCh_fst, qCast_resModCh_fst]
      change signInt p * (a.1 * x.2.1) = 0 * x.1.1 + signInt p * (a.1 * x.2.1)
      rw [Rat.zero_mul, Rat.zero_add]
    · apply Subtype.ext
      change (0 : Rat) = (qCast (F := (resModCh d).deg) _ _).2.1 + (qCast (F := (resModCh d).deg) _ _).2.1
      rw [qCast_resModCh_snd, qCast_resModCh_snd]
      change (0 : Rat) = signInt (p + 1) * (0 * x.2.1) + signInt p * (signInt p * (a.1 * 0))
      rw [Rat.zero_mul, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

/-- The canonical augmentation morphism `ε : P_d → trivMod d hd`. -/
private def augHom (d : Nat) (hd : 0 < d) : DGModHom (resMod d hd) (trivMod d hd) where
  toChMap :=
    { f := fun n =>
        { fn := fun x =>
            if h : n = 0 then ⟨x.1.1, Or.inl h⟩ else ⟨0, Or.inr rfl⟩
          map_zero := by
            apply Subtype.ext; by_cases h : n = 0 <;> simp [h]
          map_add := fun x y => by
            apply Subtype.ext
            by_cases h : n = 0
            · simp [h]
            · simp [h, Rat.add_zero]
          map_smul := fun r x => by
            apply Subtype.ext
            by_cases h : n = 0
            · simp [h]
            · simp [h, Rat.mul_zero] }
      comm_d := fun n x => by
        apply Subtype.ext
        by_cases h : n + 1 = 0
        · simp only [h, ↓reduceDIte]
          have hnp : ¬ (n + (d : Int) + 1 ≤ 0 ∧ (n + (d : Int) + 1) % (d : Int) = 0) := by omega
          exact (subQVec_val_eq_zero hnp x.2).symm
        · simp [h] }
  comm_act p q a x := by
    apply Subtype.ext
    by_cases hpq : p + q = 0
    · by_cases hp : p = 0
      · have hq : q = 0 := by omega
        simp [hp, hq]
      · simp only [hpq, hp, ↓reduceDIte]
        rcases a.2 with ⟨hp1, _⟩ | ha
        · rcases x.1.2 with ⟨hq1, _⟩ | hx
          · omega
          · change a.1 * x.1.1 = 0; rw [hx, Rat.mul_zero]
        · change a.1 * x.1.1 = 0; rw [ha, Rat.zero_mul]
    · by_cases hp : p = 0
      · have hq : q ≠ 0 := by omega
        simp [hp, hq, Rat.mul_zero]
      · simp [hpq, hp]

/-- Part (1): The augmentation `ε : P_d → trivMod d hd` is a quasi-isomorphism. -/
private theorem augHom_isQuasiIso (d : Nat) (hd : 0 < d) :
    IsQuasiIso (augHom d hd).toChMap := by
  constructor
  · intro n x hcoc hcob
    rcases hcob with ⟨_, hw⟩
    have hx2 : x.2.1 = 0 := congrArg (fun p => p.1.1) hcoc
    by_cases hn : n + 1 = 0
    · have hx1 : x.1.1 = 0 := by
        have hv := congrArg Subtype.val hw
        simp only [augHom, hn, ↓reduceDIte] at hv
        exact hv.symm
      refine ⟨((resMod d hd).toCh.deg n).zero, ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · exact hx1.symm
      · exact hx2.symm
    · refine ⟨(⟨0, Or.inr rfl⟩, ⟨x.1.1, ?_⟩), ?_⟩
      · rcases x.1.2 with ⟨h1, h2⟩ | hz
        · have hle : n + (d : Int) + 1 ≤ 0 := by
            have h := int_add_le_zero_of_neg_mod_zero h1 h2 hn
            omega
          refine Or.inl ⟨hle, ?_⟩
          have hsp : n + (d : Int) + 1 = (n + 1) + (d : Int) := by omega
          rw [hsp, Int.add_emod_right, h2]
        · exact Or.inr hz
      · apply Prod.ext <;> apply Subtype.ext
        · rfl
        · exact hx2.symm
  · intro n z _
    by_cases hn : n + 1 = 0
    · refine ⟨(⟨z.1, Or.inl ⟨by omega, by rw [hn]; exact Int.zero_emod _⟩⟩, ⟨0, Or.inr rfl⟩),
        ⟨0, Or.inr rfl⟩, rfl, ?_⟩
      apply Subtype.ext
      simp only [augHom, hn, ↓reduceDIte]
      exact Rat.add_zero z.1
    · refine ⟨((resMod d hd).toCh.deg (n + 1)).zero, ⟨0, Or.inr rfl⟩, rfl, ?_⟩
      apply Subtype.ext
      simp only [augHom, hn, ↓reduceDIte]
      change (0 : Rat) + 0 = z.1
      rw [Rat.add_zero]
      exact (subQVec_val_eq_zero hn z).symm

/-! ## Section 3: Universal Characterization of `dgHom A_d P_d M` on Free Generators `e_0, e_1` -/

private def resE0 (d : Nat) (hd : 0 < d) : ((resMod d hd).toCh.deg 0).Carrier :=
  (⟨1, Or.inl ⟨Int.le_refl 0, Int.zero_emod (d : Int)⟩⟩, ⟨0, Or.inr rfl⟩)

private def resE1 (d : Nat) (hd : 0 < d) : ((resMod d hd).toCh.deg (-(d : Int) - 1)).Carrier :=
  (⟨0, Or.inr rfl⟩, ⟨1, Or.inl ⟨by omega, by
    have h0 : -(d : Int) - 1 + (d : Int) + 1 = 0 := by omega
    rw [h0]; exact Int.zero_emod _⟩⟩)

/-- Every element `(a, b) ∈ P_d^k` is a unique `A_d`-linear combination of `e_0` and `e_1`. -/
private theorem resMod_decomp (d : Nat) (hd : 0 < d) (k : Int)
    (x : ((resMod d hd).toCh.deg k).Carrier) :
    x = ((resMod d hd).toCh.deg k).add
      (qCast (Int.add_zero k) ((resMod d hd).act k 0 x.1 (resE0 d hd)))
      (qCast (show (k + (d : Int) + 1) + (-(d : Int) - 1) = k by omega)
        ((resMod d hd).act (k + (d : Int) + 1) (-(d : Int) - 1)
          ((loopChainAlg d hd).toCh.deg (k + (d : Int) + 1) |>.smul (signInt (k + (d : Int) + 1)) x.2)
          (resE1 d hd))) := by
  have hcast : ∀ {i j : Int} (hij : i = j)
      (u : ((resMod d hd).toCh.deg i).Carrier),
      (qCast (F := (resMod d hd).toCh.deg) hij u).1.1 = u.1.1 ∧
      (qCast (F := (resMod d hd).toCh.deg) hij u).2.1 = u.2.1 := by
    intro i j hij u; subst hij; exact ⟨rfl, rfl⟩
  apply Prod.ext
  · apply Subtype.ext
    change x.1.1 = _ + _
    rw [(hcast (Int.add_zero k) _).1, (hcast (show (k + (d : Int) + 1) + (-(d : Int) - 1) = k by omega) _).1]
    change x.1.1 = x.1.1 * 1 + (signInt (k + (d : Int) + 1) * x.2.1) * 0
    rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero]
  · apply Subtype.ext
    change x.2.1 = _ + _
    rw [(hcast (Int.add_zero k) _).2, (hcast (show (k + (d : Int) + 1) + (-(d : Int) - 1) = k by omega) _).2]
    change x.2.1 = signInt k * (x.1.1 * 0) + signInt (k + (d : Int) + 1) * ((signInt (k + (d : Int) + 1) * x.2.1) * 1)
    rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add, Rat.mul_one, ← Rat.mul_assoc,
      signInt_sq, Rat.one_mul]

/-- The differential of `e_1` is `u · e_0` (up to integer degree cast). -/
private theorem resMod_d_e1 (d : Nat) (hd : 0 < d) :
    qCast (F := (resMod d hd).toCh.deg) (show (-(d : Int) - 1) + 1 = -(d : Int) + 0 by omega)
      (((resMod d hd).toCh.d (-(d : Int) - 1)).fn (resE1 d hd)) =
    (resMod d hd).act (-(d : Int)) 0 (loopGen d hd) (resE0 d hd) := by
  have hcast : ∀ {i j : Int} (hij : i = j)
      (u : ((resMod d hd).toCh.deg i).Carrier),
      (qCast (F := (resMod d hd).toCh.deg) hij u).1.1 = u.1.1 ∧
      (qCast (F := (resMod d hd).toCh.deg) hij u).2.1 = u.2.1 := by
    intro i j hij u; subst hij; exact ⟨rfl, rfl⟩
  apply Prod.ext
  · apply Subtype.ext; rw [(hcast (show (-(d : Int) - 1) + 1 = -(d : Int) + 0 by omega) _).1]; exact (Rat.one_mul 1).symm
  · apply Subtype.ext; rw [(hcast (show (-(d : Int) - 1) + 1 = -(d : Int) + 0 by omega) _).2]
    change (0 : Rat) = signInt (-(d : Int)) * (1 * 0)
    rw [Rat.mul_zero, Rat.mul_zero]

/-- Construct a graded `A_d`-linear map `P_d → M` of degree `n` from the images
`z ∈ M^n` (of `e_0`) and `w ∈ M^{(-d - 1) + n}` (of `e_1`). -/
private def mkResHom {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (z : (M.toCh.deg n).Carrier) (w : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    GradedModMap (resMod d hd) M n where
  fn k :=
    { fn := fun x =>
        (M.toCh.deg (k + n)).add
          ((M.toCh.deg (k + n)).smul (signInt (n * k)) (M.act k n x.1 z))
          (qCast (show (k + (d : Int) + 1) + ((-(d : Int) - 1) + n) = k + n by omega)
            ((M.toCh.deg ((k + (d : Int) + 1) + ((-(d : Int) - 1) + n))).smul
              (signInt (k + (d : Int) + 1) * signInt (n * (k + (d : Int) + 1)))
              (M.act (k + (d : Int) + 1) ((-(d : Int) - 1) + n) x.2 w)))
      map_zero := by
        change (M.toCh.deg (k + n)).add
          ((M.toCh.deg (k + n)).smul (signInt (n * k)) (M.act k n ((loopChainAlg d hd).toCh.deg k).zero z))
          (qCast _ ((M.toCh.deg _).smul _ (M.act _ _ ((loopChainAlg d hd).toCh.deg _).zero w))) = _
        rw [act_zero_left, act_zero_left, (M.toCh.deg (k + n)).smul_zero,
          (M.toCh.deg _).smul_zero, qCast_zero, (M.toCh.deg (k + n)).zero_add]
      map_add := fun x y => by
        change (M.toCh.deg (k + n)).add
          ((M.toCh.deg (k + n)).smul _ (M.act k n (((loopChainAlg d hd).toCh.deg k).add x.1 y.1) z))
          (qCast _ ((M.toCh.deg _).smul _ (M.act _ _ (((loopChainAlg d hd).toCh.deg _).add x.2 y.2) w))) = _
        rw [M.act_add_left, M.act_add_left, (M.toCh.deg (k + n)).smul_add,
          (M.toCh.deg _).smul_add, qCast_add]
        rw [(M.toCh.deg (k + n)).add_assoc,
          ← (M.toCh.deg (k + n)).add_assoc ((M.toCh.deg (k + n)).smul (signInt (n * k)) (M.act k n y.1 z)),
          (M.toCh.deg (k + n)).add_comm ((M.toCh.deg (k + n)).smul (signInt (n * k)) (M.act k n y.1 z)),
          (M.toCh.deg (k + n)).add_assoc (qCast _ _),
          ← (M.toCh.deg (k + n)).add_assoc]
      map_smul := fun r x => by
        change (M.toCh.deg (k + n)).add
          ((M.toCh.deg (k + n)).smul _ (M.act k n (((loopChainAlg d hd).toCh.deg k).smul r x.1) z))
          (qCast _ ((M.toCh.deg _).smul _ (M.act _ _ (((loopChainAlg d hd).toCh.deg _).smul r x.2) w))) = _
        rw [M.act_smul_left, M.act_smul_left,
          ← (M.toCh.deg (k + n)).mul_smul, Rat.mul_comm (signInt (n * k)) r,
          (M.toCh.deg (k + n)).mul_smul,
          ← (M.toCh.deg ((k + (d : Int) + 1) + ((-(d : Int) - 1) + n))).mul_smul,
          Rat.mul_comm (signInt (k + (d : Int) + 1) * signInt (n * (k + (d : Int) + 1))) r,
          (M.toCh.deg ((k + (d : Int) + 1) + ((-(d : Int) - 1) + n))).mul_smul,
          qCast_smul, ← (M.toCh.deg (k + n)).smul_add] }
  graded_act p q a x := by
    have hact_snd : ((resMod d hd).act p q a x).2 =
        qCast (F := (loopChainAlg d hd).toCh.deg) (show p + (q + (d : Int) + 1) = (p + q) + (d : Int) + 1 by omega)
          (((loopChainAlg d hd).toCh.deg (p + (q + (d : Int) + 1))).smul (signInt p)
            ((loopChainAlg d hd).mul p (q + (d : Int) + 1) a x.2)) := by
      apply Subtype.ext
      have hc := qCast_subQVec_val (P := fun k => k ≤ 0 ∧ k % (d : Int) = 0)
        (show p + (q + (d : Int) + 1) = (p + q) + (d : Int) + 1 by omega)
        (((loopChainAlg d hd).toCh.deg (p + (q + (d : Int) + 1))).smul (signInt p)
          ((loopChainAlg d hd).mul p (q + (d : Int) + 1) a x.2))
      exact hc.symm
    change qCast (Int.add_assoc p q n)
      ((M.toCh.deg ((p + q) + n)).add
        ((M.toCh.deg ((p + q) + n)).smul (signInt (n * (p + q))) (M.act (p + q) n ((loopChainAlg d hd).mul p q a x.1) z))
        (qCast (show ((p + q) + (d : Int) + 1) + ((-(d : Int) - 1) + n) = (p + q) + n by omega)
          ((M.toCh.deg (((p + q) + (d : Int) + 1) + ((-(d : Int) - 1) + n))).smul
            (signInt ((p + q) + (d : Int) + 1) * signInt (n * ((p + q) + (d : Int) + 1)))
            (M.act ((p + q) + (d : Int) + 1) ((-(d : Int) - 1) + n) ((resMod d hd).act p q a x).2 w)))) = _
    rw [hact_snd]
    -- Check that the second argument of `M.act` matches `(resMod d hd).act p q a x |>.2`
    rw [qCast_add, qCast_smul, M.act_assoc, qCast_trans,
      M.act_add_right, (M.toCh.deg (p + (q + n))).smul_add]
    congr 1
    · -- First summand
      rw [M.act_smul_right, ← (M.toCh.deg (p + (q + n))).mul_smul]
      congr 1
      rw [Int.mul_add, signInt_add]
    · -- Second summand
      have hact2 : M.act ((p + q) + (d : Int) + 1) ((-(d : Int) - 1) + n)
          (qCast (F := (loopChainAlg d hd).toCh.deg) (show p + (q + (d : Int) + 1) = (p + q) + (d : Int) + 1 by omega)
            (((loopChainAlg d hd).toCh.deg (p + (q + (d : Int) + 1))).smul (signInt p)
              ((loopChainAlg d hd).mul p (q + (d : Int) + 1) a x.2))) w =
          qCast (show (p + (q + (d : Int) + 1)) + ((-(d : Int) - 1) + n) = ((p + q) + (d : Int) + 1) + ((-(d : Int) - 1) + n) by omega)
            ((M.toCh.deg ((p + (q + (d : Int) + 1)) + ((-(d : Int) - 1) + n))).smul (signInt p)
              (M.act (p + (q + (d : Int) + 1)) ((-(d : Int) - 1) + n) ((loopChainAlg d hd).mul p (q + (d : Int) + 1) a x.2) w)) := by
        rw [← qCast_act_left M (show p + (q + (d : Int) + 1) = (p + q) + (d : Int) + 1 by omega),
          M.act_smul_left]
      rw [hact2, qCast_smul, qCast_trans, qCast_smul, qCast_smul]
      have hassoc2 : qCast (show (p + (q + (d : Int) + 1)) + ((-(d : Int) - 1) + n) = p + (q + n) by omega)
          (M.act (p + (q + (d : Int) + 1)) ((-(d : Int) - 1) + n) ((loopChainAlg d hd).mul p (q + (d : Int) + 1) a x.2) w) =
          M.act p (q + n) a
            (qCast (show (q + (d : Int) + 1) + ((-(d : Int) - 1) + n) = q + n by omega)
              (M.act (q + (d : Int) + 1) ((-(d : Int) - 1) + n) x.2 w)) := by
        rw [← qCast_act_right M p (show (q + (d : Int) + 1) + ((-(d : Int) - 1) + n) = q + n by omega),
          ← M.act_assoc, qCast_trans]
      rw [hassoc2, M.act_smul_right,
        ← (M.toCh.deg (p + (q + n))).mul_smul, ← (M.toCh.deg (p + (q + n))).mul_smul]
      congr 1
      have h1 : (p + q) + (d : Int) + 1 = p + (q + (d : Int) + 1) := by omega
      rw [h1, signInt_add p (q + (d : Int) + 1), Int.mul_add, signInt_add (n * p),
        Rat.mul_assoc (signInt p), ← Rat.mul_assoc (signInt (q + (d : Int) + 1)) (signInt (n * p)),
        Rat.mul_comm (signInt (q + (d : Int) + 1)) (signInt (n * p)),
        Rat.mul_assoc (signInt (n * p)), ← Rat.mul_assoc (signInt p) (signInt (n * p)),
        Rat.mul_comm (signInt p) (signInt (n * p)),
        Rat.mul_assoc (signInt (n * p)) (signInt p),
        Rat.mul_assoc (signInt (n * p)),
        Rat.mul_comm (signInt p) (signInt (q + (d : Int) + 1) * signInt (n * (q + (d : Int) + 1))),
        Rat.mul_assoc (signInt (q + (d : Int) + 1) * signInt (n * (q + (d : Int) + 1))),
        signInt_sq, Rat.mul_one]

private theorem mkResHom_e0 {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (z : (M.toCh.deg n).Carrier) (w : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    qCast (Int.zero_add n) (((mkResHom M n z w).fn 0).fn (resE0 d hd)) = z := by
  change qCast (Int.zero_add n)
    ((M.toCh.deg (0 + n)).add
      ((M.toCh.deg (0 + n)).smul (signInt (n * 0)) (M.act 0 n (loopChainAlg d hd).one z))
      (qCast _ ((M.toCh.deg _).smul _ (M.act _ _ ((loopChainAlg d hd).toCh.deg _).zero w)))) = z
  rw [act_zero_left, (M.toCh.deg _).smul_zero, qCast_zero, (M.toCh.deg (0 + n)).add_zero,
    Int.mul_zero, signInt_zero, (M.toCh.deg (0 + n)).one_smul, M.one_act]

private theorem mkResHom_e1 {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (z : (M.toCh.deg n).Carrier) (w : (M.toCh.deg ((-(d : Int) - 1) + n)).Carrier) :
    ((mkResHom M n z w).fn (-(d : Int) - 1)).fn (resE1 d hd) = w := by
  have hone : (resE1 d hd).2 =
      qCast (F := (loopChainAlg d hd).toCh.deg) (show 0 = (-(d : Int) - 1) + (d : Int) + 1 by omega)
        (loopChainAlg d hd).one := by
    apply Subtype.ext
    have hc := qCast_subQVec_val (P := fun k => k ≤ 0 ∧ k % (d : Int) = 0)
      (show 0 = (-(d : Int) - 1) + (d : Int) + 1 by omega) (loopChainAlg d hd).one
    exact hc.symm
  change (M.toCh.deg ((-(d : Int) - 1) + n)).add
    ((M.toCh.deg _).smul _ (M.act _ _ ((loopChainAlg d hd).toCh.deg _).zero z))
    (qCast (show ((-(d : Int) - 1) + (d : Int) + 1) + ((-(d : Int) - 1) + n) = (-(d : Int) - 1) + n by omega)
      ((M.toCh.deg _).smul
        (signInt ((-(d : Int) - 1) + (d : Int) + 1) * signInt (n * ((-(d : Int) - 1) + (d : Int) + 1)))
        (M.act ((-(d : Int) - 1) + (d : Int) + 1) ((-(d : Int) - 1) + n) (resE1 d hd).2 w))) = w
  rw [hone, act_zero_left, (M.toCh.deg _).smul_zero, (M.toCh.deg _).zero_add]
  have hsign : signInt ((-(d : Int) - 1) + (d : Int) + 1) * signInt (n * ((-(d : Int) - 1) + (d : Int) + 1)) = 1 := by
    have h0 : (-(d : Int) - 1) + (d : Int) + 1 = 0 := by omega
    rw [h0, Int.mul_zero, signInt_zero, Rat.one_mul]
  rw [hsign, (M.toCh.deg _).one_smul,
    ← qCast_act_left M (show 0 = (-(d : Int) - 1) + (d : Int) + 1 by omega),
    qCast_trans, M.one_act]

private theorem mkResHom_zero {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int) :
    mkResHom M n (M.toCh.deg n).zero (M.toCh.deg ((-(d : Int) - 1) + n)).zero =
    ((dgHom (loopChainAlg d hd) (resMod d hd) M).deg n).zero := by
  apply gradedModMap_ext; intro k x
  change (M.toCh.deg (k + n)).add
    ((M.toCh.deg (k + n)).smul _ (M.act k n x.1 (M.toCh.deg n).zero))
    (qCast _ ((M.toCh.deg _).smul _ (M.act _ _ x.2 (M.toCh.deg _).zero))) = (M.toCh.deg (k + n)).zero
  rw [act_zero_right, act_zero_right, (M.toCh.deg (k + n)).smul_zero,
    (M.toCh.deg _).smul_zero, qCast_zero, (M.toCh.deg (k + n)).add_zero]

/-- Uniqueness: every graded `A_d`-linear map `f : P_d → M` of degree `n` is determined by its
values on `e_0` and `e_1`. -/
private theorem resHom_eq_mkResHom {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (f : GradedModMap (resMod d hd) M n) :
    f = mkResHom M n
      (qCast (Int.zero_add n) ((f.fn 0).fn (resE0 d hd)))
      ((f.fn (-(d : Int) - 1)).fn (resE1 d hd)) := by
  apply gradedModMap_ext; intro k x
  have hdec := congrArg (f.fn k).fn (resMod_decomp d hd k x)
  rw [hdec, (f.fn k).map_add]
  have h1 : (f.fn k).fn (qCast (Int.add_zero k) ((resMod d hd).act k 0 x.1 (resE0 d hd))) =
      (M.toCh.deg (k + n)).smul (signInt (n * k))
        (M.act k n x.1 (qCast (Int.zero_add n) ((f.fn 0).fn (resE0 d hd)))) := by
    have hg := f.graded_act k 0 x.1 (resE0 d hd)
    have hfc : ∀ {i j : Int} (hij : i = j) (u : ((resMod d hd).toCh.deg i).Carrier),
        qCast (congrArg (· + n) hij) ((f.fn i).fn u) = (f.fn j).fn (qCast hij u) := by
      intro i j hij u; subst hij; rfl
    rw [← hfc (Int.add_zero k), ← qCast_act_right M k (Int.zero_add n),
      ← qCast_smul, ← hg, qCast_trans]
  have h2 : (f.fn k).fn
      (qCast (show (k + (d : Int) + 1) + (-(d : Int) - 1) = k by omega)
        ((resMod d hd).act (k + (d : Int) + 1) (-(d : Int) - 1)
          (((loopChainAlg d hd).toCh.deg (k + (d : Int) + 1)).smul (signInt (k + (d : Int) + 1)) x.2)
          (resE1 d hd))) =
      qCast (show (k + (d : Int) + 1) + ((-(d : Int) - 1) + n) = k + n by omega)
        ((M.toCh.deg ((k + (d : Int) + 1) + ((-(d : Int) - 1) + n))).smul
          (signInt (k + (d : Int) + 1) * signInt (n * (k + (d : Int) + 1)))
          (M.act (k + (d : Int) + 1) ((-(d : Int) - 1) + n) x.2 ((f.fn (-(d : Int) - 1)).fn (resE1 d hd)))) := by
    have hg := f.graded_act (k + (d : Int) + 1) (-(d : Int) - 1)
      (((loopChainAlg d hd).toCh.deg (k + (d : Int) + 1)).smul (signInt (k + (d : Int) + 1)) x.2)
      (resE1 d hd)
    have hfc : ∀ {i j : Int} (hij : i = j) (u : ((resMod d hd).toCh.deg i).Carrier),
        qCast (congrArg (· + n) hij) ((f.fn i).fn u) = (f.fn j).fn (qCast hij u) := by
      intro i j hij u; subst hij; rfl
    rw [← hfc (show (k + (d : Int) + 1) + (-(d : Int) - 1) = k by omega)]
    have hstep := (qCast_trans (F := M.toCh.deg)
        (Int.add_assoc (k + (d : Int) + 1) (-(d : Int) - 1) n)
        (show (k + (d : Int) + 1) + ((-(d : Int) - 1) + n) = k + n by omega)
        ((f.fn ((k + (d : Int) + 1) + (-(d : Int) - 1))).fn
          ((resMod d hd).act (k + (d : Int) + 1) (-(d : Int) - 1)
            (((loopChainAlg d hd).toCh.deg (k + (d : Int) + 1)).smul (signInt (k + (d : Int) + 1)) x.2)
            (resE1 d hd)))).symm
    rw [hstep, hg, M.act_smul_left, ← (M.toCh.deg _).mul_smul,
      Rat.mul_comm (signInt (n * (k + (d : Int) + 1)))]
  rw [h1, h2]; rfl

/-- Evaluation of the Hom-complex differential `d f` on `e_0`. -/
private theorem dgHom_d_e0 {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (f : ((dgHom (loopChainAlg d hd) (resMod d hd) M).deg n).Carrier) :
    qCast (Int.zero_add (n + 1))
      ((((dgHom (loopChainAlg d hd) (resMod d hd) M).d n).fn f).fn 0 |>.fn (resE0 d hd)) =
    (M.toCh.d n).fn (qCast (Int.zero_add n) ((f.fn 0).fn (resE0 d hd))) := by
  change qCast (Int.zero_add (n + 1))
    ((M.toCh.deg (0 + (n + 1))).add
      (qCast (Int.add_assoc 0 n 1) ((M.toCh.d (0 + n)).fn ((f.fn 0).fn (resE0 d hd))))
      ((M.toCh.deg (0 + (n + 1))).neg
        ((M.toCh.deg (0 + (n + 1))).smul (signInt n)
          (qCast (show (0 + 1) + n = 0 + (n + 1) by omega)
            ((f.fn (0 + 1)).fn (((resMod d hd).toCh.d 0).fn (resE0 d hd))))))) = _
  have hd0 : ((resMod d hd).toCh.d 0).fn (resE0 d hd) = ((resMod d hd).toCh.deg (0 + 1)).zero := rfl
  rw [hd0, (f.fn (0 + 1)).map_zero, qCast_zero, (M.toCh.deg (0 + (n + 1))).smul_zero,
    qvec_neg_zero, (M.toCh.deg (0 + (n + 1))).add_zero, qCast_trans, ← qCast_d (Int.zero_add n)]

/-- Evaluation of the Hom-complex differential `d f` on `e_1`. -/
private theorem dgHom_d_e1 {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd)) (n : Int)
    (f : ((dgHom (loopChainAlg d hd) (resMod d hd) M).deg n).Carrier) :
    ((((dgHom (loopChainAlg d hd) (resMod d hd) M).d n).fn f).fn (-(d : Int) - 1)).fn (resE1 d hd) =
    (M.toCh.deg ((-(d : Int) - 1) + (n + 1))).add
      (qCast (Int.add_assoc (-(d : Int) - 1) n 1)
        ((M.toCh.d ((-(d : Int) - 1) + n)).fn ((f.fn (-(d : Int) - 1)).fn (resE1 d hd))))
      ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).neg
        ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).smul (signInt n * signInt (n * (-(d : Int))))
          (qCast (show -(d : Int) + n = (-(d : Int) - 1) + (n + 1) by omega)
            (M.act (-(d : Int)) n (loopGen d hd) (qCast (Int.zero_add n) ((f.fn 0).fn (resE0 d hd))))))) := by
  change (M.toCh.deg ((-(d : Int) - 1) + (n + 1))).add
    (qCast (Int.add_assoc (-(d : Int) - 1) n 1)
      ((M.toCh.d ((-(d : Int) - 1) + n)).fn ((f.fn (-(d : Int) - 1)).fn (resE1 d hd))))
    ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).neg
      ((M.toCh.deg ((-(d : Int) - 1) + (n + 1))).smul (signInt n)
        (qCast (show ((-(d : Int) - 1) + 1) + n = (-(d : Int) - 1) + (n + 1) by omega)
          ((f.fn ((-(d : Int) - 1) + 1)).fn (((resMod d hd).toCh.d (-(d : Int) - 1)).fn (resE1 d hd)))))) = _
  congr 2
  have hfc : ∀ {i j : Int} (hij : i = j) (u : ((resMod d hd).toCh.deg i).Carrier),
      qCast (congrArg (· + n) hij) ((f.fn i).fn u) = (f.fn j).fn (qCast hij u) := by
    intro i j hij u; subst hij; rfl
  have hstep : qCast (show ((-(d : Int) - 1) + 1) + n = (-(d : Int) - 1) + (n + 1) by omega)
      ((f.fn ((-(d : Int) - 1) + 1)).fn (((resMod d hd).toCh.d (-(d : Int) - 1)).fn (resE1 d hd))) =
      qCast (show -(d : Int) + (0 + n) = (-(d : Int) - 1) + (n + 1) by omega)
        (qCast (Int.add_assoc (-(d : Int)) 0 n)
          ((f.fn (-(d : Int) + 0)).fn
            (qCast (show (-(d : Int) - 1) + 1 = -(d : Int) + 0 by omega)
              (((resMod d hd).toCh.d (-(d : Int) - 1)).fn (resE1 d hd))))) := by
    rw [← hfc (show (-(d : Int) - 1) + 1 = -(d : Int) + 0 by omega), qCast_trans, qCast_trans]
  rw [hstep, resMod_d_e1, f.graded_act (-(d : Int)) 0 (loopGen d hd) (resE0 d hd),
    qCast_smul, ← (M.toCh.deg _).mul_smul, ← qCast_act_right M (-(d : Int)) (Int.zero_add n),
    qCast_trans]

/-- Sign identity linking degree `n` and degree `n + 1` in `dgHom_d_e1`. -/
private theorem dgHom_sign_step (d : Nat) (n : Int) :
    -(signInt n * signInt (n * (-(d : Int))) * signInt (-(d : Int))) =
    signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) := by
  have hmul : (n + 1) * (-(d : Int)) = n * (-(d : Int)) + (-(d : Int)) := by
    rw [Int.add_mul, Int.one_mul]
  rw [hmul, signInt_add (n * (-(d : Int))), signInt_succ, Rat.neg_mul, ← Rat.mul_assoc]

/-! ## Section 4: Heart-Level Mapping Complex Matches `C^*(S^{d+1})` (Part 2) -/

/-- Explicit cochain isomorphism `Φ : dgHom A_d P_d k → C^*(S^{d+1})`. -/
private def heartToSphere (d : Nat) (hd : 0 < d) :
    ChMap (dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)) (sphereCochainAlg d).toCh where
  f n :=
    { fn := fun g =>
        if h0 : n = 0 then
          ⟨((g.fn 0).fn (resE0 d hd)).1, Or.inl (Or.inl h0)⟩
        else if h1 : n = (d : Int) + 1 then
          ⟨((g.fn (-(d : Int) - 1)).fn (resE1 d hd)).1, Or.inl (Or.inr h1)⟩
        else ⟨0, Or.inr rfl⟩
      map_zero := by
        apply Subtype.ext
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceDIte]; rfl
        · by_cases h1 : n = (d : Int) + 1
          · simp only [h1, ↓reduceDIte]; rfl
          · simp only [h0, h1, ↓reduceDIte]
      map_add := fun g1 g2 => by
        apply Subtype.ext
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceDIte]; rfl
        · by_cases h1 : n = (d : Int) + 1
          · simp only [h1, ↓reduceDIte]; rfl
          · simp only [h0, h1, ↓reduceDIte]; exact (Rat.add_zero 0).symm
      map_smul := fun r g => by
        apply Subtype.ext
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceDIte]; rfl
        · by_cases h1 : n = (d : Int) + 1
          · simp only [h1, ↓reduceDIte]; rfl
          · simp only [h0, h1, ↓reduceDIte]; exact (Rat.mul_zero r).symm }
  comm_d n g := by
    apply Subtype.ext
    change (0 : Rat) = _
    by_cases h0 : n + 1 = 0
    · simp only [h0, ↓reduceDIte]
      have he0 := dgHom_d_e0 (trivMod d hd) n g
      have hv := congrArg Subtype.val he0
      rw [qCast_trivMod_val] at hv
      exact hv.symm
    · by_cases h1 : n + 1 = (d : Int) + 1
      · simp only [h1, ↓reduceDIte]
        have he1 := dgHom_d_e1 (trivMod d hd) n g
        have hv := congrArg Subtype.val he1
        have hact0 : ((trivMod d hd).act (-(d : Int)) n (loopGen d hd)
            (qCast (Int.zero_add n) ((g.fn 0).fn (resE0 d hd)))).1 = 0 := by
          have hne : -(d : Int) ≠ 0 := by omega
          simp [hne]
        rw [hv]
        change (0 : Rat) = (qCast (F := (trivMod d hd).toCh.deg) _ _).1 +
          -(signInt n * signInt (n * (-(d : Int))) * (qCast (F := (trivMod d hd).toCh.deg) _ _).1)
        rw [qCast_trivMod_val, qCast_trivMod_val, hact0]
        change (0 : Rat) = 0 + -(signInt n * signInt (n * (-(d : Int))) * 0)
        rw [Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
      · simp [h0, h1]

/-- Part (2b): `Φ : dgHom A_d P_d k → C^*(S^{d+1})` is a quasi-isomorphism. -/
private theorem heartToSphere_isQuasiIso (d : Nat) (hd : 0 < d) :
    IsQuasiIso (heartToSphere d hd) := by
  constructor
  · intro n g _ hcob
    rcases hcob with ⟨_, hw⟩
    have hval := congrArg Subtype.val hw
    refine ⟨((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg n).zero, ?_⟩
    rw [((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).map_zero]
    symm
    rw [resHom_eq_mkResHom (trivMod d hd) (n + 1) g]
    have hz : qCast (Int.zero_add (n + 1)) ((g.fn 0).fn (resE0 d hd)) = ((trivMod d hd).toCh.deg (n + 1)).zero := by
      apply Subtype.ext
      rw [qCast_trivMod_val]
      by_cases h0 : n + 1 = 0
      · simp only [heartToSphere, h0, ↓reduceDIte] at hval
        exact hval.symm
      · exact subQVec_val_eq_zero (by omega) ((g.fn 0).fn (resE0 d hd))
    have hw1 : (g.fn (-(d : Int) - 1)).fn (resE1 d hd) =
        ((trivMod d hd).toCh.deg ((-(d : Int) - 1) + (n + 1))).zero := by
      apply Subtype.ext
      by_cases h1 : n + 1 = (d : Int) + 1
      · simp only [heartToSphere, h1, ↓reduceDIte] at hval
        exact hval.symm
      · exact subQVec_val_eq_zero (by omega) ((g.fn (-(d : Int) - 1)).fn (resE1 d hd))
    rw [hz, hw1]
    exact mkResHom_zero (trivMod d hd) (n + 1)
  · intro n z _
    have hcoc_triv : ∀ (g : ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).Carrier),
        IsCocycle (dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)) (n + 1) g := by
      intro g
      unfold IsCocycle
      rw [resHom_eq_mkResHom (trivMod d hd) ((n + 1) + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d (n + 1)).fn g)]
      have he0 : qCast (Int.zero_add ((n + 1) + 1))
          ((((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d (n + 1)).fn g).fn 0 |>.fn (resE0 d hd)) =
          ((trivMod d hd).toCh.deg ((n + 1) + 1)).zero := by
        rw [dgHom_d_e0]
      have he1 : ((((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d (n + 1)).fn g).fn (-(d : Int) - 1)).fn (resE1 d hd) =
          ((trivMod d hd).toCh.deg ((-(d : Int) - 1) + ((n + 1) + 1))).zero := by
        rw [dgHom_d_e1]
        apply Subtype.ext
        have hact0 : ((trivMod d hd).act (-(d : Int)) (n + 1) (loopGen d hd)
            (qCast (Int.zero_add (n + 1)) ((g.fn 0).fn (resE0 d hd)))).1 = 0 := by
          have hne : -(d : Int) ≠ 0 := by omega
          simp [hne]
        change (qCast (F := (trivMod d hd).toCh.deg) _ _).1 +
          -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (qCast (F := (trivMod d hd).toCh.deg) _ _).1) = 0
        rw [qCast_trivMod_val, qCast_trivMod_val, hact0]
        change (0 : Rat) + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * 0) = 0
        rw [Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
      rw [he0, he1]
      exact mkResHom_zero (trivMod d hd) ((n + 1) + 1)
    by_cases h0 : n + 1 = 0
    · let g := mkResHom (trivMod d hd) (n + 1) ⟨z.1, Or.inl h0⟩ ⟨0, Or.inr rfl⟩
      refine ⟨g, ⟨0, Or.inr rfl⟩, hcoc_triv g, ?_⟩
      apply Subtype.ext
      simp only [heartToSphere, h0, ↓reduceDIte]
      have he0 := congrArg Subtype.val (mkResHom_e0 (trivMod d hd) (n + 1) ⟨z.1, Or.inl h0⟩ ⟨0, Or.inr rfl⟩)
      rw [qCast_trivMod_val] at he0
      change ((g.fn 0).fn (resE0 d hd)).1 + 0 = z.1
      rw [he0, Rat.add_zero]
    · by_cases h1 : n + 1 = (d : Int) + 1
      · let g := mkResHom (trivMod d hd) (n + 1) ⟨0, Or.inr rfl⟩ ⟨z.1, Or.inl (by omega)⟩
        refine ⟨g, ⟨0, Or.inr rfl⟩, hcoc_triv g, ?_⟩
        apply Subtype.ext
        simp only [heartToSphere, h1, ↓reduceDIte]
        have he1 := congrArg Subtype.val (mkResHom_e1 (trivMod d hd) (n + 1) ⟨0, Or.inr rfl⟩ ⟨z.1, Or.inl (by omega)⟩)
        change ((g.fn (-(d : Int) - 1)).fn (resE1 d hd)).1 + 0 = z.1
        rw [he1, Rat.add_zero]
      · refine ⟨((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).zero,
          ⟨0, Or.inr rfl⟩, hcoc_triv _, ?_⟩
        apply Subtype.ext
        simp only [heartToSphere, h0, h1, ↓reduceDIte]
        change (0 : Rat) + 0 = z.1
        rw [Rat.add_zero]
        have hnp : ¬ (n + 1 = 0 ∨ n + 1 = (d : Int) + 1) := by omega
        exact (subQVec_val_eq_zero hnp z).symm

/-- Part (2a): Post-composition `ε_* : dgHom A_d P_d P_d → dgHom A_d P_d k` is a quasi-isomorphism. -/
private theorem augPostComp_isQuasiIso (d : Nat) (hd : 0 < d) :
    IsQuasiIso (dgHomPostComp (resMod d hd) (augHom d hd)) := by
  have hcast_res : ∀ {i j : Int} (hij : i = j) (u : ((resMod d hd).toCh.deg i).Carrier),
      (qCast (F := (resMod d hd).toCh.deg) hij u).1.1 = u.1.1 ∧
      (qCast (F := (resMod d hd).toCh.deg) hij u).2.1 = u.2.1 := by
    intro i j hij u; subst hij; exact ⟨rfl, rfl⟩
  constructor
  · -- Injectivity on H^{n+1}
    intro n f hcoc hcob
    rcases hcob with ⟨h0_map, hh0⟩
    -- Since `dgHom P_d k` has zero differential, `ε_*(f) = 0`
    have heps_zero : ((dgHomPostComp (resMod d hd) (augHom d hd)).f (n + 1)).fn f =
        ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).zero := by
      rw [← hh0]
      rw [resHom_eq_mkResHom (trivMod d hd) (n + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).fn h0_map)]
      have he0 : qCast (Int.zero_add (n + 1))
          ((((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).fn h0_map).fn 0 |>.fn (resE0 d hd)) =
          ((trivMod d hd).toCh.deg (n + 1)).zero := by rw [dgHom_d_e0]
      have he1 : ((((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).fn h0_map).fn (-(d : Int) - 1)).fn (resE1 d hd) =
          ((trivMod d hd).toCh.deg ((-(d : Int) - 1) + (n + 1))).zero := by
        rw [dgHom_d_e1]
        apply Subtype.ext
        have hact0 : ((trivMod d hd).act (-(d : Int)) n (loopGen d hd)
            (qCast (Int.zero_add n) ((h0_map.fn 0).fn (resE0 d hd)))).1 = 0 := by
          have hne : -(d : Int) ≠ 0 := by omega
          simp [hne]
        change (qCast (F := (trivMod d hd).toCh.deg) _ _).1 +
          -(signInt n * signInt (n * (-(d : Int))) * (qCast (F := (trivMod d hd).toCh.deg) _ _).1) = 0
        rw [qCast_trivMod_val, qCast_trivMod_val, hact0]
        change (0 : Rat) + -(signInt n * signInt (n * (-(d : Int))) * 0) = 0
        rw [Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
      rw [he0, he1]
      exact mkResHom_zero (trivMod d hd) (n + 1)
    let z := qCast (Int.zero_add (n + 1)) ((f.fn 0).fn (resE0 d hd))
    let w := (f.fn (-(d : Int) - 1)).fn (resE1 d hd)
    -- Extract cocycle equations on `z` and `w`
    have hz2 : z.2.1 = 0 := by
      have h := dgHom_d_e0 (resMod d hd) (n + 1) f
      rw [hcoc] at h
      have hv := congrArg (fun p => p.1.1) h
      rw [(hcast_res (Int.zero_add ((n + 1) + 1)) _).1] at hv
      exact hv.symm
    have hw2 : w.2.1 = signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * z.1.1 := by
      have h := dgHom_d_e1 (resMod d hd) (n + 1) f
      rw [hcoc] at h
      have hv := congrArg (fun p => p.1.1) h
      change (0 : Rat) = _ + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * _) at hv
      rw [(hcast_res _ _).1, (hcast_res _ _).1] at hv
      change (0 : Rat) = w.2.1 + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (1 * z.1.1)) at hv
      rw [Rat.one_mul] at hv
      have hadd := congrArg (· + signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * z.1.1) hv
      dsimp only at hadd
      rw [Rat.zero_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at hadd
      exact hadd.symm
    -- Extract `ε(z) = 0` and `ε(w) = 0`
    have hz1_if0 : n + 1 = 0 → z.1.1 = 0 := by
      intro h0
      have hv := congrArg (fun (g : GradedModMap (resMod d hd) (trivMod d hd) (n + 1)) =>
        ((g.fn 0).fn (resE0 d hd)).1) heps_zero
      have h0' : 0 + (n + 1) = 0 := by omega
      dsimp only [dgHomPostComp, augHom] at hv
      simp only [h0', ↓reduceDIte] at hv
      change (qCast (Int.zero_add (n + 1)) ((f.fn 0).fn (resE0 d hd))).1.1 = 0
      rw [(hcast_res (Int.zero_add (n + 1)) _).1]; exact hv
    have hw1_if0 : (-(d : Int) - 1) + (n + 1) = 0 → w.1.1 = 0 := by
      intro h0
      have hv := congrArg (fun (g : GradedModMap (resMod d hd) (trivMod d hd) (n + 1)) =>
        ((g.fn (-(d : Int) - 1)).fn (resE1 d hd)).1) heps_zero
      dsimp only [dgHomPostComp, augHom] at hv
      simp only [h0, ↓reduceDIte] at hv
      exact hv
    -- Build preimage `a ∈ P_d^n` and `b ∈ P_d^{(-d - 1) + n}`
    let a : ((resMod d hd).toCh.deg n).Carrier :=
      (⟨0, Or.inr rfl⟩, ⟨z.1.1, by
        rcases z.1.2 with ⟨h1, h2⟩ | hz0
        · by_cases hn0 : n + 1 = 0
          · exact Or.inr (hz1_if0 hn0)
          · have hle : n + (d : Int) + 1 ≤ 0 := by
              have h := int_add_le_zero_of_neg_mod_zero h1 h2 hn0; omega
            refine Or.inl ⟨hle, ?_⟩
            have hsp : n + (d : Int) + 1 = (n + 1) + (d : Int) := by omega
            rw [hsp, Int.add_emod_right, h2]
        · exact Or.inr hz0⟩)
    let b : ((resMod d hd).toCh.deg ((-(d : Int) - 1) + n)).Carrier :=
      (⟨0, Or.inr rfl⟩, ⟨w.1.1, by
        rcases w.1.2 with ⟨h1, h2⟩ | hw0
        · by_cases hn0 : (-(d : Int) - 1) + (n + 1) = 0
          · exact Or.inr (hw1_if0 hn0)
          · have hle : ((-(d : Int) - 1) + n) + (d : Int) + 1 ≤ 0 := by
              have h := int_add_le_zero_of_neg_mod_zero h1 h2 hn0; omega
            refine Or.inl ⟨hle, ?_⟩
            have hsp : ((-(d : Int) - 1) + n) + (d : Int) + 1 = ((-(d : Int) - 1) + (n + 1)) + (d : Int) := by omega
            rw [hsp, Int.add_emod_right, h2]
        · exact Or.inr hw0⟩)
    let g : ((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).deg n).Carrier := mkResHom (resMod d hd) n a b
    refine ⟨g, ?_⟩
    rw [resHom_eq_mkResHom (resMod d hd) (n + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d n).fn g),
      resHom_eq_mkResHom (resMod d hd) (n + 1) f]
    congr 1
    · -- Match `e_0` component
      rw [dgHom_d_e0, mkResHom_e0]
      apply Prod.ext <;> apply Subtype.ext
      · rfl
      · exact hz2.symm
    · -- Match `e_1` component
      rw [dgHom_d_e1, mkResHom_e0, mkResHom_e1]
      apply Prod.ext
      · apply Subtype.ext
        change _ + -(signInt n * signInt (n * (-(d : Int))) * _) = w.1.1
        rw [(hcast_res _ _).1, (hcast_res _ _).1]
        change w.1.1 + -(signInt n * signInt (n * (-(d : Int))) * (1 * 0)) = w.1.1
        rw [Rat.mul_zero, Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
      · apply Subtype.ext
        change _ + -(signInt n * signInt (n * (-(d : Int))) * _) = w.2.1
        rw [(hcast_res _ _).2, (hcast_res _ _).2, hw2]
        change 0 + -(signInt n * signInt (n * (-(d : Int))) * (signInt (-(d : Int)) * (1 * z.1.1))) = _
        rw [Rat.zero_add, Rat.one_mul, ← Rat.mul_assoc (signInt n * signInt (n * (-(d : Int)))),
          ← Rat.neg_mul, dgHom_sign_step]
  · -- Surjectivity on H^{n+1}
    intro n h _
    by_cases h0 : n + 1 = 0
    · let r := ((h.fn 0).fn (resE0 d hd)).1
      let z0 : ((resMod d hd).toCh.deg (n + 1)).Carrier :=
        (⟨r, Or.inl ⟨by omega, by rw [h0]; exact Int.zero_emod _⟩⟩, ⟨0, Or.inr rfl⟩)
      let w0 : ((resMod d hd).toCh.deg ((-(d : Int) - 1) + (n + 1))).Carrier :=
        (⟨0, Or.inr rfl⟩, ⟨signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * r,
          Or.inl ⟨by omega, by
            have h0' : ((-(d : Int) - 1) + (n + 1)) + (d : Int) + 1 = 0 := by omega
            rw [h0']; exact Int.zero_emod _⟩⟩)
      let f : ((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).deg (n + 1)).Carrier :=
        mkResHom (resMod d hd) (n + 1) z0 w0
      refine ⟨f, ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg n).zero, ?_, ?_⟩
      · -- `f` is a cocycle
        unfold IsCocycle
        rw [resHom_eq_mkResHom (resMod d hd) ((n + 1) + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f)]
        have he0 : qCast (Int.zero_add ((n + 1) + 1))
            ((((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f).fn 0 |>.fn (resE0 d hd)) =
            ((resMod d hd).toCh.deg ((n + 1) + 1)).zero := by
          rw [dgHom_d_e0, mkResHom_e0]
        have he1 : ((((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f).fn (-(d : Int) - 1)).fn (resE1 d hd) =
            ((resMod d hd).toCh.deg ((-(d : Int) - 1) + ((n + 1) + 1))).zero := by
          rw [dgHom_d_e1, mkResHom_e0, mkResHom_e1]
          apply Prod.ext
          · apply Subtype.ext
            change _ + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * _) = 0
            rw [(hcast_res _ _).1, (hcast_res _ _).1]
            change signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * r +
              -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (1 * r)) = 0
            rw [Rat.one_mul, Rat.add_comm, Rat.neg_add_cancel]
          · apply Subtype.ext
            change _ + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * _) = 0
            rw [(hcast_res _ _).2, (hcast_res _ _).2]
            change 0 + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (signInt (-(d : Int)) * (1 * 0))) = 0
            rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
        rw [he0, he1]
        exact mkResHom_zero (resMod d hd) ((n + 1) + 1)
      · -- `ε_*(f) + 0 = h`
        rw [((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).map_zero,
          ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).add_zero]
        rw [resHom_eq_mkResHom (trivMod d hd) (n + 1) (((dgHomPostComp (resMod d hd) (augHom d hd)).f (n + 1)).fn f),
          resHom_eq_mkResHom (trivMod d hd) (n + 1) h]
        congr 1
        · apply Subtype.ext
          rw [qCast_trivMod_val, qCast_trivMod_val]
          have h0' : 0 + (n + 1) = 0 := by omega
          dsimp only [dgHomPostComp, augHom]
          simp only [h0', ↓reduceDIte]
          have he0 := (hcast_res (Int.zero_add (n + 1)) ((f.fn 0).fn (resE0 d hd))).1
          rw [← he0, mkResHom_e0]
        · apply Subtype.ext
          have hne : (-(d : Int) - 1) + (n + 1) ≠ 0 := by omega
          rw [subQVec_val_eq_zero hne, subQVec_val_eq_zero hne]
    · by_cases h1 : n + 1 = (d : Int) + 1
      · let r := ((h.fn (-(d : Int) - 1)).fn (resE1 d hd)).1
        let z0 : ((resMod d hd).toCh.deg (n + 1)).Carrier := ((resMod d hd).toCh.deg (n + 1)).zero
        let w0 : ((resMod d hd).toCh.deg ((-(d : Int) - 1) + (n + 1))).Carrier :=
          (⟨r, Or.inl ⟨by omega, by
            have h0' : (-(d : Int) - 1) + (n + 1) = 0 := by omega
            rw [h0']; exact Int.zero_emod _⟩⟩, ⟨0, Or.inr rfl⟩)
        let f : ((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).deg (n + 1)).Carrier :=
          mkResHom (resMod d hd) (n + 1) z0 w0
        refine ⟨f, ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg n).zero, ?_, ?_⟩
        · unfold IsCocycle
          rw [resHom_eq_mkResHom (resMod d hd) ((n + 1) + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f)]
          have he0 : qCast (Int.zero_add ((n + 1) + 1))
              ((((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f).fn 0 |>.fn (resE0 d hd)) =
              ((resMod d hd).toCh.deg ((n + 1) + 1)).zero := by
            rw [dgHom_d_e0, mkResHom_e0]
          have he1 : ((((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).fn f).fn (-(d : Int) - 1)).fn (resE1 d hd) =
              ((resMod d hd).toCh.deg ((-(d : Int) - 1) + ((n + 1) + 1))).zero := by
            rw [dgHom_d_e1, mkResHom_e0, mkResHom_e1]
            apply Prod.ext <;> apply Subtype.ext
            · change _ + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * _) = 0
              rw [(hcast_res _ _).1, (hcast_res _ _).1]
              change 0 + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (1 * 0)) = 0
              rw [Rat.mul_zero, Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
            · change _ + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * _) = 0
              rw [(hcast_res _ _).2, (hcast_res _ _).2]
              change 0 + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (signInt (-(d : Int)) * (1 * 0))) = 0
              rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.neg_zero, Rat.add_zero]
          rw [he0, he1]
          exact mkResHom_zero (resMod d hd) ((n + 1) + 1)
        · rw [((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).map_zero,
            ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).add_zero]
          rw [resHom_eq_mkResHom (trivMod d hd) (n + 1) (((dgHomPostComp (resMod d hd) (augHom d hd)).f (n + 1)).fn f),
            resHom_eq_mkResHom (trivMod d hd) (n + 1) h]
          congr 1
          · apply Subtype.ext
            rw [subQVec_val_eq_zero h0, subQVec_val_eq_zero h0]
          · apply Subtype.ext
            have h0' : (-(d : Int) - 1) + (n + 1) = 0 := by omega
            dsimp only [dgHomPostComp, augHom]
            simp only [h0', ↓reduceDIte]
            rw [mkResHom_e1]
      · -- All other degrees: `h = 0`
        refine ⟨((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).deg (n + 1)).zero,
          ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg n).zero,
          ((dgHom (loopChainAlg d hd) (resMod d hd) (resMod d hd)).d (n + 1)).map_zero, ?_⟩
        rw [((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).d n).map_zero,
          ((dgHom (loopChainAlg d hd) (resMod d hd) (trivMod d hd)).deg (n + 1)).add_zero,
          ((dgHomPostComp (resMod d hd) (augHom d hd)).f (n + 1)).map_zero]
        symm
        rw [resHom_eq_mkResHom (trivMod d hd) (n + 1) h]
        have hz : qCast (Int.zero_add (n + 1)) ((h.fn 0).fn (resE0 d hd)) = ((trivMod d hd).toCh.deg (n + 1)).zero :=
          Subtype.ext (subQVec_val_eq_zero h0 _)
        have hw : (h.fn (-(d : Int) - 1)).fn (resE1 d hd) =
            ((trivMod d hd).toCh.deg ((-(d : Int) - 1) + (n + 1))).zero :=
          Subtype.ext (subQVec_val_eq_zero (by omega) _)
        rw [hz, hw]
        exact mkResHom_zero (trivMod d hd) (n + 1)

/-! ## Section 5: Positive Half — Conservativity on Bounded-Below & Nilpotence on Bounded Modules (Part 3) -/

/-- Acting by a degree-`p` element of `A_d` sends cocycles of `M` to cocycles of `M` (since `d_{A_d} = 0`). -/
private theorem loopAlg_act_cocycle {d : Nat} {hd : 0 < d} (M : DGMod (loopChainAlg d hd))
    (p q : Int) (a : ((loopChainAlg d hd).toCh.deg p).Carrier)
    (x : (M.toCh.deg q).Carrier) (hx : IsCocycle M.toCh q x) :
    IsCocycle M.toCh (p + q) (M.act p q a x) := by
  unfold IsCocycle at hx ⊢
  rw [M.d_act, hx]
  have hd0 : ((loopChainAlg d hd).toCh.d p).fn a = ((loopChainAlg d hd).toCh.deg (p + 1)).zero := rfl
  rw [hd0, act_zero_left, act_zero_right, qCast_zero,
    (M.toCh.deg (p + (q + 1))).smul_zero, qCast_zero, (M.toCh.deg ((p + q) + 1)).zero_add]

/-- Part (3a): Constructive conservativity of `RHom_{A_d}(k, -) = dgHom A_d P_d (-)` on
cohomologically bounded-below `A_d`-dg-modules (by elementary `Nat` induction). -/
private theorem part3a_conservativity (d : Nat) (hd : 0 < d) (M : DGMod (loopChainAlg d hd))
    (hBdd : IsBoundedBelow M.toCh)
    (hAcyc : IsAcyclic (dgHom (loopChainAlg d hd) (resMod d hd) M)) :
    IsAcyclic M.toCh := by
  rcases hBdd with ⟨N0, hN0⟩
  have hind : ∀ (k : Nat) (n : Int), n + 1 < N0 + (k : Int) →
      ∀ x : (M.toCh.deg (n + 1)).Carrier, IsCocycle M.toCh (n + 1) x → IsCoboundary M.toCh n x := by
    intro k
    induction k with
    | zero =>
      intro n hn x hx
      have hlt : n + 1 < N0 := by omega
      exact hN0 n hlt x hx
    | succ k ih =>
      intro n hn x hx
      -- `u · x` is a cocycle in degree `-(d : Int) + (n + 1) = (n - d) + 1 < N0 + k`
      have hux_coc : IsCocycle M.toCh ((n - (d : Int)) + 1)
          (qCast (show -(d : Int) + (n + 1) = (n - (d : Int)) + 1 by omega)
            (M.act (-(d : Int)) (n + 1) (loopGen d hd) x)) := by
        unfold IsCocycle
        rw [← qCast_d (show -(d : Int) + (n + 1) = (n - (d : Int)) + 1 by omega),
          loopAlg_act_cocycle M (-(d : Int)) (n + 1) (loopGen d hd) x hx, qCast_zero]
      have hlt : (n - (d : Int)) + 1 < N0 + (k : Int) := by omega
      rcases ih (n - (d : Int)) hlt _ hux_coc with ⟨w0, hw0⟩
      -- Scale `w0` by `s = signInt (n + 1) * signInt ((n + 1) * (-d))` and cast to degree `(-d - 1) + (n + 1)`
      let s := signInt (n + 1) * signInt ((n + 1) * (-(d : Int)))
      let w : (M.toCh.deg ((-(d : Int) - 1) + (n + 1))).Carrier :=
        qCast (show n - (d : Int) = (-(d : Int) - 1) + (n + 1) by omega)
          ((M.toCh.deg (n - (d : Int))).smul s w0)
      let f : ((dgHom (loopChainAlg d hd) (resMod d hd) M).deg (n + 1)).Carrier := mkResHom M (n + 1) x w
      -- Show `f` is a cocycle in `dgHom A_d P_d M`
      have hf_coc : IsCocycle (dgHom (loopChainAlg d hd) (resMod d hd) M) (n + 1) f := by
        unfold IsCocycle
        rw [resHom_eq_mkResHom M ((n + 1) + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) M).d (n + 1)).fn f)]
        have he0 : qCast (Int.zero_add ((n + 1) + 1))
            ((((dgHom (loopChainAlg d hd) (resMod d hd) M).d (n + 1)).fn f).fn 0 |>.fn (resE0 d hd)) =
            (M.toCh.deg ((n + 1) + 1)).zero := by
          rw [dgHom_d_e0, mkResHom_e0]; exact hx
        have he1 : ((((dgHom (loopChainAlg d hd) (resMod d hd) M).d (n + 1)).fn f).fn (-(d : Int) - 1)).fn (resE1 d hd) =
            (M.toCh.deg ((-(d : Int) - 1) + ((n + 1) + 1))).zero := by
          rw [dgHom_d_e1, mkResHom_e0, mkResHom_e1]
          have hdw : qCast (Int.add_assoc (-(d : Int) - 1) (n + 1) 1)
              ((M.toCh.d ((-(d : Int) - 1) + (n + 1))).fn w) =
              (M.toCh.deg ((-(d : Int) - 1) + ((n + 1) + 1))).smul s
                (qCast (show -(d : Int) + (n + 1) = (-(d : Int) - 1) + ((n + 1) + 1) by omega)
                  (M.act (-(d : Int)) (n + 1) (loopGen d hd) x)) := by
            dsimp only [w]
            rw [← qCast_d (show n - (d : Int) = (-(d : Int) - 1) + (n + 1) by omega),
              qCast_trans, (M.toCh.d (n - (d : Int))).map_smul, hw0, qCast_smul, qCast_trans]
          rw [hdw, qvec_add_right_neg]
        rw [he0, he1]
        exact mkResHom_zero M ((n + 1) + 1)
      -- By acyclicity of `dgHom A_d P_d M`, `f = d g` for some `g`
      rcases hAcyc n f hf_coc with ⟨g, hg⟩
      refine ⟨qCast (Int.zero_add n) ((g.fn 0).fn (resE0 d hd)), ?_⟩
      rw [← dgHom_d_e0 M n g, hg, mkResHom_e0]
  intro n x hx
  exact hind ((n + 1 - N0).toNat + 1) n (by omega) x hx

/-- Part (3b): On any cohomologically bounded `A_d`-dg-module `M`, the loop generator `u` acts
nilpotently on cohomology. -/
private theorem part3b_nilpotence (d : Nat) (hd : 0 < d) (M : DGMod (loopChainAlg d hd))
    (hBdd : IsBounded M.toCh) :
    ∃ K : Nat, ∀ (n : Int) (x : (M.toCh.deg n).Carrier),
      IsCocycle M.toCh n x →
      IsCoboundary M.toCh (-(K : Int) * (d : Int) + n - 1)
        (qCast (show -(K : Int) * (d : Int) + n = (-(K : Int) * (d : Int) + n - 1) + 1 by omega)
          (M.act (-(K : Int) * (d : Int)) n (loopGenPow d hd K) x)) := by
  rcases hBdd with ⟨N0, N1, hB⟩
  let K : Nat := (N1 - N0).toNat + 1
  refine ⟨K, ?_⟩
  intro n x hx
  by_cases hgt : N1 < n
  · -- `x` is already a coboundary `x = d y`, so `u^K · x = d (s • u^K · y)`
    have hxcoc : IsCocycle M.toCh ((n - 1) + 1) (qCast (show n = (n - 1) + 1 by omega) x) := by
      unfold IsCocycle
      rw [← qCast_d (show n = (n - 1) + 1 by omega), hx, qCast_zero]
    rcases hB (n - 1) (Or.inr (by omega)) _ hxcoc with ⟨y, hy⟩
    let s := signInt (-(K : Int) * (d : Int))
    refine ⟨qCast (show -(K : Int) * (d : Int) + (n - 1) = -(K : Int) * (d : Int) + n - 1 by omega)
      ((M.toCh.deg (-(K : Int) * (d : Int) + (n - 1))).smul s
        (M.act (-(K : Int) * (d : Int)) (n - 1) (loopGenPow d hd K) y)), ?_⟩
    rw [← qCast_d (show -(K : Int) * (d : Int) + (n - 1) = -(K : Int) * (d : Int) + n - 1 by omega),
      (M.toCh.d _).map_smul, M.d_act]
    have hd0 : ((loopChainAlg d hd).toCh.d (-(K : Int) * (d : Int))).fn (loopGenPow d hd K) =
        ((loopChainAlg d hd).toCh.deg (-(K : Int) * (d : Int) + 1)).zero := rfl
    rw [hd0, act_zero_left, qCast_zero, (M.toCh.deg _).zero_add,
      qCast_smul, qCast_smul, qCast_smul, ← (M.toCh.deg _).mul_smul, signInt_sq, (M.toCh.deg _).one_smul,
      qCast_trans, hy, ← qCast_act_right M (-(K : Int) * (d : Int)) (show n = (n - 1) + 1 by omega),
      qCast_trans]
  · -- `n ≤ N1`, so `-(K : Int) * (d : Int) + n < N0` and the cocycle `u^K · x` is a coboundary
    have hKd : ((N1 - N0).toNat + 1 : Int) ≤ (K : Int) * (d : Int) := by
      have hd1 : (1 : Int) ≤ (d : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hd1 (Int.natCast_nonneg K)
      rw [Int.mul_one] at hmul
      exact hmul
    have hlt : (-(K : Int) * (d : Int) + n - 1) + 1 < N0 := by
      rw [Int.neg_mul]; omega
    have hcoc : IsCocycle M.toCh ((-(K : Int) * (d : Int) + n - 1) + 1)
        (qCast (show -(K : Int) * (d : Int) + n = (-(K : Int) * (d : Int) + n - 1) + 1 by omega)
          (M.act (-(K : Int) * (d : Int)) n (loopGenPow d hd K) x)) := by
      unfold IsCocycle
      rw [← qCast_d (show -(K : Int) * (d : Int) + n = (-(K : Int) * (d : Int) + n - 1) + 1 by omega),
        loopAlg_act_cocycle M (-(K : Int) * (d : Int)) n (loopGenPow d hd K) x hx, qCast_zero]
    exact hB (-(K : Int) * (d : Int) + n - 1) (Or.inl hlt) _ hcoc

/-! ## Section 6: Negative Half — Unbounded Laurent Module `N_d = ℚ[u, u⁻¹]` (Part 4) -/

/-- The Laurent `A_d`-dg-module `N_d = ℚ[u, u⁻¹]`: `1`-dimensional in every degree divisible by `d`,
zero in all other degrees, with zero differential and invertible `u`-action. -/
private abbrev laurentMod (d : Nat) (hd : 0 < d) : DGMod (loopChainAlg d hd) where
  toCh :=
    { deg := fun n => subQVec (n % (d : Int) = 0)
      d := fun _ =>
        { fn := fun _ => ⟨0, Or.inr rfl⟩
          map_zero := rfl
          map_add := fun _ _ => Subtype.ext (Rat.add_zero 0).symm
          map_smul := fun r _ => Subtype.ext (Rat.mul_zero r).symm }
      d_sq := fun _ _ => rfl }
  act p q a m := ⟨a.1 * m.1, by
    rcases a.2 with ⟨_, hp2⟩ | ha
    · rcases m.2 with hq2 | hm
      · exact Or.inl (by rw [Int.add_emod, hp2, hq2]; exact Int.zero_emod _)
      · exact Or.inr (by rw [hm, Rat.mul_zero])
    · exact Or.inr (by rw [ha, Rat.zero_mul])⟩
  act_add_left _ _ a b m := Subtype.ext (Rat.add_mul a.1 b.1 m.1)
  act_add_right _ _ a m1 m2 := Subtype.ext (Rat.mul_add a.1 m1.1 m2.1)
  act_smul_left _ _ r a m := Subtype.ext (Rat.mul_assoc r a.1 m.1)
  act_smul_right _ _ r a m := Subtype.ext (by
    change a.1 * (r * m.1) = r * (a.1 * m.1)
    rw [← Rat.mul_assoc, Rat.mul_comm a.1 r, Rat.mul_assoc])
  act_assoc p q r a b m := by
    apply Subtype.ext
    rw [qCast_subQVec_val (P := fun n => n % (d : Int) = 0) (Int.add_assoc p q r)]
    exact Rat.mul_assoc a.1 b.1 m.1
  one_act q m := by
    apply Subtype.ext
    rw [qCast_subQVec_val (P := fun n => n % (d : Int) = 0) (Int.zero_add q)]
    exact Rat.one_mul m.1
  d_act p q a m := by
    have _ := hd
    apply Subtype.ext
    change (0 : Rat) = _ + _
    rw [qCast_subQVec_val (P := fun n => n % (d : Int) = 0) (Int.add_right_comm p 1 q),
      qCast_subQVec_val (P := fun n => n % (d : Int) = 0) (Int.add_assoc p q 1).symm]
    change (0 : Rat) = (0 : Rat) * m.1 + signInt p * (a.1 * 0)
    rw [Rat.zero_mul, Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

/-- Part (4a): `laurentMod d hd` is NOT acyclic (nonzero cohomology in degree `0`). -/
private theorem laurent_not_acyclic (d : Nat) (hd : 0 < d) :
    ¬ IsAcyclic (laurentMod d hd).toCh := by
  intro hAcyc
  let x : ((laurentMod d hd).toCh.deg ((-1) + 1)).Carrier :=
    ⟨1, Or.inl (Int.zero_emod (d : Int))⟩
  rcases hAcyc (-1) x rfl with ⟨_, hy⟩
  have hv : (0 : Rat) = 1 := congrArg Subtype.val hy
  exact absurd hv (by decide)

/-- Part (4b): Every degree of `laurentMod d hd` has dimension `≤ 1`. -/
private theorem laurent_dim_le_one (d : Nat) (hd : 0 < d) (n : Int) :
    ∃ v : ((laurentMod d hd).toCh.deg n).Carrier,
      ∀ x : ((laurentMod d hd).toCh.deg n).Carrier,
        ∃ r : Rat, x = ((laurentMod d hd).toCh.deg n).smul r v := by
  by_cases h : n % (d : Int) = 0
  · refine ⟨⟨1, Or.inl h⟩, fun x => ⟨x.1, Subtype.ext (Rat.mul_one x.1).symm⟩⟩
  · refine ⟨⟨0, Or.inr rfl⟩, fun x => ⟨0, Subtype.ext ?_⟩⟩
    change x.1 = (0 : Rat) * 0
    rw [Rat.mul_zero]
    exact subQVec_val_eq_zero h x

private theorem qCast_laurentMod_val {d : Nat} {hd : 0 < d} {i j : Int} (h : i = j)
    (x : ((laurentMod d hd).toCh.deg i).Carrier) :
    (qCast (F := (laurentMod d hd).toCh.deg) h x).1 = x.1 := by
  subst h; rfl

/-- Part (4c): Yet `dgHom A_d P_d (laurentMod d hd)` is acyclic (right-orthogonal to the heart). -/
private theorem laurent_dgHom_acyclic (d : Nat) (hd : 0 < d) :
    IsAcyclic (dgHom (loopChainAlg d hd) (resMod d hd) (laurentMod d hd)) := by
  intro n f hcoc
  let z := qCast (Int.zero_add (n + 1)) ((f.fn 0).fn (resE0 d hd))
  let w := (f.fn (-(d : Int) - 1)).fn (resE1 d hd)
  -- From `d f = 0` at `e_1`, `u · z = 0`, hence `z = 0`
  have hz0 : z.1 = 0 := by
    have h := dgHom_d_e1 (laurentMod d hd) (n + 1) f
    rw [hcoc] at h
    have hv := congrArg Subtype.val h
    change (0 : Rat) = (qCast (F := (laurentMod d hd).toCh.deg) _ _).1 +
      -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (qCast (F := (laurentMod d hd).toCh.deg) _ _).1) at hv
    rw [qCast_laurentMod_val, qCast_laurentMod_val] at hv
    change (0 : Rat) = 0 + -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int))) * (1 * z.1)) at hv
    rw [Rat.zero_add, Rat.one_mul] at hv
    have hmul := congrArg (fun r => -(signInt (n + 1) * signInt ((n + 1) * (-(d : Int)))) * r) hv
    rw [Rat.mul_zero, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.mul_assoc] at hmul
    have hsq : (signInt (n + 1) * signInt ((n + 1) * (-(d : Int)))) *
        (signInt (n + 1) * signInt ((n + 1) * (-(d : Int)))) = 1 := by
      rw [Rat.mul_assoc (signInt (n + 1)),
        ← Rat.mul_assoc (signInt ((n + 1) * (-(d : Int)))) (signInt (n + 1)),
        Rat.mul_comm (signInt ((n + 1) * (-(d : Int)))) (signInt (n + 1)),
        Rat.mul_assoc (signInt (n + 1)),
        ← Rat.mul_assoc (signInt (n + 1)) (signInt (n + 1)),
        signInt_sq, Rat.one_mul, signInt_sq]
    rw [hsq, Rat.one_mul] at hmul
    exact hmul.symm
  -- Build preimage `g = mkResHom N_d n a 0` with `a = -(signInt n * signInt (n * (-d))) * w`
  let s := signInt n * signInt (n * (-(d : Int)))
  let a : ((laurentMod d hd).toCh.deg n).Carrier :=
    ⟨-(s * w.1), by
      rcases w.2 with hw | hw
      · refine Or.inl ?_
        have hsp : (-(d : Int) - 1) + (n + 1) = n + (-1) * (d : Int) := by omega
        rw [hsp, Int.add_mul_emod_self_right] at hw
        exact hw
      · exact Or.inr (by rw [hw, Rat.mul_zero, Rat.neg_zero])⟩
  let g : ((dgHom (loopChainAlg d hd) (resMod d hd) (laurentMod d hd)).deg n).Carrier :=
    mkResHom (laurentMod d hd) n a ((laurentMod d hd).toCh.deg ((-(d : Int) - 1) + n)).zero
  refine ⟨g, ?_⟩
  rw [resHom_eq_mkResHom (laurentMod d hd) (n + 1) (((dgHom (loopChainAlg d hd) (resMod d hd) (laurentMod d hd)).d n).fn g),
    resHom_eq_mkResHom (laurentMod d hd) (n + 1) f]
  congr 1
  · rw [dgHom_d_e0]; apply Subtype.ext; exact hz0.symm
  · rw [dgHom_d_e1, mkResHom_e0]
    apply Subtype.ext
    change (qCast (F := (laurentMod d hd).toCh.deg) _ _).1 +
      -(s * (qCast (F := (laurentMod d hd).toCh.deg) _ _).1) = w.1
    rw [qCast_laurentMod_val, qCast_laurentMod_val]
    change (0 : Rat) + -(s * (1 * -(s * w.1))) = w.1
    rw [Rat.zero_add, Rat.one_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.mul_assoc]
    have hsq : s * s = 1 := by
      dsimp only [s]
      rw [Rat.mul_assoc (signInt n),
        ← Rat.mul_assoc (signInt (n * (-(d : Int)))) (signInt n),
        Rat.mul_comm (signInt (n * (-(d : Int)))) (signInt n),
        Rat.mul_assoc (signInt n),
        ← Rat.mul_assoc (signInt n) (signInt n),
        signInt_sq, Rat.one_mul, signInt_sq]
    rw [hsq, Rat.one_mul]

/-- Part (4d): The loop generator `u` acts bijectively on `laurentMod d hd`. -/
private theorem laurent_loopGen_bijective (d : Nat) (hd : 0 < d) (n : Int)
    (y : ((laurentMod d hd).toCh.deg (-(d : Int) + n)).Carrier) :
    ∃ x : ((laurentMod d hd).toCh.deg n).Carrier,
      (laurentMod d hd).act (-(d : Int)) n (loopGen d hd) x = y ∧
      ∀ x' : ((laurentMod d hd).toCh.deg n).Carrier,
        (laurentMod d hd).act (-(d : Int)) n (loopGen d hd) x' = y → x' = x := by
  let x : ((laurentMod d hd).toCh.deg n).Carrier :=
    ⟨y.1, by
      rcases y.2 with hy | hy
      · refine Or.inl ?_
        have hsp : -(d : Int) + n = n + (-1) * (d : Int) := by omega
        rw [hsp, Int.add_mul_emod_self_right] at hy
        exact hy
      · exact Or.inr hy⟩
  refine ⟨x, Subtype.ext (Rat.one_mul y.1), ?_⟩
  intro x' hx'
  apply Subtype.ext
  have hv := congrArg Subtype.val hx'
  change (1 : Rat) * x'.1 = y.1 at hv
  rw [Rat.one_mul] at hv
  exact hv

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_153344.main := by
  intro d hd
  refine ⟨resMod d hd, augHom d hd, heartToSphere d hd, laurentMod d hd,
    augHom_isQuasiIso d hd,
    augPostComp_isQuasiIso d hd,
    heartToSphere_isQuasiIso d hd,
    part3a_conservativity d hd,
    part3b_nilpotence d hd,
    laurent_not_acyclic d hd,
    fun _ _ => rfl,
    laurent_dim_le_one d hd,
    laurent_dgHom_acyclic d hd,
    laurent_loopGen_bijective d hd⟩
