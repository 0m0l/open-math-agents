import OMAStatements.S_mo_261550

namespace OMA.S_mo_261550

/-! ### Section 1: Basic Abelian Group, Module, and `altSum` Lemmas -/

private lemma ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_neg_add (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (fun u => A.add (A.neg a) u) h
  rw [← A.add_assoc, ab_neg_add, A.zero_add, ← A.add_assoc, ab_neg_add, A.zero_add] at h1
  exact h1

private lemma ab_eq_neg_of_add_eq_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, A.add_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private lemma ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_eq_neg_of_add_eq_zero A (ab_neg_add A a)).symm

private lemma ab_neg_add_distrib (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero A
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
          rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a),
            ← A.add_assoc]
    _ = A.zero := by rw [A.add_neg, A.add_neg, A.zero_add]

private lemma ab_sub_eq_zero_iff (A : AbGroup) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => A.add u b) h
    rw [A.add_assoc, ab_neg_add, ab_add_zero, A.zero_add] at h1
    exact h1
  · intro h; rw [h, A.add_neg]

private lemma abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_eq_neg_of_add_eq_zero B
  rw [← f.map_add, A.add_neg, abHom_map_zero]

private lemma grpMod_act_zero {G : Grp} (M : GrpMod G) (g : G.Carrier) :
    M.act g M.ab.zero = M.ab.zero := by
  apply ab_add_left_cancel M.ab (a := M.act g M.ab.zero)
  rw [← M.act_add, M.ab.zero_add, ab_add_zero]

private lemma grpMod_act_neg {G : Grp} (M : GrpMod G) (g : G.Carrier) (m : M.ab.Carrier) :
    M.act g (M.ab.neg m) = M.ab.neg (M.act g m) := by
  apply ab_eq_neg_of_add_eq_zero M.ab
  rw [← M.act_add, M.ab.add_neg, grpMod_act_zero]

private lemma altSum_congr (A : AbGroup) {k : Nat} (a b : Fin k → A.Carrier)
    (h : ∀ i, a i = b i) : altSum A a = altSum A b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [altSum]
    rw [h 0, ih (fun j => a j.succ) (fun j => b j.succ) (fun j => h j.succ)]

private lemma altSum_zero (A : AbGroup) {k : Nat} :
    altSum A (fun _ : Fin k => A.zero) = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [altSum]
    rw [ih, ab_neg_zero, A.zero_add]

private lemma altSum_add (A : AbGroup) {k : Nat} (a b : Fin k → A.Carrier) :
    altSum A (fun i => A.add (a i) (b i)) = A.add (altSum A a) (altSum A b) := by
  induction k with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
    dsimp [altSum]
    rw [ih (fun j => a j.succ) (fun j => b j.succ), ab_neg_add_distrib]
    rw [A.add_assoc, ← A.add_assoc (b 0), A.add_comm (b 0), A.add_assoc, ← A.add_assoc]

private lemma altSum_neg (A : AbGroup) {k : Nat} (a : Fin k → A.Carrier) :
    altSum A (fun i => A.neg (a i)) = A.neg (altSum A a) := by
  induction k with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    dsimp [altSum]
    rw [ih (fun j => a j.succ), ab_neg_add_distrib]

private lemma altSum_map {A B : AbGroup} (f : AbHom A B) {k : Nat} (a : Fin k → A.Carrier) :
    f.toFun (altSum A a) = altSum B (fun i => f.toFun (a i)) := by
  induction k with
  | zero => exact abHom_map_zero f
  | succ k ih =>
    dsimp [altSum]
    rw [f.map_add, abHom_map_neg, ih (fun j => a j.succ)]

private lemma altSum_act {G : Grp} (M : GrpMod G) (g : G.Carrier) {k : Nat}
    (a : Fin k → M.ab.Carrier) :
    M.act g (altSum M.ab a) = altSum M.ab (fun i => M.act g (a i)) := by
  induction k with
  | zero => exact grpMod_act_zero M g
  | succ k ih =>
    dsimp [altSum]
    rw [M.act_add, grpMod_act_neg, ih (fun j => a j.succ)]

/-! ### Section 2: Simplicial `skipFin` Identity and Double `altSum` Cancellation -/

private lemma skipFin_skipFin {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)) (k : Fin (n + 1))
    (h : j.val < i.val) :
    skipFin i (skipFin j k) =
      skipFin ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 2))⟩
        (skipFin ⟨i.val - 1, by omega⟩ k) := by
  apply Fin.ext
  by_cases h1 : k.val < j.val
  · have h2 : k.val < i.val := Nat.lt_trans h1 h
    have h3 : k.val < i.val - 1 := by omega
    simp [skipFin, h1, h2, h3]
  · by_cases h3 : k.val < i.val - 1
    · have h2 : k.val + 1 < i.val := by omega
      simp [skipFin, h1, h2, h3]
    · have h2 : ¬ k.val + 1 < i.val := by omega
      have h4 : ¬ k.val + 1 < j.val := by omega
      simp [skipFin, h1, h2, h3, h4]

/-- Double alternating sum cancellation: if `c : Fin (m + 1) → Fin m → A` satisfies
`c i j = c ⟨j.val, _⟩ ⟨i.val - 1, _⟩` whenever `j.val < i.val`, then
`altSum (fun i => altSum (c i)) = 0`. -/
private lemma altSum_double_cancel (A : AbGroup) :
    ∀ (m : Nat) (c : Fin (m + 1) → Fin m → A.Carrier),
      (∀ (i : Fin (m + 1)) (j : Fin m) (h : j.val < i.val),
        c i j = c ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩ ⟨i.val - 1, by omega⟩) →
      altSum A (fun i => altSum A (c i)) = A.zero
  | 0, _, _ => by
    dsimp [altSum]
    rw [ab_neg_zero, A.zero_add]
  | m + 1, c, hsym => by
    show A.add (altSum A (c ⟨0, Nat.zero_lt_succ (m + 1)⟩))
      (A.neg (altSum A (fun i : Fin (m + 1) =>
        A.add (c i.succ ⟨0, Nat.zero_lt_succ m⟩)
          (A.neg (altSum A (fun j : Fin m => c i.succ j.succ)))))) = A.zero
    -- Peel off i = 0 and j = 0:
    -- altSum (fun i => altSum (c i)) = altSum (c 0) - altSum (fun i => c (i+1) 0 - altSum (fun j => c (i+1) (j+1)))
    have h1 : altSum A (fun i : Fin (m + 1) =>
        A.add (c i.succ ⟨0, Nat.zero_lt_succ m⟩) (A.neg (altSum A (fun j : Fin m => c i.succ j.succ)))) =
        A.add (altSum A (fun i : Fin (m + 1) => c i.succ ⟨0, Nat.zero_lt_succ m⟩))
          (A.neg (altSum A (fun i : Fin (m + 1) => altSum A (fun j : Fin m => c i.succ j.succ)))) := by
      rw [altSum_add, altSum_neg]
    rw [h1]
    have hdiag : altSum A (fun i : Fin (m + 1) => c i.succ ⟨0, Nat.zero_lt_succ m⟩) =
        altSum A (c ⟨0, Nat.zero_lt_succ (m + 1)⟩) := by
      apply altSum_congr
      intro i
      have hlt : (0 : Nat) < i.succ.val := Nat.zero_lt_succ i.val
      exact hsym i.succ ⟨0, Nat.zero_lt_succ m⟩ hlt
    have hih : altSum A (fun i : Fin (m + 1) => altSum A (fun j : Fin m => c i.succ j.succ)) = A.zero := by
      apply altSum_double_cancel A m (fun i j => c i.succ j.succ)
      intro i j hlt
      have hlt' : j.succ.val < i.succ.val := Nat.succ_lt_succ hlt
      have h := hsym i.succ j.succ hlt'
      have hidx1 : (⟨j.succ.val, Nat.lt_trans j.succ.isLt (Nat.lt_succ_self (m + 1))⟩ : Fin (m + 2)) =
          (⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self m)⟩ : Fin (m + 1)).succ := rfl
      have hidx2 : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) =
          (⟨i.val - 1, by omega⟩ : Fin m).succ := by
        apply Fin.ext; dsimp; omega
      rw [hidx1, hidx2] at h
      exact h
    rw [hdiag, hih, ab_neg_zero, ab_add_zero, A.add_neg]

/-! ### Section 3: Cohomology Equivalence Relation & Functoriality -/

private lemma cohomologous_refl (C : CochainComplex) (n : Nat) (z : Cocycle C n) :
    Cohomologous C n z z := by
  cases n with
  | zero => rfl
  | succ k =>
    refine ⟨(C.obj k).zero, ?_⟩
    rw [abHom_map_zero, (C.obj (k + 1)).add_neg]

private lemma cohomologous_symm (C : CochainComplex) (n : Nat) {z1 z2 : Cocycle C n}
    (h : Cohomologous C n z1 z2) : Cohomologous C n z2 z1 := by
  cases n with
  | zero => exact h.symm
  | succ k =>
    rcases h with ⟨b, hb⟩
    refine ⟨(C.obj k).neg b, ?_⟩
    rw [abHom_map_neg, hb, ab_neg_add_distrib, ab_neg_neg, (C.obj (k + 1)).add_comm]

private lemma cohomologous_trans (C : CochainComplex) (n : Nat) {z1 z2 z3 : Cocycle C n}
    (h12 : Cohomologous C n z1 z2) (h23 : Cohomologous C n z2 z3) :
    Cohomologous C n z1 z3 := by
  cases n with
  | zero => exact h12.trans h23
  | succ k =>
    rcases h12 with ⟨b1, hb1⟩
    rcases h23 with ⟨b2, hb2⟩
    refine ⟨(C.obj k).add b1 b2, ?_⟩
    rw [(C.d k).map_add, hb1, hb2]
    let A := C.obj (k + 1)
    calc A.add (A.add z1.1 (A.neg z2.1)) (A.add z2.1 (A.neg z3.1))
        = A.add z1.1 (A.add (A.add (A.neg z2.1) z2.1) (A.neg z3.1)) := by
            rw [A.add_assoc, ← A.add_assoc (A.neg z2.1)]
      _ = A.add z1.1 (A.neg z3.1) := by rw [ab_neg_add, A.zero_add]

private lemma cohom_mk_eq_iff (C : CochainComplex) (n : Nat) (z1 z2 : Cocycle C n) :
    Quot.mk (Cohomologous C n) z1 = Quot.mk (Cohomologous C n) z2 ↔ Cohomologous C n z1 z2 := by
  constructor
  · intro h
    let P : Cohomology C n → Prop :=
      Quot.lift (fun z => Cohomologous C n z1 z)
        (fun a b hab => propext ⟨fun h1a => cohomologous_trans C n h1a hab,
          fun h1b => cohomologous_trans C n h1b (cohomologous_symm C n hab)⟩)
    have hp : P (Quot.mk (Cohomologous C n) z1) := cohomologous_refl C n z1
    rw [h] at hp
    exact hp
  · exact Quot.sound

private lemma cohom_eq_zero_iff (C : CochainComplex) (n : Nat) (z : Cocycle C n) :
    Quot.mk (Cohomologous C n) z = cohZero C n ↔
      match n, z with
      | 0, z => z.1 = (C.obj 0).zero
      | k + 1, z => ∃ b : (C.obj k).Carrier, (C.d k).toFun b = z.1 := by
  rw [cohZero]
  erw [cohom_mk_eq_iff]
  cases n with
  | zero => exact Iff.rfl
  | succ k =>
    dsimp [Cohomologous]
    rw [ab_neg_zero, ab_add_zero]

/-! ### Section 4: Part 1 — Bar and Čech Complexes & Canonical Isomorphism -/

private def cechComplexImpl (G : Grp) (M : GrpMod G) : CochainComplexOn (cechAb G M) where
  d := fun n =>
    { toFun := fun F =>
        ⟨cechDiffFun G M n F, fun g x => by
          dsimp [cechDiffFun]
          rw [altSum_act]
          apply altSum_congr
          intro i
          exact F.2 g (fun j => x (skipFin i j))⟩
      map_add := fun F1 F2 => by
        apply Subtype.ext; funext x
        dsimp [cechAb, cechDiffFun]
        exact altSum_add M.ab _ _ }
  d_sq := fun n F => by
    apply Subtype.ext; funext x
    dsimp [cechAb, cechDiffFun]
    apply altSum_double_cancel M.ab (n + 2)
      (fun i j => F.1 (fun k => x (skipFin i (skipFin j k))))
    intro i j hlt
    apply congrArg F.1; funext k
    rw [skipFin_skipFin i j k hlt]

/-- Cumulative product `barToTuple g : Fin (n + 1) → G` with `0 ↦ 1`, `k+1 ↦ (tuple k) * g k`. -/
private def barToTuple (G : Grp) {n : Nat} (g : Fin n → G.Carrier) : Fin (n + 1) → G.Carrier :=
  fun i => aux i.val i.isLt
where
  aux : ∀ (k : Nat), k < n + 1 → G.Carrier
    | 0, _ => G.one
    | k + 1, hk => G.mul (aux k (Nat.lt_of_succ_lt hk)) (g ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private lemma barToTuple_zero (G : Grp) {n : Nat} (g : Fin n → G.Carrier) :
    barToTuple G g ⟨0, Nat.zero_lt_succ n⟩ = G.one := rfl

private lemma barToTuple_succ (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (j : Fin n) :
    barToTuple G g j.succ = G.mul (barToTuple G g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (g j) := rfl

private def barToCechFun (G : Grp) (M : GrpMod G) (n : Nat) (f : BarCochain G M n) :
    CechCochain G M n :=
  ⟨fun x => M.act (x ⟨0, Nat.zero_lt_succ n⟩)
      (f (fun j => G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (x j.succ))),
    fun g x => by
      dsimp only
      rw [M.act_mul]
      apply congrArg (M.act g); apply congrArg (M.act (x ⟨0, Nat.zero_lt_succ n⟩))
      apply congrArg f; funext j
      -- (g * a)⁻¹ * (g * b) = a⁻¹ * b
      have hinv : G.inv (G.mul g (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) =
          G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (G.inv g) := by
        have h1 : G.mul (G.mul g (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
            (G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (G.inv g)) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc (x _), G.mul_inv, G.one_mul, G.mul_inv]
        have h2 := congrArg (fun u => G.mul (G.inv (G.mul g (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))) u) h1
        rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
        exact h2.symm
      rw [hinv, G.mul_assoc, ← G.mul_assoc (G.inv g), G.inv_mul, G.one_mul]⟩

private def cechToBarFun (G : Grp) (M : GrpMod G) (n : Nat) (F : CechCochain G M n) :
    BarCochain G M n :=
  fun g => F.1 (barToTuple G g)

private lemma cechToBar_barToCech (G : Grp) (M : GrpMod G) (n : Nat) (f : BarCochain G M n) :
    cechToBarFun G M n (barToCechFun G M n f) = f := by
  funext g
  dsimp [cechToBarFun, barToCechFun]
  erw [barToTuple_zero, M.act_one]
  apply congrArg f; funext j
  rw [barToTuple_succ, ← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma barToCech_cechToBar (G : Grp) (M : GrpMod G) (n : Nat) (F : CechCochain G M n) :
    barToCechFun G M n (cechToBarFun G M n F) = F := by
  apply Subtype.ext; funext x
  dsimp [barToCechFun, cechToBarFun]
  erw [← F.2 (x ⟨0, Nat.zero_lt_succ n⟩)]
  apply congrArg F.1; funext i
  suffices h : ∀ (k : Nat) (hk : k < n + 1),
      G.mul (x ⟨0, Nat.zero_lt_succ n⟩)
        (barToTuple.aux G (fun j => G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (x j.succ)) k hk) =
      x ⟨k, hk⟩ by
    exact h i.val i.isLt
  intro k
  induction k with
  | zero => intro hk; exact G.mul_one _
  | succ k ih =>
    intro hk
    dsimp [barToTuple.aux]
    rw [← G.mul_assoc]
    erw [ih (Nat.lt_of_succ_lt hk)]
    rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private lemma cechToBar_comm (G : Grp) (M : GrpMod G) (n : Nat) (F : CechCochain G M n)
    (g : Fin (n + 1) → G.Carrier) :
    cechToBarFun G M (n + 1) (((cechComplexImpl G M).d n).toFun F) g =
      barDiffFun G M n (cechToBarFun G M n F) g := by
  dsimp [cechToBarFun, cechComplexImpl, cechDiffFun, barDiffFun]
  apply altSum_congr
  intro i
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have hmul : (fun j : Fin (n + 1) => barToTuple G g (skipFin i j)) =
        (fun j : Fin (n + 1) => G.mul (g ⟨0, Nat.zero_lt_succ n⟩) (barToTuple G (fun k => g k.succ) j)) := by
      funext j
      have hskip : skipFin i j = j.succ := by
        apply Fin.ext; dsimp [skipFin]; split <;> dsimp <;> omega
      rw [hskip]
      suffices h : ∀ (k : Nat) (hk : k < n + 1),
          barToTuple.aux G g (k + 1) (Nat.succ_lt_succ hk) =
          G.mul (g ⟨0, Nat.zero_lt_succ n⟩) (barToTuple.aux G (fun m => g m.succ) k hk) by
        exact h j.val j.isLt
      intro k
      induction k with
      | zero =>
        intro hk
        dsimp [barToTuple.aux]
        rw [G.one_mul, G.mul_one]
      | succ k ih =>
        intro hk
        show G.mul (barToTuple.aux G g (k + 1) (Nat.succ_lt_succ (Nat.lt_of_succ_lt hk))) (g ⟨k + 1, hk⟩) =
          G.mul (g ⟨0, Nat.zero_lt_succ n⟩) (G.mul (barToTuple.aux G (fun m => g m.succ) k (Nat.lt_of_succ_lt hk)) (g ⟨k + 1, hk⟩))
        rw [ih (Nat.lt_of_succ_lt hk), G.mul_assoc]
    rw [hmul, F.2]; rfl
  · simp only [hi0, ↓reduceIte]
    by_cases hin : i.val = n + 1
    · simp only [hin, ↓reduceIte]
      apply congrArg F.1; funext j
      have hskip : skipFin i j = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
        apply Fin.ext; dsimp [skipFin]; split <;> dsimp <;> omega
      rw [hskip]
      suffices h : ∀ (k : Nat) (hk : k < n + 1),
          barToTuple.aux G g k (Nat.lt_succ_of_lt hk) =
          barToTuple.aux G (fun m => g ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) k hk by
        exact h j.val j.isLt
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        dsimp [barToTuple.aux]
        rw [ih (Nat.lt_of_succ_lt hk)]
    · simp only [hin, ↓reduceIte]
      apply congrArg F.1; funext j
      let g' : Fin n → G.Carrier := fun m =>
        if _ : m.val + 1 < i.val then
          g ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
        else if _ : m.val + 1 = i.val then
          G.mul (g ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) (g ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩)
        else
          g ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩
      suffices h : ∀ (k : Nat) (hk : k < n + 1),
          barToTuple G g (skipFin i ⟨k, hk⟩) = barToTuple.aux G g' k hk by
        exact h j.val j.isLt
      intro k
      induction k with
      | zero =>
        intro hk
        have hskip : skipFin i ⟨0, hk⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
          apply Fin.ext; dsimp [skipFin]; split
          · rfl
          · omega
        rw [hskip]; rfl
      | succ k ih =>
        intro hk
        dsimp [barToTuple.aux]
        rw [← ih (Nat.lt_of_succ_lt hk)]
        by_cases hlt : k + 1 < i.val
        · have hs1 : skipFin i ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k, by omega⟩ := by
            apply Fin.ext; simp [skipFin, Nat.lt_trans (Nat.lt_succ_self k) hlt]
          have hs2 : skipFin i ⟨k + 1, hk⟩ = ⟨k + 1, by omega⟩ := by
            apply Fin.ext; simp [skipFin, hlt]
          rw [hs1, hs2]
          dsimp [g']; rw [if_pos hlt]; rfl
        · by_cases heq : k + 1 = i.val
          · have hs1 : skipFin i ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k, by omega⟩ := by
              apply Fin.ext; simp [skipFin, show k < i.val by omega]
            have hs2 : skipFin i ⟨k + 1, hk⟩ = ⟨k + 2, by omega⟩ := by
              apply Fin.ext; simp [skipFin, hlt]
            rw [hs1, hs2]
            dsimp [g']; rw [if_neg hlt, if_pos heq]
            dsimp [barToTuple, barToTuple.aux]
            rw [G.mul_assoc]
          · have hs1 : skipFin i ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, by omega⟩ := by
              apply Fin.ext; simp [skipFin, show ¬ k < i.val by omega]
            have hs2 : skipFin i ⟨k + 1, hk⟩ = ⟨k + 2, by omega⟩ := by
              apply Fin.ext; simp [skipFin, hlt]
            rw [hs1, hs2]
            dsimp [g']; rw [if_neg hlt, if_neg heq]; rfl

private def barComplexImpl (G : Grp) (M : GrpMod G) : CochainComplexOn (barAb G M) where
  d := fun n =>
    { toFun := barDiffFun G M n
      map_add := fun f1 f2 => by
        funext g
        dsimp [barAb, barDiffFun]
        rw [← altSum_add]
        apply altSum_congr
        intro i
        split
        · exact M.act_add _ _ _
        · split <;> rfl }
  d_sq := fun n f_raw => by
    let f : BarCochain G M n := f_raw
    funext g
    have h1 : barDiffFun G M n f = cechToBarFun G M (n + 1)
        (((cechComplexImpl G M).d n).toFun (barToCechFun G M n f)) := by
      funext g1
      rw [cechToBar_comm, cechToBar_barToCech]
    change barDiffFun G M (n + 1) (barDiffFun G M n f) g = M.ab.zero
    rw [h1]
    erw [← cechToBar_comm, (cechComplexImpl G M).d_sq]
    rfl

private def barCechIso (G : Grp) (M : GrpMod G) :
    CochainIso (barComplexImpl G M).toCC (cechComplexImpl G M).toCC where
  toMap :=
    { f := fun n =>
        { toFun := barToCechFun G M n
          map_add := fun f1 f2 => by
            apply Subtype.ext; funext x
            dsimp [barToCechFun, barAb, cechAb]
            exact M.act_add _ _ _ }
      comm := fun n f_raw => by
        let f : BarCochain G M n := f_raw
        have h : cechToBarFun G M (n + 1) (((cechComplexImpl G M).d n).toFun (barToCechFun G M n f)) =
            cechToBarFun G M (n + 1) (barToCechFun G M (n + 1) (barDiffFun G M n f)) := by
          erw [cechToBar_barToCech]
          funext g
          erw [cechToBar_comm, cechToBar_barToCech]
        have h2 := congrArg (barToCechFun G M (n + 1)) h
        erw [barToCech_cechToBar, barToCech_cechToBar] at h2
        exact h2 }
  invMap :=
    { f := fun n =>
        { toFun := cechToBarFun G M n
          map_add := fun _ _ => rfl }
      comm := fun n F => by
        funext g
        exact (cechToBar_comm G M n F g).symm }
  left_inv := cechToBar_barToCech G M
  right_inv := barToCech_cechToBar G M

/-! ### Section 5: Part 2 — `vertKerComplex`, `totComplex`, `edgeMap`, `cartanLeray`, `inflationBicomplex` -/

private def vertKerAb (K : FirstQuadBicomplex) (n : Nat) : AbGroup where
  Carrier := { x : (K.obj n 0).Carrier // (K.dv n 0).toFun x = (K.obj n 1).zero }
  zero := ⟨(K.obj n 0).zero, abHom_map_zero (K.dv n 0)⟩
  add := fun x y => ⟨(K.obj n 0).add x.1 y.1, by
    rw [(K.dv n 0).map_add, x.2, y.2, (K.obj n 1).zero_add]⟩
  neg := fun x => ⟨(K.obj n 0).neg x.1, by
    rw [abHom_map_neg, x.2, ab_neg_zero]⟩
  add_assoc := fun a b c => Subtype.ext ((K.obj n 0).add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext ((K.obj n 0).add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext ((K.obj n 0).zero_add a.1)
  add_neg := fun a => Subtype.ext ((K.obj n 0).add_neg a.1)

private def vertKerComplexImpl (K : FirstQuadBicomplex) : CochainComplex where
  obj := vertKerAb K
  d := fun n =>
    { toFun := fun x => ⟨(K.dh n 0).toFun x.1, by
        rw [K.comm n 0 x.1, x.2, abHom_map_zero]⟩
      map_add := fun a b => Subtype.ext ((K.dh n 0).map_add a.1 b.1) }
  d_sq := fun n x => Subtype.ext (K.dh_sq n 0 x.1)

private def totAb (K : FirstQuadBicomplex) (n : Nat) : AbGroup where
  Carrier := TotObj K n
  zero := fun p q _ => (K.obj p q).zero
  add := fun x y p q h => (K.obj p q).add (x p q h) (y p q h)
  neg := fun x p q h => (K.obj p q).neg (x p q h)
  add_assoc := fun a b c => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_assoc (a p q h) (b p q h) (c p q h)
  add_comm := fun a b => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_comm (a p q h) (b p q h)
  zero_add := fun a => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).zero_add (a p q h)
  add_neg := fun a => funext fun p => funext fun q => funext fun h =>
    (K.obj p q).add_neg (a p q h)

private def signPow (A : AbGroup) (p : Nat) (a : A.Carrier) : A.Carrier :=
  if p % 2 = 0 then a else A.neg a

private lemma signPow_zero (A : AbGroup) (p : Nat) : signPow A p A.zero = A.zero := by
  dsimp [signPow]; split
  · rfl
  · exact ab_neg_zero A

private lemma signPow_add (A : AbGroup) (p : Nat) (a b : A.Carrier) :
    signPow A p (A.add a b) = A.add (signPow A p a) (signPow A p b) := by
  dsimp [signPow]; split
  · rfl
  · exact ab_neg_add_distrib A a b

private lemma signPow_map {A B : AbGroup} (f : AbHom A B) (p : Nat) (a : A.Carrier) :
    f.toFun (signPow A p a) = signPow B p (f.toFun a) := by
  dsimp [signPow]; split
  · rfl
  · exact abHom_map_neg f a

private lemma signPow_succ_add (A : AbGroup) (p : Nat) (a : A.Carrier) :
    A.add (signPow A p a) (signPow A (p + 1) a) = A.zero := by
  dsimp [signPow]
  by_cases hp : p % 2 = 0
  · have hp1 : ¬ (p + 1) % 2 = 0 := by omega
    rw [if_pos hp, if_neg hp1, A.add_neg]
  · have hp1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp1, ab_neg_add]

private def totDiff (K : FirstQuadBicomplex) (n : Nat) (x : TotObj K n) : TotObj K (n + 1) :=
  fun p q hpq =>
    match p, q, hpq with
    | 0, 0, hpq => False.elim (Nat.succ_ne_zero n hpq.symm)
    | 0, q' + 1, hpq =>
        (K.dv 0 q').toFun (x 0 q' (Nat.succ.inj hpq))
    | p' + 1, 0, hpq =>
        (K.dh p' 0).toFun (x p' 0 (by omega))
    | p' + 1, q' + 1, hpq =>
        (K.obj (p' + 1) (q' + 1)).add
          ((K.dh p' (q' + 1)).toFun (x p' (q' + 1) (by omega)))
          (signPow (K.obj (p' + 1) (q' + 1)) (p' + 1)
            ((K.dv (p' + 1) q').toFun (x (p' + 1) q' (by omega))))

private def totComplexImpl (K : FirstQuadBicomplex) : CochainComplex where
  obj := totAb K
  d := fun n =>
    { toFun := totDiff K n
      map_add := fun x y => by
        funext p q hpq
        cases p with
        | zero =>
          cases q with
          | zero => exact False.elim (Nat.succ_ne_zero n hpq.symm)
          | succ q' => exact (K.dv 0 q').map_add _ _
        | succ p' =>
          cases q with
          | zero => exact (K.dh p' 0).map_add _ _
          | succ q' =>
            dsimp [totDiff, totAb]
            rw [(K.dh p' (q' + 1)).map_add, (K.dv (p' + 1) q').map_add, signPow_add]
            let A := K.obj (p' + 1) (q' + 1)
            rw [A.add_assoc, ← A.add_assoc ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)),
              A.add_comm ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)),
              A.add_assoc, ← A.add_assoc] }
  d_sq := fun n x => by
    funext p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by omega)
      | succ q' =>
        cases q' with
        | zero => exact False.elim (by omega)
        | succ q'' => exact K.dv_sq 0 q'' _
    | succ p' =>
      cases q with
      | zero =>
        cases p' with
        | zero => exact False.elim (by omega)
        | succ p'' => exact K.dh_sq p'' 0 _
      | succ q' =>
        dsimp [totDiff, totAb]
        cases p' with
        | zero =>
          cases q' with
          | zero =>
            have h1 : signPow (K.obj 1 1) 1 ((K.dv 1 0).toFun ((K.dh 0 0).toFun (x 0 0 (by omega)))) =
                (K.obj 1 1).neg ((K.dh 0 1).toFun ((K.dv 0 0).toFun (x 0 0 (by omega)))) := by
              rw [K.comm 0 0]; rfl
            rw [h1, (K.obj 1 1).add_neg]
          | succ q'' =>
            rw [(K.dv 1 (q'' + 1)).map_add, signPow_add, K.comm 0 (q'' + 1),
              signPow_map, K.dv_sq 1 q'', signPow_zero, signPow_zero, ab_add_zero]
            have h1 : signPow (K.obj 1 (q'' + 2)) 1
                ((K.dh 0 (q'' + 2)).toFun ((K.dv 0 (q'' + 1)).toFun (x 0 (q'' + 1) (by omega)))) =
                (K.obj 1 (q'' + 2)).neg
                  ((K.dh 0 (q'' + 2)).toFun ((K.dv 0 (q'' + 1)).toFun (x 0 (q'' + 1) (by omega)))) := rfl
            rw [h1, (K.obj 1 (q'' + 2)).add_neg]
        | succ p'' =>
          cases q' with
          | zero =>
            rw [(K.dh (p'' + 1) 1).map_add, K.dh_sq p'' 1, (K.obj (p'' + 2) 1).zero_add,
              signPow_map, K.comm (p'' + 1) 0]
            exact signPow_succ_add (K.obj (p'' + 2) 1) (p'' + 1) _
          | succ q'' =>
            rw [(K.dh (p'' + 1) (q'' + 2)).map_add, K.dh_sq p'' (q'' + 2),
              (K.obj (p'' + 2) (q'' + 2)).zero_add,
              (K.dv (p'' + 2) (q'' + 1)).map_add, signPow_add,
              signPow_map (K.dv (p'' + 2) (q'' + 1)), K.dv_sq (p'' + 2) q'',
              signPow_zero, signPow_zero, ab_add_zero,
              signPow_map (K.dh (p'' + 1) (q'' + 2)), K.comm (p'' + 1) (q'' + 1)]
            exact signPow_succ_add (K.obj (p'' + 2) (q'' + 2)) (p'' + 1) _

private def edgeMapImpl (K : FirstQuadBicomplex) :
    CochainMap (vertKerComplexImpl K) (totComplexImpl K) where
  f := fun n =>
    { toFun := fun x p q hpq =>
        match q, hpq with
        | 0, hpq => cast (congrArg (fun m => (K.obj m 0).Carrier) (by omega : n = p)) x.1
        | _ + 1, _ => (K.obj p _).zero
      map_add := fun x y => by
        funext p q hpq
        cases q with
        | zero =>
          have hpn : n = p := by omega
          subst hpn; rfl
        | succ q' =>
          exact ((K.obj p (q' + 1)).zero_add _).symm }
  comm := fun n x => by
    funext p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (by omega)
      | succ q' =>
        cases q' with
        | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          exact x.2
        | succ q'' =>
          exact abHom_map_zero (K.dv 0 (q'' + 1))
    | succ p' =>
      cases q with
      | zero =>
        have hpn : n = p' := by omega
        subst hpn; rfl
      | succ q' =>
        cases q' with
        | zero =>
          have hpn : n = p' + 1 := by omega
          subst hpn
          dsimp [totComplexImpl, totDiff]
          rw [abHom_map_zero, (K.obj (p' + 1) 1).zero_add, x.2, signPow_zero]
        | succ q'' =>
          dsimp [totComplexImpl, totDiff]
          rw [abHom_map_zero, abHom_map_zero, signPow_zero, (K.obj (p' + 1) (q'' + 2)).zero_add]

private def cartanLerayImpl (G : Grp) (I : GrpModComplex G) :
    FirstQuadBicomplexOn (fun p q => barAb G (I.obj q) p) where
  dh := fun p q => (barComplexImpl G (I.obj q)).d p
  dv := fun p q =>
    { toFun := fun f g => (I.d q).toAbHom.toFun (f g)
      map_add := fun f1 f2 => funext fun g => (I.d q).toAbHom.map_add (f1 g) (f2 g) }
  dh_sq := fun p q x => (barComplexImpl G (I.obj q)).d_sq p x
  dv_sq := fun p q x => funext fun g => I.d_sq q (x g)
  comm := fun p q x => by
    funext g
    dsimp [barComplexImpl, barDiffFun]
    rw [altSum_map (I.d q).toAbHom]
    apply altSum_congr
    intro i
    split
    · exact (I.d q).map_act _ _
    · split <;> rfl

private def inflationBicomplexImpl {G' G : Grp} (phi : GrpHom G' G) (I : GrpModComplex G) :
    BicomplexMap (cartanLerayImpl G I).toBC (cartanLerayImpl G' (restrictModComplex phi I)).toBC where
  f := fun p q =>
    { toFun := fun f g => f (fun i => phi.toFun (g i))
      map_add := fun _ _ => rfl }
  comm_h := fun p q f => by
    funext g
    dsimp [FirstQuadBicomplexOn.toBC, cartanLerayImpl, barComplexImpl, barDiffFun,
      restrictModComplex, restrictMod]
    apply altSum_congr
    intro i
    split
    · rfl
    · split
      · rfl
      · congr 1; funext j
        split
        · rfl
        · split
          · exact phi.map_mul _ _
          · rfl
  comm_v := fun _ _ _ => rfl

private def mapVertKer {K L : FirstQuadBicomplex} (φ : BicomplexMap K L) :
    CochainMap (vertKerComplexImpl K) (vertKerComplexImpl L) where
  f := fun n =>
    { toFun := fun x => ⟨(φ.f n 0).toFun x.1, by
        rw [φ.comm_v n 0 x.1, x.2, abHom_map_zero]⟩
      map_add := fun a b => Subtype.ext ((φ.f n 0).map_add a.1 b.1) }
  comm := fun n x => Subtype.ext (φ.comm_h n 0 x.1)

private def mapTot {K L : FirstQuadBicomplex} (φ : BicomplexMap K L) :
    CochainMap (totComplexImpl K) (totComplexImpl L) where
  f := fun n =>
    { toFun := fun x p q hpq => (φ.f p q).toFun (x p q hpq)
      map_add := fun x y => funext fun p => funext fun q => funext fun hpq =>
        (φ.f p q).map_add (x p q hpq) (y p q hpq) }
  comm := fun n x => by
    funext p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (Nat.succ_ne_zero n hpq.symm)
      | succ q' => exact φ.comm_v 0 q' _
    | succ p' =>
      cases q with
      | zero => exact φ.comm_h p' 0 _
      | succ q' =>
        dsimp [totComplexImpl, totDiff]
        rw [(φ.f (p' + 1) (q' + 1)).map_add, φ.comm_h p' (q' + 1),
          signPow_map (φ.f (p' + 1) (q' + 1)), φ.comm_v (p' + 1) q']

private lemma mapTot_edgeMap_comm {K L : FirstQuadBicomplex} (φ : BicomplexMap K L) (n : Nat)
    (c : Cohomology (vertKerComplexImpl K) n) :
    cohomologyMap (mapTot φ) n (cohomologyMap (edgeMapImpl K) n c) =
      cohomologyMap (edgeMapImpl L) n (cohomologyMap (mapVertKer φ) n c) := by
  induction c using Quot.ind with
  | _ z =>
    apply congrArg (Quot.mk (Cohomologous (totComplexImpl L) n))
    apply Subtype.ext
    funext p q hpq
    cases q with
    | zero =>
      have hpn : n = p := by omega
      subst hpn; rfl
    | succ q' =>
      exact abHom_map_zero (φ.f p (q' + 1))

/-! ### Section 6: Part 3 — Hochschild-Serre Five-Term Exact Sequence -/

private def res1Impl (K : FirstQuadBicomplex) :
    Cohomology (totComplexImpl K) 1 → E201 K :=
  fun u =>
    ⟨Quot.lift
      (fun z : Cocycle (totComplexImpl K) 1 =>
        Quot.mk (Cohomologous (colComplex K 0) 1)
          ⟨z.1 0 1 rfl, congrFun (congrFun (congrFun z.2 0) 2) rfl⟩)
      (fun z1 z2 h => by
        apply Quot.sound
        rcases h with ⟨b, hb⟩
        refine ⟨b 0 0 rfl, ?_⟩
        exact congrFun (congrFun (congrFun hb 0) 1) rfl) u,
     by
      induction u using Quot.ind with
      | _ z =>
        apply (cohom_eq_zero_iff (colComplex K 1) 1 _).mpr
        refine ⟨z.1 1 0 rfl, ?_⟩
        have h11 := congrFun (congrFun (congrFun z.2 1) 1) rfl
        dsimp [totComplexImpl, totDiff, totAb, signPow] at h11
        exact ((ab_sub_eq_zero_iff (K.obj 1 1) _ _).mp h11).symm⟩

private def transgressionRelImpl (K : FirstQuadBicomplex)
    (c : E201 K) (z : Cohomology (vertKerComplexImpl K) 2) : Prop :=
  ∃ (y : Cocycle (colComplex K 0) 1) (x : (K.obj 1 0).Carrier)
    (w : Cocycle (vertKerComplexImpl K) 2),
    Quot.mk (Cohomologous (colComplex K 0) 1) y = c.1 ∧
    (K.dh 0 1).toFun y.1 = (K.dv 1 0).toFun x ∧
    (K.dh 1 0).toFun x = w.1.1 ∧
    Quot.mk (Cohomologous (vertKerComplexImpl K) 2) w = z

private theorem hochschild_serre_five_term (K : FirstQuadBicomplex) :
    let a0 := cohomologyMap (edgeMapImpl K) 0
    let a1 := cohomologyMap (edgeMapImpl K) 1
    let a2 := cohomologyMap (edgeMapImpl K) 2
    (∀ x y, a0 x = a0 y → x = y) ∧
    (∀ y, ∃ x, a0 x = y) ∧
    (∀ x y, a1 x = a1 y → x = y) ∧
    (∀ u, (∃ x, a1 x = u) ↔ (res1Impl K u).1 = cohZero (colComplex K 0) 1) ∧
    (∀ c : E201 K, ∃ z : Cohomology (vertKerComplexImpl K) 2,
      transgressionRelImpl K c z ∧ ∀ z', transgressionRelImpl K c z' → z' = z) ∧
    (∀ c : E201 K, (∃ u, res1Impl K u = c) ↔
      transgressionRelImpl K c (cohZero (vertKerComplexImpl K) 2)) ∧
    (∀ z : Cohomology (vertKerComplexImpl K) 2,
      a2 z = cohZero (totComplexImpl K) 2 ↔ ∃ c : E201 K, transgressionRelImpl K c z) ∧
    ((∀ c : Cohomology (colComplex K 0) 1, c = cohZero (colComplex K 0) 1) →
      (∀ u, ∃ x, a1 x = u) ∧ (∀ z1 z2, a2 z1 = a2 z2 → z1 = z2)) := by
  dsimp only
  -- (3a) a0 injective
  have ha0_inj : ∀ x y, cohomologyMap (edgeMapImpl K) 0 x = cohomologyMap (edgeMapImpl K) 0 y → x = y := by
    refine Quot.ind (fun z1 => Quot.ind (fun z2 h => ?_))
    have h' := (cohom_mk_eq_iff (totComplexImpl K) 0 _ _).mp h
    apply Quot.sound
    apply Subtype.ext
    exact congrFun (congrFun (congrFun h' 0) 0) rfl
  -- (3a) a0 surjective
  have ha0_surj : ∀ y, ∃ x, cohomologyMap (edgeMapImpl K) 0 x = y := by
    refine Quot.ind (fun z => ?_)
    have hdv : (K.dv 0 0).toFun (z.1 0 0 rfl) = (K.obj 0 1).zero :=
      congrFun (congrFun (congrFun z.2 0) 1) rfl
    have hdh : (K.dh 0 0).toFun (z.1 0 0 rfl) = (K.obj 1 0).zero :=
      congrFun (congrFun (congrFun z.2 1) 0) rfl
    refine ⟨Quot.mk _ ⟨⟨z.1 0 0 rfl, hdv⟩, Subtype.ext hdh⟩, ?_⟩
    apply Quot.sound
    funext p q hpq
    cases p with
    | zero =>
      cases q with
      | zero => rfl
      | succ _ => exact False.elim (by omega)
    | succ _ => exact False.elim (by omega)
  -- (3b) a1 injective
  have ha1_inj : ∀ x y, cohomologyMap (edgeMapImpl K) 1 x = cohomologyMap (edgeMapImpl K) 1 y → x = y := by
    refine Quot.ind (fun z1 => Quot.ind (fun z2 h => ?_))
    rcases (cohom_mk_eq_iff (totComplexImpl K) 1 _ _).mp h with ⟨b, hb⟩
    apply Quot.sound
    have h01 : (K.dv 0 0).toFun (b 0 0 rfl) = (K.obj 0 1).zero := by
      have h := congrFun (congrFun (congrFun hb 0) 1) rfl
      dsimp [totComplexImpl, totDiff, totAb, edgeMapImpl] at h
      rw [ab_neg_zero, (K.obj 0 1).zero_add] at h
      exact h
    have h10 : (K.dh 0 0).toFun (b 0 0 rfl) = (K.obj 1 0).add z1.1.1 ((K.obj 1 0).neg z2.1.1) :=
      congrFun (congrFun (congrFun hb 1) 0) rfl
    exact ⟨⟨b 0 0 rfl, h01⟩, Subtype.ext h10⟩
  -- (3b) im(a1) = ker(res1)
  have ha1_exact : ∀ u, (∃ x, cohomologyMap (edgeMapImpl K) 1 x = u) ↔
      (res1Impl K u).1 = cohZero (colComplex K 0) 1 := by
    refine Quot.ind (fun z => ?_)
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quot.ind with
      | _ w =>
        apply (cohom_eq_zero_iff (colComplex K 0) 1 _).mpr
        exact ⟨(K.obj 0 0).zero, abHom_map_zero (K.dv 0 0)⟩
    · intro hres
      rcases (cohom_eq_zero_iff (colComplex K 0) 1 _).mp hres with ⟨b_raw, hb_raw⟩
      let b : (K.obj 0 0).Carrier := b_raw
      have hb : (K.dv 0 0).toFun b = z.1 0 1 rfl := hb_raw
      let x1 : (K.obj 1 0).Carrier := (K.obj 1 0).add (z.1 1 0 rfl) ((K.obj 1 0).neg ((K.dh 0 0).toFun b))
      have hx1_v : (K.dv 1 0).toFun x1 = (K.obj 1 1).zero := by
        dsimp [x1]
        rw [(K.dv 1 0).map_add, abHom_map_neg, K.comm 0 0, hb]
        have h11 := congrFun (congrFun (congrFun z.2 1) 1) rfl
        dsimp [totComplexImpl, totDiff, totAb, signPow] at h11
        have heq : (K.dh 0 1).toFun (z.1 0 1 rfl) = (K.dv 1 0).toFun (z.1 1 0 rfl) :=
          (ab_sub_eq_zero_iff (K.obj 1 1) _ _).mp h11
        rw [heq, (K.obj 1 1).add_neg]
      have hx1_h : (K.dh 1 0).toFun x1 = (K.obj 2 0).zero := by
        dsimp [x1]
        rw [(K.dh 1 0).map_add, abHom_map_neg, K.dh_sq 0 0, ab_neg_zero, ab_add_zero]
        exact congrFun (congrFun (congrFun z.2 2) 0) rfl
      refine ⟨Quot.mk _ ⟨⟨x1, hx1_v⟩, Subtype.ext hx1_h⟩, ?_⟩
      apply Quot.sound
      let b0 : TotObj K 0 := fun p q hpq =>
        match p, q, hpq with
        | 0, 0, _ => (K.obj 0 0).neg b
        | _ + 1, _, hpq => False.elim (by omega)
        | 0, _ + 1, hpq => False.elim (by omega)
      refine ⟨b0, ?_⟩
      funext p q hpq
      cases p with
      | zero =>
        cases q with
        | zero => exact False.elim (by omega)
        | succ q' =>
          cases q' with
          | zero =>
            dsimp [totComplexImpl, totDiff, totAb, edgeMapImpl, b0]
            rw [abHom_map_neg, hb, (K.obj 0 1).zero_add]
          | succ n => exact False.elim (by change 0 + (n + 2) = 1 at hpq; omega)
      | succ p' =>
        cases p' with
        | zero =>
          cases q with
          | zero =>
            dsimp [totComplexImpl, totDiff, totAb, edgeMapImpl, x1]
            rw [abHom_map_neg, (K.obj 1 0).add_comm (z.1 1 0 rfl), (K.obj 1 0).add_assoc,
              (K.obj 1 0).add_neg, ab_add_zero]
          | succ n => exact False.elim (by change 1 + (n + 1) = 1 at hpq; omega)
        | succ n => exact False.elim (by change (n + 2) + q = 1 at hpq; omega)
  -- (3c) transgression functional (exists + unique)
  have htrans_func : ∀ c : E201 K, ∃ z : Cohomology (vertKerComplexImpl K) 2,
      transgressionRelImpl K c z ∧ ∀ z', transgressionRelImpl K c z' → z' = z := by
    rintro ⟨c, hc⟩
    induction c using Quot.ind with
    | _ y =>
      rcases (cohom_eq_zero_iff (colComplex K 1) 1 _).mp hc with ⟨x_raw, hx_raw⟩
      let x : (K.obj 1 0).Carrier := x_raw
      have hx : (K.dv 1 0).toFun x = (K.dh 0 1).toFun y.1 := hx_raw
      have hw_v : (K.dv 2 0).toFun ((K.dh 1 0).toFun x) = (K.obj 2 1).zero := by
        rw [K.comm 1 0, hx]; exact K.dh_sq 0 1 y.1
      have hw_h : (K.dh 2 0).toFun ((K.dh 1 0).toFun x) = (K.obj 3 0).zero :=
        K.dh_sq 1 0 x
      let w : Cocycle (vertKerComplexImpl K) 2 := ⟨⟨(K.dh 1 0).toFun x, hw_v⟩, Subtype.ext hw_h⟩
      refine ⟨Quot.mk _ w, ⟨y, x, w, rfl, hx.symm, rfl, rfl⟩, ?_⟩
      rintro z' ⟨y', x', w', hy', hx', hw', hz'⟩
      rw [← hz']
      apply Quot.sound
      rcases (cohom_mk_eq_iff (colComplex K 0) 1 _ _).mp hy' with ⟨b_raw, hb_raw⟩
      let b : (K.obj 0 0).Carrier := b_raw
      have hb : (K.dv 0 0).toFun b = (K.obj 0 1).add y'.1 ((K.obj 0 1).neg y.1) := hb_raw
      let d1 : (K.obj 1 0).Carrier :=
        (K.obj 1 0).add ((K.obj 1 0).add x' ((K.obj 1 0).neg x)) ((K.obj 1 0).neg ((K.dh 0 0).toFun b))
      have hd1_v : (K.dv 1 0).toFun d1 = (K.obj 1 1).zero := by
        dsimp [d1]
        rw [(K.dv 1 0).map_add, (K.dv 1 0).map_add, abHom_map_neg, abHom_map_neg,
          ← hx', hx, K.comm 0 0, hb]
        erw [(K.dh 0 1).map_add, abHom_map_neg, (K.obj 1 1).add_neg]
      refine ⟨⟨d1, hd1_v⟩, Subtype.ext ?_⟩
      dsimp [vertKerComplexImpl, vertKerAb, d1, w]
      rw [(K.dh 1 0).map_add, (K.dh 1 0).map_add, abHom_map_neg, abHom_map_neg,
        K.dh_sq 0 0, ab_neg_zero, ab_add_zero, hw']
  -- (3c) im(res1) = ker(d_2)
  have htrans_ker : ∀ c : E201 K, (∃ u, res1Impl K u = c) ↔
      transgressionRelImpl K c (cohZero (vertKerComplexImpl K) 2) := by
    intro c
    constructor
    · rintro ⟨u, rfl⟩
      induction u using Quot.ind with
      | _ z =>
        let y : Cocycle (colComplex K 0) 1 := ⟨z.1 0 1 rfl, congrFun (congrFun (congrFun z.2 0) 2) rfl⟩
        have h11 := congrFun (congrFun (congrFun z.2 1) 1) rfl
        dsimp [totComplexImpl, totDiff, totAb, signPow] at h11
        have hxy : (K.dh 0 1).toFun y.1 = (K.dv 1 0).toFun (z.1 1 0 rfl) :=
          (ab_sub_eq_zero_iff (K.obj 1 1) _ _).mp h11
        have h20 : (K.dh 1 0).toFun (z.1 1 0 rfl) = (K.obj 2 0).zero :=
          congrFun (congrFun (congrFun z.2 2) 0) rfl
        exact ⟨y, z.1 1 0 rfl, ⟨((vertKerComplexImpl K).obj 2).zero,
          abHom_map_zero ((vertKerComplexImpl K).d 2)⟩, rfl, hxy, h20, rfl⟩
    · rintro ⟨y, x, w, hy, hxy, hxw, hw0⟩
      rw [cohom_eq_zero_iff] at hw0
      rcases hw0 with ⟨b, hb⟩
      let x' : (K.obj 1 0).Carrier := (K.obj 1 0).add x ((K.obj 1 0).neg b.1)
      have hx'_v : (K.dv 1 0).toFun x' = (K.dh 0 1).toFun y.1 := by
        dsimp [x']
        rw [(K.dv 1 0).map_add, abHom_map_neg, b.2, ab_neg_zero, ab_add_zero, hxy]
      have hx'_h : (K.dh 1 0).toFun x' = (K.obj 2 0).zero := by
        dsimp [x']
        have hb' : (K.dh 1 0).toFun b.1 = w.1.1 := congrArg Subtype.val hb
        rw [(K.dh 1 0).map_add, abHom_map_neg, hxw, hb', (K.obj 2 0).add_neg]
      let z1 : TotObj K 1 := fun p q hpq =>
        match p, q, hpq with
        | 1, 0, _ => x'
        | 0, 1, _ => y.1
        | 0, 0, hpq => False.elim (by omega)
        | _ + 2, _, hpq => False.elim (by omega)
        | 1, _ + 1, hpq => False.elim (by omega)
        | 0, _ + 2, hpq => False.elim (by omega)
      have hz1 : ((totComplexImpl K).d 1).toFun z1 = ((totComplexImpl K).obj 2).zero := by
        funext p q hpq
        cases p with
        | zero =>
          cases q with
          | zero => exact False.elim (by omega)
          | succ q' =>
            cases q' with
            | zero => exact False.elim (by omega)
            | succ q'' =>
              cases q'' with
              | zero => exact y.2
              | succ _ => exact False.elim (by omega)
        | succ p' =>
          cases p' with
          | zero =>
            cases q with
            | zero => exact False.elim (by omega)
            | succ q' =>
              cases q' with
              | zero =>
                dsimp [totComplexImpl, totDiff, totAb, signPow, z1]
                rw [hx'_v, (K.obj 1 1).add_neg]
              | succ _ => exact False.elim (by omega)
          | succ p'' =>
            cases p'' with
            | zero =>
              cases q with
              | zero => exact hx'_h
              | succ _ => exact False.elim (by omega)
            | succ _ => exact False.elim (by omega)
      refine ⟨Quot.mk _ ⟨z1, hz1⟩, Subtype.ext hy⟩
  -- (3c) ker(a2) = im(d_2)
  have htrans_im : ∀ z : Cohomology (vertKerComplexImpl K) 2,
      cohomologyMap (edgeMapImpl K) 2 z = cohZero (totComplexImpl K) 2 ↔
        ∃ c : E201 K, transgressionRelImpl K c z := by
    refine Quot.ind (fun w => ?_)
    constructor
    · intro h
      rcases (cohom_eq_zero_iff (totComplexImpl K) 2 _).mp h with ⟨b, hb⟩
      have h20 : (K.dh 1 0).toFun (b 1 0 rfl) = w.1.1 :=
        congrFun (congrFun (congrFun hb 2) 0) rfl
      have h11 : (K.dh 0 1).toFun (b 0 1 rfl) = (K.dv 1 0).toFun (b 1 0 rfl) := by
        have h1 := congrFun (congrFun (congrFun hb 1) 1) rfl
        dsimp [totComplexImpl, totDiff, totAb, edgeMapImpl, signPow] at h1
        exact (ab_sub_eq_zero_iff (K.obj 1 1) _ _).mp h1
      have h02 : (K.dv 0 1).toFun (b 0 1 rfl) = (K.obj 0 2).zero :=
        congrFun (congrFun (congrFun hb 0) 2) rfl
      let y : Cocycle (colComplex K 0) 1 := ⟨b 0 1 rfl, h02⟩
      have hy_e2 : cohomologyMap { f := fun q => K.dh 0 q, comm := fun q x => K.comm 0 q x } 1
          (Quot.mk (Cohomologous (colComplex K 0) 1) y) = cohZero (colComplex K 1) 1 := by
        apply (cohom_eq_zero_iff (colComplex K 1) 1 _).mpr
        exact ⟨b 1 0 rfl, h11.symm⟩
      exact ⟨⟨Quot.mk _ y, hy_e2⟩, y, b 1 0 rfl, w, rfl, h11, h20, rfl⟩
    · rintro ⟨c, y, x, w', _, hxy, hxw, hw'⟩
      rw [← hw']
      apply (cohom_eq_zero_iff (totComplexImpl K) 2 _).mpr
      let b : TotObj K 1 := fun p q hpq =>
        match p, q, hpq with
        | 1, 0, _ => x
        | 0, 1, _ => y.1
        | 0, 0, hpq => False.elim (by omega)
        | _ + 2, _, hpq => False.elim (by omega)
        | 1, _ + 1, hpq => False.elim (by omega)
        | 0, _ + 2, hpq => False.elim (by omega)
      refine ⟨b, ?_⟩
      funext p q hpq
      cases p with
      | zero =>
        cases q with
        | zero => exact False.elim (by simp at hpq)
        | succ q' =>
          cases q' with
          | zero => exact False.elim (by simp at hpq)
          | succ q'' =>
            cases q'' with
            | zero => exact y.2
            | succ _ => exact False.elim (by simp at hpq)
      | succ p' =>
        cases p' with
        | zero =>
          cases q with
          | zero => exact False.elim (by simp at hpq)
          | succ q' =>
            cases q' with
            | zero =>
              dsimp [totComplexImpl, totDiff, totAb, edgeMapImpl, signPow, b]
              rw [hxy, (K.obj 1 1).add_neg]
            | succ n => exact False.elim (by change 1 + (n + 2) = 2 at hpq; omega)
        | succ p'' =>
          cases p'' with
          | zero =>
            cases q with
            | zero => exact hxw
            | succ n => exact False.elim (by change 2 + (n + 1) = 2 at hpq; omega)
          | succ n => exact False.elim (by change (n + 3) + q = 2 at hpq; omega)
  -- (3d) Universal-cover corollary
  have hcor : (∀ c : Cohomology (colComplex K 0) 1, c = cohZero (colComplex K 0) 1) →
      (∀ u, ∃ x, cohomologyMap (edgeMapImpl K) 1 x = u) ∧
      (∀ z1 z2, cohomologyMap (edgeMapImpl K) 2 z1 = cohomologyMap (edgeMapImpl K) 2 z2 → z1 = z2) := by
    intro hvan
    refine ⟨fun u => (ha1_exact u).mpr (hvan (res1Impl K u).1), ?_⟩
    refine Quot.ind (fun w1 => Quot.ind (fun w2 h => ?_))
    -- Form w1 - w2 and show a2 [w1 - w2] = 0
    let wdiff : Cocycle (vertKerComplexImpl K) 2 :=
      ⟨(vertKerComplexImpl K).obj 2 |>.add w1.1 ((vertKerComplexImpl K).obj 2 |>.neg w2.1), by
        rw [((vertKerComplexImpl K).d 2).map_add, abHom_map_neg, w1.2, w2.2, ab_neg_zero,
          ((vertKerComplexImpl K).obj 3).zero_add]⟩
    have ha2_diff : cohomologyMap (edgeMapImpl K) 2 (Quot.mk _ wdiff) = cohZero (totComplexImpl K) 2 := by
      rcases (cohom_mk_eq_iff (totComplexImpl K) 2 _ _).mp h with ⟨b, hb⟩
      apply (cohom_eq_zero_iff (totComplexImpl K) 2 _).mpr
      refine ⟨b, ?_⟩
      rw [hb]
      funext p q hpq
      cases q with
      | zero =>
        have hp2 : 2 = p := hpq.symm
        subst hp2; rfl
      | succ q' =>
        dsimp [totComplexImpl, totAb, edgeMapImpl]
        rw [ab_neg_zero, (K.obj p (q' + 1)).zero_add]
    obtain ⟨c, htr⟩ := (htrans_im (Quot.mk _ wdiff)).mp ha2_diff
    -- Every c : E201 K has c.1 = cohZero, so c transgresses to cohZero
    have hc0 : transgressionRelImpl K c (cohZero (vertKerComplexImpl K) 2) := by
      have hc_eq : c.1 = cohZero (colComplex K 0) 1 := hvan c.1
      exact ⟨⟨(K.obj 0 1).zero, abHom_map_zero (K.dv 0 1)⟩, (K.obj 1 0).zero,
        ⟨(vertKerComplexImpl K).obj 2 |>.zero, abHom_map_zero ((vertKerComplexImpl K).d 2)⟩,
        hc_eq.symm, by rw [abHom_map_zero, abHom_map_zero], abHom_map_zero (K.dh 1 0), rfl⟩
    obtain ⟨z0, _, huniq⟩ := htrans_func c
    have hdiff0 : Quot.mk (Cohomologous (vertKerComplexImpl K) 2) wdiff = cohZero (vertKerComplexImpl K) 2 :=
      (huniq _ htr).trans (huniq _ hc0).symm
    rw [cohom_eq_zero_iff] at hdiff0
    rcases hdiff0 with ⟨b, hb⟩
    exact Quot.sound ⟨b, hb⟩
  exact ⟨ha0_inj, ha0_surj, ha1_inj, ha1_exact, htrans_func, htrans_ker, htrans_im, hcor⟩

/-! ### Section 7: Part 4 — Concrete `Z/2Z` Witnesses -/

private def unitAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl

private def witnessI1 : GrpModComplex unitGrp where
  obj := fun q => match q with
    | 2 => trivialMod unitGrp z2Ab
    | _ => trivialMod unitGrp unitAb
  d := fun q =>
    { toAbHom :=
        { toFun := fun _ => (match q + 1 with | 2 => trivialMod unitGrp z2Ab | _ => trivialMod unitGrp unitAb).ab.zero
          map_add := fun _ _ => ((match q + 1 with | 2 => trivialMod unitGrp z2Ab | _ => trivialMod unitGrp unitAb).ab.zero_add _).symm }
      map_act := fun g _ => (grpMod_act_zero _ g).symm }
  d_sq := fun _ _ => rfl

private theorem witness1_props :
    let K1 := (cartanLerayImpl unitGrp witnessI1).toBC
    (∀ z : Cohomology (vertKerComplexImpl K1) 2, z = cohZero (vertKerComplexImpl K1) 2) ∧
    (∃ u : Cohomology (totComplexImpl K1) 2, u ≠ cohZero (totComplexImpl K1) 2) := by
  dsimp only
  let K1 := (cartanLerayImpl unitGrp witnessI1).toBC
  constructor
  · refine Quot.ind (fun z => ?_)
    apply congrArg (Quot.mk (Cohomologous (vertKerComplexImpl K1) 2))
    apply Subtype.ext; apply Subtype.ext; funext g
    rfl
  · let u0 : TotObj K1 2 := fun p q hpq =>
      match p, q, hpq with
      | 0, 2, _ => fun _ => (true : Bool)
      | _, _, _ => (K1.obj _ _).zero
    have hu0 : ((totComplexImpl K1).d 2).toFun u0 = ((totComplexImpl K1).obj 3).zero := by
      funext p q hpq
      cases p with
      | zero =>
        cases q with
        | zero => exact False.elim (by omega)
        | succ q' =>
          cases q' with
          | zero => exact False.elim (by omega)
          | succ q'' =>
            cases q'' with
            | zero => exact False.elim (by omega)
            | succ q''' =>
              cases q''' with
              | zero => funext g; rfl
              | succ _ => exact False.elim (by omega)
      | succ p' =>
        cases q with
        | zero => funext g; rfl
        | succ q' =>
          cases p' with
          | zero =>
            cases q' with
            | zero => exact False.elim (by omega)
            | succ q'' =>
              cases q'' with
              | zero =>
                funext g
                rfl
              | succ _ => exact False.elim (by omega)
          | succ p'' =>
            cases p'' with
            | zero =>
              cases q' with
              | zero => funext g; rfl
              | succ _ => exact False.elim (by omega)
            | succ _ => exact False.elim (by omega)
    refine ⟨Quot.mk _ ⟨u0, hu0⟩, ?_⟩
    intro h
    rcases (cohom_eq_zero_iff (totComplexImpl K1) 2 _).mp h with ⟨b, hb⟩
    have h02 := congrFun (congrFun (congrFun (congrFun hb 0) 2) rfl) (fun i => Fin.elim0 i)
    dsimp [totComplexImpl, totDiff, K1, cartanLerayImpl, FirstQuadBicomplexOn.toBC,
      witnessI1, u0] at h02
    exact Bool.false_ne_true h02

private def witnessI2 : GrpModComplex z2Grp where
  obj := fun q => match q with
    | 0 => trivialMod z2Grp z2Ab
    | _ + 1 => trivialMod z2Grp unitAb
  d := fun _ =>
    { toAbHom :=
        { toFun := fun _ => ()
          map_add := fun _ _ => rfl }
      map_act := fun _ _ => rfl }
  d_sq := fun _ _ => rfl

private theorem witness2_props :
    let K2 := (cartanLerayImpl z2Grp witnessI2).toBC
    witnessI2.obj 0 = trivialMod z2Grp z2Ab ∧
    (∃ z1 : Cohomology (vertKerComplexImpl K2) 1,
      cohomologyMap (edgeMapImpl K2) 1 z1 ≠ cohZero (totComplexImpl K2) 1) ∧
    (∃ z2 : Cohomology (vertKerComplexImpl K2) 2,
      cohomologyMap (edgeMapImpl K2) 2 z2 ≠ cohZero (totComplexImpl K2) 2) := by
  dsimp only
  let K2 := (cartanLerayImpl z2Grp witnessI2).toBC
  refine ⟨rfl, ?_, ?_⟩
  · -- Degree 1: f1 (g) = g 0
    let f1 : BarCochain z2Grp (trivialMod z2Grp z2Ab) 1 := fun g => g ⟨0, Nat.zero_lt_succ 0⟩
    have hf1 : barDiffFun z2Grp (trivialMod z2Grp z2Ab) 1 f1 = (barAb z2Grp (trivialMod z2Grp z2Ab) 2).zero := by
      funext g
      dsimp [barDiffFun, altSum, f1, trivialMod, z2Ab, z2Grp, barAb]
      have h01 : ∀ a b : Bool, (b ^^ ((a ^^ b) ^^ (a ^^ false))) = false := by decide
      exact h01 (g 0) (g 1)
    refine ⟨Quot.mk _ ⟨⟨f1, rfl⟩, Subtype.ext hf1⟩, ?_⟩
    intro h
    rcases (cohom_eq_zero_iff (totComplexImpl K2) 1 _).mp h with ⟨b, hb⟩
    have h10 := congrFun (congrFun (congrFun (congrFun hb 1) 0) rfl) (fun _ => true)
    dsimp [totComplexImpl, totDiff, edgeMapImpl, K2, cartanLerayImpl, FirstQuadBicomplexOn.toBC,
      barComplexImpl, barDiffFun, altSum, witnessI2, trivialMod, z2Ab, z2Grp, f1] at h10
    have h10' : ∀ a : Bool, (a ^^ (a ^^ false)) = true → False := by decide
    exact h10' (b 0 0 rfl (fun _ => true)) h10
  · -- Degree 2: f2 (g0, g1) = g0 && g1
    let f2 : BarCochain z2Grp (trivialMod z2Grp z2Ab) 2 :=
      fun g => g ⟨0, by decide⟩ && g ⟨1, by decide⟩
    have hf2 : barDiffFun z2Grp (trivialMod z2Grp z2Ab) 2 f2 = (barAb z2Grp (trivialMod z2Grp z2Ab) 3).zero := by
      funext g
      dsimp [barDiffFun, altSum, f2, trivialMod, z2Ab, z2Grp, barAb]
      have h012 : ∀ a b c : Bool,
          (b && c ^^ ((a ^^ b) && c ^^ (a && (b ^^ c) ^^ (a && b ^^ false)))) = false := by decide
      exact h012 (g 0) (g 1) (g 2)
    refine ⟨Quot.mk _ ⟨⟨f2, rfl⟩, Subtype.ext hf2⟩, ?_⟩
    intro h
    rcases (cohom_eq_zero_iff (totComplexImpl K2) 2 _).mp h with ⟨b, hb⟩
    have htt := congrFun (congrFun (congrFun (congrFun hb 2) 0) rfl) (fun _ => true)
    have hff := congrFun (congrFun (congrFun (congrFun hb 2) 0) rfl) (fun _ => false)
    dsimp [totComplexImpl, totDiff, edgeMapImpl, K2, cartanLerayImpl, FirstQuadBicomplexOn.toBC,
      barComplexImpl, barDiffFun, altSum, witnessI2, trivialMod, z2Ab, z2Grp, f2] at htt hff
    have heq1 : (fun j : Fin 1 => if j.val + 1 = 1 then (true ^^ true) else true) = (fun _ : Fin 1 => false) :=
      funext fun j => by simp
    have heq2 : (fun j : Fin 1 => if j.val + 1 = 1 then (false ^^ false) else false) = (fun _ : Fin 1 => false) :=
      funext fun j => by simp
    rw [heq1] at htt
    rw [heq2] at hff
    have hcontra : ∀ a b : Bool, (a ^^ (b ^^ (a ^^ false))) = true →
        (b ^^ (b ^^ (b ^^ false))) = false → False := by decide
    exact hcontra (b 1 0 rfl (fun _ => true)) (b 1 0 rfl (fun _ => false)) htt hff

end OMA.S_mo_261550

/-! ### Section 8: Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_261550.main := by
  open OMA.S_mo_261550 in
  refine ⟨barComplexImpl, cechComplexImpl, vertKerComplexImpl, totComplexImpl,
    edgeMapImpl, cartanLerayImpl, fun phi I => inflationBicomplexImpl phi I,
    res1Impl, transgressionRelImpl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨barCechIso G M⟩⟩
  · intro K n
    exact ⟨rfl, rfl⟩
  · intro G' G phi I
    exact ⟨fun _ _ _ _ => rfl, mapVertKer (inflationBicomplexImpl phi I),
      mapTot (inflationBicomplexImpl phi I),
      mapTot_edgeMap_comm (inflationBicomplexImpl phi I)⟩
  · exact hochschild_serre_five_term
  · exact ⟨witnessI1, witness1_props⟩
  · exact ⟨witnessI2, witness2_props⟩
