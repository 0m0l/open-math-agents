import OMAStatements.S_mo_284298

namespace OMA.P_mo_284298

open OMA.S_mo_284298

/-! ### Section 1: Basic field and Fin utilities -/

private theorem add_zero (K : Field) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem mul_one (K : Field) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem add_left_cancel (K : Field) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun x => K.add (K.neg a) x) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem mul_zero (K : Field) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : Field) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem fin1_eq (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))

private abbrev f0 : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
private abbrev g0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
private abbrev g1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

private theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hv)

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ v : Fin 4, P v := by
  intro ⟨k, hk⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 _) hk)

/-! ### Section 2: Part 1 - Wildness, Coxeter invertibility, and Auslander–Reiten duality -/

private theorem wild_witness : ∃ x : Fin 4 → Int, titsForm x < 0 := by
  refine ⟨fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 2, ?_⟩
  decide

private theorem coxeter_inv_bijection (x : Fin 4 → Int) :
    coxeterMap (coxeterInv x) = x ∧ coxeterInv (coxeterMap x) = x := by
  constructor
  · funext v
    revert v; apply fin4_cases <;> (simp only [coxeterMap, coxeterInv]; omega)
  · funext v
    revert v; apply fin4_cases <;> (simp only [coxeterMap, coxeterInv]; omega)

private theorem int_ar_identity (x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 - x0 * y2 - x1 * y2 - x1 * y3 - x2 * y3 =
    -(y0 * (2 * x1 - x3) + y1 * (x0 + 2 * x1 + x2 - 2 * x3) + y2 * (x0 + 2 * x1 - x3) +
      y3 * (x1 + x2 - x3) - y0 * (x0 + 2 * x1 - x3) - y1 * (x0 + 2 * x1 - x3) -
      y1 * (x1 + x2 - x3) - y2 * (x1 + x2 - x3)) := by
  have h1 : y0 * (2 * x1 - x3) - y0 * (x0 + 2 * x1 - x3) = -(x0 * y0) := by
    rw [← Int.mul_sub, Int.mul_comm y0]
    have hsub : (2 * x1 - x3) - (x0 + 2 * x1 - x3) = -x0 := by omega
    rw [hsub, Int.neg_mul]
  have h2 : y1 * (x0 + 2 * x1 + x2 - 2 * x3) - y1 * (x0 + 2 * x1 - x3) - y1 * (x1 + x2 - x3) = -(x1 * y1) := by
    rw [← Int.mul_sub, ← Int.mul_sub, Int.mul_comm y1]
    have hsub : (x0 + 2 * x1 + x2 - 2 * x3) - (x0 + 2 * x1 - x3) - (x1 + x2 - x3) = -x1 := by omega
    rw [hsub, Int.neg_mul]
  have h3 : y2 * (x0 + 2 * x1 - x3) - y2 * (x1 + x2 - x3) = x0 * y2 + x1 * y2 - x2 * y2 := by
    rw [← Int.mul_sub, Int.mul_comm y2]
    have hsub : (x0 + 2 * x1 - x3) - (x1 + x2 - x3) = x0 + x1 - x2 := by omega
    rw [hsub, Int.sub_mul, Int.add_mul]
  have h4 : y3 * (x1 + x2 - x3) = x1 * y3 + x2 * y3 - x3 * y3 := by
    rw [Int.mul_comm y3, Int.sub_mul, Int.add_mul]
  omega

private theorem euler_ar_duality (x y : Fin 4 → Int) :
    eulerForm x y = -eulerForm y (coxeterMap x) := by
  have hw02 : Int.ofNat (wildQ4Arrows 0 2) = 1 := rfl
  have hw12 : Int.ofNat (wildQ4Arrows 1 2) = 1 := rfl
  have hw13 : Int.ofNat (wildQ4Arrows 1 3) = 1 := rfl
  have hw23 : Int.ofNat (wildQ4Arrows 2 3) = 1 := rfl
  simp only [eulerForm, hw02, hw12, hw13, hw23, Int.one_mul]
  exact int_ar_identity (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)

/-! ### Section 3: Regularity and exact Baer threshold `t = 3` via invariant cones -/

private def vS2 : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

private def InFwdCone (x : Fin 4 → Int) : Prop :=
  0 < x 3 ∧ x 3 < x 2 ∧ x 2 ≤ x 1 ∧ 0 < x 0 ∧ x 2 < x 0 + x 1

private theorem fwdCone_step {x : Fin 4 → Int} (hx : InFwdCone x) :
    InFwdCone (coxeterMap x) := by
  rcases hx with ⟨h3, h32, h21, h0, hsum⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 < x 1 + x 2 - x 3; omega
  · change x 1 + x 2 - x 3 < x 0 + 2 * x 1 - x 3; omega
  · change x 0 + 2 * x 1 - x 3 ≤ x 0 + 2 * x 1 + x 2 - 2 * x 3; omega
  · change 0 < 2 * x 1 - x 3; omega
  · change x 0 + 2 * x 1 - x 3 < (2 * x 1 - x 3) + (x 0 + 2 * x 1 + x 2 - 2 * x 3); omega

private theorem fwdCone_iter (k : Nat) :
    InFwdCone (iterMap coxeterMap (k + 4) vS2) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ k ih =>
      exact fwdCone_step ih

private def InBwdCone (x : Fin 4 → Int) : Prop :=
  0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3

private theorem bwdCone_step {x : Fin 4 → Int} (hx : InBwdCone x) :
    InBwdCone (coxeterInv x) := by
  rcases hx with ⟨h0, h01, h12, h23⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < x 2 - x 0; omega
  · change x 2 - x 0 < x 2 + x 3 - x 1; omega
  · change x 2 + x 3 - x 1 < x 2 + 2 * x 3 - x 0 - x 1; omega
  · change x 2 + 2 * x 3 - x 0 - x 1 < 2 * x 2 + 2 * x 3 - x 0 - 2 * x 1; omega

private theorem bwdCone_iter (k : Nat) :
    InBwdCone (iterMap coxeterInv (k + 3) vS2) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ k ih =>
      exact bwdCone_step ih

private theorem vS2_regular (m : Nat) :
    (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m vS2 v) ∧
    (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m vS2 v) ∧
    0 < iterMap coxeterMap m vS2 0 + iterMap coxeterMap m vS2 1 +
        iterMap coxeterMap m vS2 2 + iterMap coxeterMap m vS2 3 ∧
    0 < iterMap coxeterInv m vS2 0 + iterMap coxeterInv m vS2 1 +
        iterMap coxeterInv m vS2 2 + iterMap coxeterInv m vS2 3 := by
  have hfwd : (∀ v : Fin 4, 0 ≤ iterMap coxeterMap m vS2 v) ∧
      0 < iterMap coxeterMap m vS2 0 + iterMap coxeterMap m vS2 1 +
          iterMap coxeterMap m vS2 2 + iterMap coxeterMap m vS2 3 := by
    match m with
    | 0 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 1 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 2 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 3 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | k + 4 =>
        rcases fwdCone_iter k with ⟨h3, h32, h21, h0, _⟩
        exact ⟨fin4_cases (by omega) (by omega) (by omega) (by omega), by omega⟩
  have hbwd : (∀ v : Fin 4, 0 ≤ iterMap coxeterInv m vS2 v) ∧
      0 < iterMap coxeterInv m vS2 0 + iterMap coxeterInv m vS2 1 +
          iterMap coxeterInv m vS2 2 + iterMap coxeterInv m vS2 3 := by
    match m with
    | 0 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 1 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | 2 => exact ⟨fin4_cases (by decide) (by decide) (by decide) (by decide), by decide⟩
    | k + 3 =>
        rcases bwdCone_iter k with ⟨h0, h01, h12, h23⟩
        exact ⟨fin4_cases (by omega) (by omega) (by omega) (by omega), by omega⟩
  exact ⟨hfwd.1, hbwd.1, hfwd.2, hbwd.2⟩

private theorem baer_threshold (m : Nat) (hm : 4 ≤ m) :
    0 < eulerForm vS2 (iterMap coxeterMap m vS2) := by
  have hsub : (m - 4) + 4 = m := Nat.sub_add_cancel hm
  rw [← hsub]
  rcases fwdCone_iter (m - 4) with ⟨_, h32, _, _, _⟩
  have hw02 : Int.ofNat (wildQ4Arrows 0 2) = 1 := rfl
  have hw12 : Int.ofNat (wildQ4Arrows 1 2) = 1 := rfl
  have hw13 : Int.ofNat (wildQ4Arrows 1 3) = 1 := rfl
  have hw23 : Int.ofNat (wildQ4Arrows 2 3) = 1 := rfl
  have hv0 : vS2 0 = 0 := rfl
  have hv1 : vS2 1 = 0 := rfl
  have hv2 : vS2 2 = 1 := rfl
  have hv3 : vS2 3 = 0 := rfl
  simp only [eulerForm, hw02, hw12, hw13, hw23, hv0, hv1, hv2, hv3]
  omega

/-! ### Section 4: Explicit modules `M = S_2`, `M1 = τ S_2`, `M2 = τ² S_2`, `M3 = τ³ S_2` -/

private def repS2 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  f02 := fun _ j => Fin.elim0 j
  f12 := fun _ j => Fin.elim0 j
  f13 := fun i _ => Fin.elim0 i
  f23 := fun i _ => Fin.elim0 i

private def repM1 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
  f02 := fun i _ => Fin.elim0 i
  f12 := fun i _ => Fin.elim0 i
  f13 := fun _ _ => K.one
  f23 := fun _ j => Fin.elim0 j

private def repM2 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
  f02 := fun _ _ => K.one
  f12 := fun _ j => Fin.elim0 j
  f13 := fun i _ => Fin.elim0 i
  f23 := fun i _ => Fin.elim0 i

private def repM3 (K : Field) : Q4Rep K where
  dim := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
  f02 := fun _ j => Fin.elim0 j
  f12 := fun _ j => if j.val = 1 then K.one else K.zero
  f13 := fun _ j => if j.val = 0 then K.one else K.zero
  f23 := fun _ _ => K.one

private theorem dimVec_S2 (K : Field) : dimVec (repS2 K) = vS2 :=
  funext (fin4_cases rfl rfl rfl rfl)

private theorem dimVec_M1 (K : Field) : dimVec (repM1 K) = coxeterMap (dimVec (repS2 K)) :=
  funext (fin4_cases rfl rfl rfl rfl)

private theorem dimVec_M2 (K : Field) : dimVec (repM2 K) = coxeterMap (dimVec (repM1 K)) :=
  funext (fin4_cases rfl rfl rfl rfl)

private theorem dimVec_M3 (K : Field) : dimVec (repM3 K) = coxeterMap (dimVec (repM2 K)) :=
  funext (fin4_cases rfl rfl rfl rfl)

private theorem brick_S2 (K : Field) : IsBrick K (repS2 K) := by
  refine ⟨⟨2, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 2 f0 f0, ?_⟩⟩
  apply fin4_cases
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i j; rw [fin1_eq i, fin1_eq j]; rfl
  · intro i; exact Fin.elim0 i

private theorem brick_M1 (K : Field) : IsBrick K (repM1 K) := by
  refine ⟨⟨1, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 1 f0 f0, ?_⟩⟩
  have h13 : h.map 1 f0 f0 = h.map 3 f0 f0 := by
    have hc := congrFun (congrFun h.comm13 f0) f0
    simp only [matMul, sumFin, repM1, K.one_mul, mul_one, add_zero] at hc
    exact hc
  apply fin4_cases
  · intro i; exact Fin.elim0 i
  · intro i j; rw [fin1_eq i, fin1_eq j]; rfl
  · intro i; exact Fin.elim0 i
  · intro i j; rw [fin1_eq i, fin1_eq j]; exact h13.symm

private theorem brick_M2 (K : Field) : IsBrick K (repM2 K) := by
  refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 0 f0 f0, ?_⟩⟩
  have h02 : h.map 0 f0 f0 = h.map 2 f0 f0 := by
    have hc := congrFun (congrFun h.comm02 f0) f0
    simp only [matMul, sumFin, repM2, K.one_mul, mul_one, add_zero] at hc
    exact hc
  apply fin4_cases
  · intro i j; rw [fin1_eq i, fin1_eq j]; rfl
  · intro i; exact Fin.elim0 i
  · intro i j; rw [fin1_eq i, fin1_eq j]; exact h02.symm
  · intro i; exact Fin.elim0 i

private theorem brick_M3 (K : Field) : IsBrick K (repM3 K) := by
  refine ⟨⟨2, Nat.zero_lt_succ 0⟩, fun h => ⟨h.map 3 f0 f0, ?_⟩⟩
  let c := h.map 3 f0 f0
  have h23 : h.map 2 f0 f0 = c := by
    have hc := congrFun (congrFun h.comm23 f0) f0
    simp only [matMul, sumFin, repM3, K.one_mul, mul_one, add_zero] at hc
    exact hc
  have h1_00 : h.map 1 g0 g0 = c := by
    have hc := congrFun (congrFun h.comm13 f0) g0
    change K.add (K.mul K.one (h.map 1 g0 g0)) (K.add (K.mul K.zero (h.map 1 g1 g0)) K.zero) =
           K.add (K.mul c K.one) K.zero at hc
    rw [K.one_mul, zero_mul, add_zero, add_zero, mul_one, add_zero] at hc
    exact hc
  have h1_01 : h.map 1 g0 g1 = K.zero := by
    have hc := congrFun (congrFun h.comm13 f0) g1
    change K.add (K.mul K.one (h.map 1 g0 g1)) (K.add (K.mul K.zero (h.map 1 g1 g1)) K.zero) =
           K.add (K.mul c K.zero) K.zero at hc
    rw [K.one_mul, zero_mul, add_zero, add_zero, mul_zero, add_zero] at hc
    exact hc
  have h1_10 : h.map 1 g1 g0 = K.zero := by
    have hc := congrFun (congrFun h.comm12 f0) g0
    change K.add (K.mul K.zero (h.map 1 g0 g0)) (K.add (K.mul K.one (h.map 1 g1 g0)) K.zero) =
           K.add (K.mul (h.map 2 f0 f0) K.zero) K.zero at hc
    rw [zero_mul, K.zero_add, K.one_mul, add_zero, mul_zero, add_zero] at hc
    exact hc
  have h1_11 : h.map 1 g1 g1 = c := by
    have hc := congrFun (congrFun h.comm12 f0) g1
    change K.add (K.mul K.zero (h.map 1 g0 g1)) (K.add (K.mul K.one (h.map 1 g1 g1)) K.zero) =
           K.add (K.mul (h.map 2 f0 f0) K.one) K.zero at hc
    rw [zero_mul, K.zero_add, K.one_mul, add_zero, mul_one, add_zero] at hc
    exact hc.trans h23
  apply fin4_cases
  · intro i; exact Fin.elim0 i
  · apply fin2_cases
    · apply fin2_cases
      · exact h1_00
      · exact h1_01
    · apply fin2_cases
      · exact h1_10
      · exact h1_11
  · intro i j; rw [fin1_eq i, fin1_eq j]; exact h23
  · intro i j; rw [fin1_eq i, fin1_eq j]; rfl

private theorem no_hom_S2_M1 (K : Field) : ¬ HasNonzeroHom K (repS2 K) (repM1 K) := by
  rintro ⟨_, v, i, j, _⟩
  revert v i j
  apply fin4_cases
  · intro _ j; exact Fin.elim0 j
  · intro _ j; exact Fin.elim0 j
  · intro i _; exact Fin.elim0 i
  · intro _ j; exact Fin.elim0 j

private theorem has_hom_S2_M2 (K : Field) : HasNonzeroHom K (repS2 K) (repM2 K) := by
  let h : RepHom K (repS2 K) (repM2 K) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ j => Fin.elim0 j
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun _ => funext fun j => Fin.elim0 j
      comm12 := funext fun _ => funext fun j => Fin.elim0 j
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  exact ⟨h, 2, f0, f0, fun hz => K.zero_ne_one hz.symm⟩

private theorem no_hom_S2_M3 (K : Field) : ¬ HasNonzeroHom K (repS2 K) (repM3 K) := by
  rintro ⟨h, v, i, j, hne⟩
  revert v i j hne
  apply fin4_cases
  · intro _ j _; exact Fin.elim0 j
  · intro _ j _; exact Fin.elim0 j
  · intro i j hne
    rw [fin1_eq i, fin1_eq j] at hne
    have hc := congrFun (congrFun h.comm23 f0) f0
    simp only [matMul, sumFin, repS2, repM3, K.one_mul, add_zero] at hc
    exact hne hc
  · intro _ j _; exact Fin.elim0 j

/-! ### Section 5: Short exact sequences for `τ S_2`, `τ² S_2`, `τ³ S_2` -/

private theorem exact_000 (K : Field) (f : Mat K 0 0) (g : Mat K 0 0) :
    (∀ u : Fin 0 → K.Carrier, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 0 → K.Carrier, ∃ x : Fin 0 → K.Carrier, matVec g x = w) ∧
    (∀ x : Fin 0 → K.Carrier, (∀ i, matVec g x i = K.zero) ↔ ∃ u : Fin 0 → K.Carrier, matVec f u = x) :=
  ⟨fun _ _ j => Fin.elim0 j,
   fun _ => ⟨fun j => Fin.elim0 j, funext fun i => Fin.elim0 i⟩,
   fun _ => ⟨fun _ => ⟨fun j => Fin.elim0 j, funext fun i => Fin.elim0 i⟩, fun _ i => Fin.elim0 i⟩⟩

private theorem exact_110 (K : Field) (g : Mat K 0 1) :
    (∀ u : Fin 1 → K.Carrier, (∀ i, matVec (fun (_ _ : Fin 1) => K.one) u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 0 → K.Carrier, ∃ x : Fin 1 → K.Carrier, matVec g x = w) ∧
    (∀ x : Fin 1 → K.Carrier, (∀ i, matVec g x i = K.zero) ↔ ∃ u : Fin 1 → K.Carrier, matVec (fun (_ _ : Fin 1) => K.one) u = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu j
    rw [fin1_eq j]
    have h0 := hu 0
    simp only [matVec, sumFin, K.one_mul, add_zero] at h0
    exact h0
  · intro _; exact ⟨fun _ => K.zero, funext fun i => Fin.elim0 i⟩
  · intro x
    refine ⟨fun _ => ⟨x, funext fun i => ?_⟩, fun _ i => Fin.elim0 i⟩
    rw [fin1_eq i]; simp only [matVec, sumFin, K.one_mul, add_zero]; rfl

private theorem exact_011 (K : Field) (f : Mat K 1 0) :
    (∀ u : Fin 0 → K.Carrier, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 1 → K.Carrier, ∃ x : Fin 1 → K.Carrier, matVec (fun (_ _ : Fin 1) => K.one) x = w) ∧
    (∀ x : Fin 1 → K.Carrier, (∀ i, matVec (fun (_ _ : Fin 1) => K.one) x i = K.zero) ↔ ∃ u : Fin 0 → K.Carrier, matVec f u = x) := by
  refine ⟨fun _ _ j => Fin.elim0 j, ?_, ?_⟩
  · intro w; refine ⟨w, funext fun i => ?_⟩
    rw [fin1_eq i]; simp only [matVec, sumFin, K.one_mul, add_zero]; rfl
  · intro x
    constructor
    · intro hx; refine ⟨fun j => Fin.elim0 j, funext fun i => ?_⟩
      rw [fin1_eq i]
      have h0 := hx 0
      simp only [matVec, sumFin, K.one_mul, add_zero] at h0 ⊢
      exact h0.symm
    · rintro ⟨u, hu⟩ i
      rw [fin1_eq i, ← hu]; simp only [matVec, sumFin, mul_zero, add_zero]

private theorem exact_220 (K : Field) (g : Mat K 0 2) :
    (∀ u : Fin 2 → K.Carrier, (∀ i, matVec (fun (a b : Fin 2) => if a.val = b.val then K.one else K.zero) u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 0 → K.Carrier, ∃ x : Fin 2 → K.Carrier, matVec g x = w) ∧
    (∀ x : Fin 2 → K.Carrier, (∀ i, matVec g x i = K.zero) ↔ ∃ u : Fin 2 → K.Carrier, matVec (fun (a b : Fin 2) => if a.val = b.val then K.one else K.zero) u = x) := by
  have hid : ∀ u : Fin 2 → K.Carrier, matVec (fun (a b : Fin 2) => if a.val = b.val then K.one else K.zero) u = u := by
    intro u; funext i
    revert i; apply fin2_cases
    · change K.add (K.mul K.one (u 0)) (K.add (K.mul K.zero (u 1)) K.zero) = u 0
      rw [K.one_mul, zero_mul, add_zero, add_zero]
    · change K.add (K.mul K.zero (u 0)) (K.add (K.mul K.one (u 1)) K.zero) = u 1
      rw [zero_mul, K.zero_add, K.one_mul, add_zero]
  refine ⟨fun u hu j => by rw [← hid u]; exact hu j,
          fun _ => ⟨fun _ => K.zero, funext fun i => Fin.elim0 i⟩,
          fun x => ⟨fun _ => ⟨x, hid x⟩, fun _ i => Fin.elim0 i⟩⟩

private theorem exact_121_e0_p1 (K : Field) :
    let f : Mat K 2 1 := fun i _ => if i.val = 0 then K.one else K.zero
    let g : Mat K 1 2 := fun _ j => if j.val = 1 then K.one else K.zero
    (∀ u : Fin 1 → K.Carrier, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 1 → K.Carrier, ∃ x : Fin 2 → K.Carrier, matVec g x = w) ∧
    (∀ x : Fin 2 → K.Carrier, (∀ i, matVec g x i = K.zero) ↔ ∃ u : Fin 1 → K.Carrier, matVec f u = x) := by
  intro f g
  refine ⟨?_, ?_, ?_⟩
  · intro u hu j
    rw [fin1_eq j]
    have h0 := hu 0
    change K.add (K.mul K.one (u 0)) K.zero = K.zero at h0
    rw [K.one_mul, add_zero] at h0
    exact h0
  · intro w
    refine ⟨fun i => if i.val = 1 then w 0 else K.zero, funext fun i => ?_⟩
    rw [fin1_eq i]
    change K.add (K.mul K.zero K.zero) (K.add (K.mul K.one (w 0)) K.zero) = w 0
    rw [zero_mul, K.zero_add, K.one_mul, add_zero]
  · intro x
    constructor
    · intro hx
      have hx1 : x 1 = K.zero := by
        have h0 := hx 0
        change K.add (K.mul K.zero (x 0)) (K.add (K.mul K.one (x 1)) K.zero) = K.zero at h0
        rw [zero_mul, K.zero_add, K.one_mul, add_zero] at h0
        exact h0
      refine ⟨fun _ => x 0, funext fun i => ?_⟩
      revert i; apply fin2_cases
      · change K.add (K.mul K.one (x 0)) K.zero = x 0
        rw [K.one_mul, add_zero]
      · change K.add (K.mul K.zero (x 0)) K.zero = x 1
        rw [zero_mul, add_zero, hx1]
    · rintro ⟨u, hu⟩ i
      rw [fin1_eq i, ← hu]
      change K.add (K.mul K.zero (K.add (K.mul K.one (u 0)) K.zero))
             (K.add (K.mul K.one (K.add (K.mul K.zero (u 0)) K.zero)) K.zero) = K.zero
      rw [zero_mul, K.zero_add, zero_mul, add_zero, add_zero, mul_zero]

private theorem exact_121_e1_p0 (K : Field) :
    let f : Mat K 2 1 := fun i _ => if i.val = 1 then K.one else K.zero
    let g : Mat K 1 2 := fun _ j => if j.val = 0 then K.one else K.zero
    (∀ u : Fin 1 → K.Carrier, (∀ i, matVec f u i = K.zero) → ∀ j, u j = K.zero) ∧
    (∀ w : Fin 1 → K.Carrier, ∃ x : Fin 2 → K.Carrier, matVec g x = w) ∧
    (∀ x : Fin 2 → K.Carrier, (∀ i, matVec g x i = K.zero) ↔ ∃ u : Fin 1 → K.Carrier, matVec f u = x) := by
  intro f g
  refine ⟨?_, ?_, ?_⟩
  · intro u hu j
    rw [fin1_eq j]
    have h1 := hu 1
    change K.add (K.mul K.one (u 0)) K.zero = K.zero at h1
    rw [K.one_mul, add_zero] at h1
    exact h1
  · intro w
    refine ⟨fun i => if i.val = 0 then w 0 else K.zero, funext fun i => ?_⟩
    rw [fin1_eq i]
    change K.add (K.mul K.one (w 0)) (K.add (K.mul K.zero K.zero) K.zero) = w 0
    rw [K.one_mul, zero_mul, add_zero, add_zero]
  · intro x
    constructor
    · intro hx
      have hx0 : x 0 = K.zero := by
        have h0 := hx 0
        change K.add (K.mul K.one (x 0)) (K.add (K.mul K.zero (x 1)) K.zero) = K.zero at h0
        rw [K.one_mul, zero_mul, add_zero, add_zero] at h0
        exact h0
      refine ⟨fun _ => x 1, funext fun i => ?_⟩
      revert i; apply fin2_cases
      · change K.add (K.mul K.zero (x 1)) K.zero = x 0
        rw [zero_mul, add_zero, hx0]
      · change K.add (K.mul K.one (x 1)) K.zero = x 1
        rw [K.one_mul, add_zero]
    · rintro ⟨u, hu⟩ i
      rw [fin1_eq i, ← hu]
      change K.add (K.mul K.one (K.add (K.mul K.zero (u 0)) K.zero))
             (K.add (K.mul K.zero (K.add (K.mul K.one (u 0)) K.zero)) K.zero) = K.zero
      rw [zero_mul, add_zero, mul_zero, K.zero_add, zero_mul, add_zero]

private theorem ar_step1 (K : Field) : IsARTranslate K (repS2 K) (repM1 K) := by
  let ι : RepHom K (projRep K 3) (projRep K 2) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun i _ => Fin.elim0 i
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun _ j => Fin.elim0 j
        | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := funext fun _ => funext fun j => Fin.elim0 j
      comm12 := funext fun _ => funext fun j => Fin.elim0 j
      comm13 := funext fun _ => funext fun j => Fin.elim0 j
      comm23 := funext fun _ => funext fun j => Fin.elim0 j }
  let π : RepHom K (projRep K 2) (repS2 K) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun i _ => Fin.elim0 i
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun _ => funext fun j => Fin.elim0 j
      comm12 := funext fun _ => funext fun j => Fin.elim0 j
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  let j : RepHom K (repM1 K) (injRep K 3) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ k => Fin.elim0 k
        | ⟨1, _⟩ => fun i _ => if i.val = 0 then K.one else K.zero
        | ⟨2, _⟩ => fun _ k => Fin.elim0 k
        | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := funext fun _ => funext fun k => Fin.elim0 k
      comm12 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]
        change K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero) = K.zero
        rw [zero_mul, mul_zero, add_zero, add_zero]
      comm13 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]
        change K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero) =
               K.add (K.mul K.one K.one) K.zero
        rw [zero_mul, add_zero]
      comm23 := funext fun _ => funext fun k => Fin.elim0 k }
  let ν : RepHom K (injRep K 3) (injRep K 2) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ _ => K.one
        | ⟨1, _⟩ => fun _ k => if k.val = 1 then K.one else K.zero
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]
        rfl
      comm12 := funext fun i => funext fun k => by
        rw [fin1_eq i]
        revert k; apply fin2_cases
        · change K.add (K.mul K.one K.zero) K.zero = K.add (K.mul K.one K.zero) K.zero; rfl
        · change K.add (K.mul K.one K.one) K.zero = K.add (K.mul K.one K.one) K.zero; rfl
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  refine ⟨3, 2, ι, π, j, ν, ?_, ?_⟩
  · exact fin4_cases (exact_000 K _ _) (exact_000 K _ _) (exact_011 K _) (exact_110 K _)
  · exact fin4_cases (exact_011 K _) (exact_121_e0_p1 K) (exact_011 K _) (exact_110 K _)

private theorem ar_step2 (K : Field) : IsARTranslate K (repM1 K) (repM2 K) := by
  let ι : RepHom K (projRep K 2) (projRep K 1) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun i _ => Fin.elim0 i
        | ⟨1, _⟩ => fun _ k => Fin.elim0 k
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => if i.val = 1 then K.one else K.zero
      comm02 := funext fun _ => funext fun k => Fin.elim0 k
      comm12 := funext fun _ => funext fun k => Fin.elim0 k
      comm13 := funext fun _ => funext fun k => Fin.elim0 k
      comm23 := funext fun i => funext fun k => by
        rw [fin1_eq k]
        revert i; apply fin2_cases
        · change K.add (K.mul K.zero K.one) K.zero = K.add (K.mul K.zero K.one) K.zero; rfl
        · change K.add (K.mul K.one K.one) K.zero = K.add (K.mul K.one K.one) K.zero; rfl }
  let π : RepHom K (projRep K 1) (repM1 K) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun i _ => Fin.elim0 i
        | ⟨1, _⟩ => fun _ _ => K.one
        | ⟨2, _⟩ => fun i _ => Fin.elim0 i
        | ⟨3, _⟩ => fun _ k => if k.val = 0 then K.one else K.zero
      comm02 := funext fun i => Fin.elim0 i
      comm12 := funext fun i => Fin.elim0 i
      comm13 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]
        change K.add (K.mul K.one K.one) K.zero =
               K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero)
        rw [zero_mul, add_zero, add_zero, add_zero]
      comm23 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]
        change K.zero = K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) K.zero)
        rw [mul_zero, zero_mul, add_zero, add_zero] }
  let j : RepHom K (repM2 K) (injRep K 2) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ _ => K.one
        | ⟨1, _⟩ => fun _ k => Fin.elim0 k
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]; rfl
      comm12 := funext fun _ => funext fun k => Fin.elim0 k
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  let ν : RepHom K (injRep K 2) (injRep K 1) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun i _ => Fin.elim0 i
        | ⟨1, _⟩ => fun _ _ => K.one
        | ⟨2, _⟩ => fun i _ => Fin.elim0 i
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun i => Fin.elim0 i
      comm12 := funext fun i => Fin.elim0 i
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  refine ⟨2, 1, ι, π, j, ν, ?_, ?_⟩
  · exact fin4_cases (exact_000 K _ _) (exact_011 K _) (exact_110 K _) (exact_121_e1_p0 K)
  · exact fin4_cases (exact_110 K _) (exact_011 K _) (exact_110 K _) (exact_000 K _ _)

private theorem ar_step3 (K : Field) : IsARTranslate K (repM2 K) (repM3 K) := by
  let ι : RepHom K (projRep K 3) (projRep K 0) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ k => Fin.elim0 k
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun _ k => Fin.elim0 k
        | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := funext fun _ => funext fun k => Fin.elim0 k
      comm12 := funext fun _ => funext fun k => Fin.elim0 k
      comm13 := funext fun _ => funext fun k => Fin.elim0 k
      comm23 := funext fun _ => funext fun k => Fin.elim0 k }
  let π : RepHom K (projRep K 0) (repM2 K) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ _ => K.one
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]; rfl
      comm12 := funext fun _ => funext fun k => Fin.elim0 k
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  let j : RepHom K (repM3 K) (injRep K 3) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ k => Fin.elim0 k
        | ⟨1, _⟩ => fun a b => if a.val = b.val then K.one else K.zero
        | ⟨2, _⟩ => fun _ _ => K.one
        | ⟨3, _⟩ => fun _ _ => K.one
      comm02 := funext fun _ => funext fun k => Fin.elim0 k
      comm12 := funext fun i => funext fun k => by
        rw [fin1_eq i]
        revert k; apply fin2_cases
        · change K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero) =
                 K.add (K.mul K.one K.zero) K.zero
          rw [zero_mul, mul_zero, add_zero, add_zero]
        · change K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) K.zero) =
                 K.add (K.mul K.one K.one) K.zero
          rw [zero_mul, K.zero_add]
      comm13 := funext fun i => funext fun k => by
        rw [fin1_eq i]
        revert k; apply fin2_cases
        · change K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero) =
                 K.add (K.mul K.one K.one) K.zero
          rw [zero_mul, add_zero]
        · change K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) K.zero) =
                 K.add (K.mul K.one K.zero) K.zero
          rw [mul_zero, zero_mul, add_zero, add_zero]
      comm23 := funext fun i => funext fun k => by
        rw [fin1_eq i, fin1_eq k]; rfl }
  let ν : RepHom K (injRep K 3) (injRep K 0) :=
    { map := fun v => match v with
        | ⟨0, _⟩ => fun _ _ => K.one
        | ⟨1, _⟩ => fun i _ => Fin.elim0 i
        | ⟨2, _⟩ => fun i _ => Fin.elim0 i
        | ⟨3, _⟩ => fun i _ => Fin.elim0 i
      comm02 := funext fun i => Fin.elim0 i
      comm12 := funext fun i => Fin.elim0 i
      comm13 := funext fun i => Fin.elim0 i
      comm23 := funext fun i => Fin.elim0 i }
  refine ⟨3, 0, ι, π, j, ν, ?_, ?_⟩
  · exact fin4_cases (exact_011 K _) (exact_000 K _ _) (exact_011 K _) (exact_110 K _)
  · exact fin4_cases (exact_011 K _) (exact_220 K _) (exact_110 K _) (exact_110 K _)

end OMA.P_mo_284298

open OMA.S_mo_284298
open OMA.P_mo_284298

theorem OMA.solution : type_of% @OMA.S_mo_284298.main := by
  refine ⟨wild_witness, coxeter_inv_bijection, euler_ar_duality, fun K => ?_⟩
  refine ⟨repS2 K, repM1 K, repM2 K, repM3 K, ?_⟩
  refine ⟨rfl, brick_S2 K, by rw [dimVec_S2]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; rw [dimVec_S2]; exact vS2_regular m
  · exact ar_step1 K
  · exact ar_step2 K
  · exact ar_step3 K
  · exact brick_M1 K
  · exact brick_M2 K
  · exact brick_M3 K
  · exact dimVec_M1 K
  · exact dimVec_M2 K
  · exact dimVec_M3 K
  · exact no_hom_S2_M1 K
  · exact has_hom_S2_M2 K
  · rw [dimVec_S2]; decide
  · exact no_hom_S2_M3 K
  · intro m hm; rw [dimVec_S2]; exact baer_threshold m hm
