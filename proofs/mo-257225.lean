import OMAStatements.S_mo_257225

namespace OMA.P_mo_257225

open OMA.S_mo_257225

/-! ### Section 1: Generic Signed-Word and SimpleGroup Utilities -/

private def invLetter {α : Type} (l : Signed α) : Signed α :=
  (!l.1, l.2)

private def invWord {α : Type} (w : List (Signed α)) : List (Signed α) :=
  w.reverse.map invLetter

private theorem invWord_append {α : Type} (u v : List (Signed α)) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.reverse_append, List.map_append]

private theorem mul_left_cancel {G : Type} (sG : SimpleGroup G) {a b c : G}
    (h : sG.mul a b = sG.mul a c) : b = c := by
  have h1 := congrArg (sG.mul (sG.inv a)) h
  rw [← sG.mul_assoc, ← sG.mul_assoc, sG.inv_mul_cancel, sG.one_mul, sG.one_mul] at h1
  exact h1

private theorem mul_right_cancel {G : Type} (sG : SimpleGroup G) {a b c : G}
    (h : sG.mul a c = sG.mul b c) : a = b := by
  have h1 := congrArg (fun x => sG.mul x (sG.inv c)) h
  rw [sG.mul_assoc, sG.mul_assoc, sG.mul_inv_cancel, sG.mul_one, sG.mul_one] at h1
  exact h1

private theorem inv_unique {G : Type} (sG : SimpleGroup G) {a b : G}
    (h : sG.mul a b = sG.one) : b = sG.inv a := by
  apply mul_left_cancel sG (a := a)
  rw [h, sG.mul_inv_cancel]

private theorem inv_mul {G : Type} (sG : SimpleGroup G) (a b : G) :
    sG.inv (sG.mul a b) = sG.mul (sG.inv b) (sG.inv a) := by
  symm
  apply inv_unique sG
  rw [sG.mul_assoc, ← sG.mul_assoc b, sG.mul_inv_cancel, sG.one_mul, sG.mul_inv_cancel]

private theorem hom_map_one {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (φ : GroupHom sG sH) : φ.toFun sG.one = sH.one := by
  apply mul_left_cancel sH (a := φ.toFun sG.one)
  rw [← φ.map_mul, sG.one_mul, sH.mul_one]

private theorem hom_map_inv {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (φ : GroupHom sG sH) (a : G) : φ.toFun (sG.inv a) = sH.inv (φ.toFun a) := by
  apply inv_unique sH
  rw [← φ.map_mul, sG.mul_inv_cancel, hom_map_one]

private theorem hom_ext {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    {φ ψ : GroupHom sG sH} (h : ∀ x : G, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext x
  exact h x

private def npow {G : Type} (sG : SimpleGroup G) (a : G) : Nat → G
  | 0 => sG.one
  | k + 1 => sG.mul (npow sG a k) a

private theorem npow_add {G : Type} (sG : SimpleGroup G) (a : G) (m n : Nat) :
    npow sG a (m + n) = sG.mul (npow sG a m) (npow sG a n) := by
  induction n with
  | zero => simp [npow, sG.mul_one]
  | succ k ih =>
    rw [Nat.add_succ, npow, npow, ih, sG.mul_assoc]

private theorem npow_mul {G : Type} (sG : SimpleGroup G) (a : G) (m n : Nat) :
    npow sG a (m * n) = npow sG (npow sG a m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, npow_add, npow, ih]

private theorem npow_one_eq_one {G : Type} (sG : SimpleGroup G) (k : Nat) :
    npow sG sG.one k = sG.one := by
  induction k with
  | zero => rfl
  | succ m ih => rw [npow, ih, sG.one_mul]

private theorem hom_map_npow {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (φ : GroupHom sG sH) (a : G) (k : Nat) :
    φ.toFun (npow sG a k) = npow sH (φ.toFun a) k := by
  induction k with
  | zero => exact hom_map_one φ
  | succ m ih => rw [npow, npow, φ.map_mul, ih]

private def zpow {G : Type} (sG : SimpleGroup G) (a : G) : Int → G
  | Int.ofNat k => npow sG a k
  | Int.negSucc k => sG.inv (npow sG a (k + 1))

private theorem zpow_zero {G : Type} (sG : SimpleGroup G) (a : G) : zpow sG a 0 = sG.one := rfl

private theorem zpow_one {G : Type} (sG : SimpleGroup G) (a : G) : zpow sG a 1 = a := by
  change sG.mul sG.one a = a
  exact sG.one_mul a

private theorem npow_cancel_right {G : Type} (sG : SimpleGroup G) (a : G) (m n : Nat) :
    sG.mul (npow sG a (m + n)) (sG.inv (npow sG a n)) = npow sG a m := by
  rw [npow_add, sG.mul_assoc, sG.mul_inv_cancel, sG.mul_one]

private theorem npow_cancel_left {G : Type} (sG : SimpleGroup G) (a : G) (m n : Nat) :
    sG.mul (sG.inv (npow sG a m)) (npow sG a (m + n)) = npow sG a n := by
  rw [npow_add, ← sG.mul_assoc, sG.inv_mul_cancel, sG.one_mul]

private theorem zpow_add {G : Type} (sG : SimpleGroup G) (a : G) (x y : Int) :
    zpow sG a (x + y) = sG.mul (zpow sG a x) (zpow sG a y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      exact npow_add sG a m n
    | negSucc n =>
      have h : (Int.ofNat m) + (Int.negSucc n) = Int.subNatNat m (n + 1) := rfl
      rw [h]
      unfold Int.subNatNat
      by_cases hle : n + 1 ≤ m
      · have hsub : n + 1 - m = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub]
        dsimp only
        change npow sG a (m - (n + 1)) = sG.mul (npow sG a m) (sG.inv (npow sG a (n + 1)))
        have hcr := npow_cancel_right sG a (m - (n + 1)) (n + 1)
        rw [Nat.sub_add_cancel hle] at hcr
        exact hcr.symm
      · have hlt : m < n + 1 := Nat.lt_of_not_le hle
        have hpos : 0 < n + 1 - m := Nat.sub_pos_of_lt hlt
        cases hk : n + 1 - m with
        | zero => omega
        | succ d =>
          dsimp only
          change sG.inv (npow sG a (d + 1)) = sG.mul (npow sG a m) (sG.inv (npow sG a (n + 1)))
          have hn : n + 1 = (d + 1) + m := by omega
          have hcalc : sG.mul (npow sG a m) (sG.inv (npow sG a ((d + 1) + m))) =
              sG.inv (npow sG a (d + 1)) := by
            rw [npow_add, inv_mul, ← sG.mul_assoc, sG.mul_inv_cancel, sG.one_mul]
          rw [hn, hcalc]
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h : (Int.negSucc m) + (Int.ofNat n) = Int.subNatNat n (m + 1) := rfl
      rw [h]
      unfold Int.subNatNat
      by_cases hle : m + 1 ≤ n
      · have hsub : m + 1 - n = 0 := Nat.sub_eq_zero_of_le hle
        rw [hsub]
        dsimp only
        change npow sG a (n - (m + 1)) = sG.mul (sG.inv (npow sG a (m + 1))) (npow sG a n)
        have hcl := npow_cancel_left sG a (m + 1) (n - (m + 1))
        rw [Nat.add_sub_of_le hle] at hcl
        exact hcl.symm
      · have hlt : n < m + 1 := Nat.lt_of_not_le hle
        have hpos : 0 < m + 1 - n := Nat.sub_pos_of_lt hlt
        cases hk : m + 1 - n with
        | zero => omega
        | succ d =>
          dsimp only
          change sG.inv (npow sG a (d + 1)) = sG.mul (sG.inv (npow sG a (m + 1))) (npow sG a n)
          have hm : m + 1 = n + (d + 1) := by omega
          have hcalc : sG.mul (sG.inv (npow sG a (n + (d + 1)))) (npow sG a n) =
              sG.inv (npow sG a (d + 1)) := by
            rw [npow_add, inv_mul, sG.mul_assoc, sG.inv_mul_cancel, sG.mul_one]
          rw [hm, hcalc]
    | negSucc n =>
      change sG.inv (npow sG a (m + n + 2)) =
        sG.mul (sG.inv (npow sG a (m + 1))) (sG.inv (npow sG a (n + 1)))
      have hsum : m + n + 2 = (n + 1) + (m + 1) := by omega
      rw [hsum, npow_add, inv_mul]

private theorem hom_map_zpow {G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (φ : GroupHom sG sH) (a : G) (z : Int) :
    φ.toFun (zpow sG a z) = zpow sH (φ.toFun a) z := by
  cases z with
  | ofNat k => exact hom_map_npow φ a k
  | negSucc k =>
    change φ.toFun (sG.inv (npow sG a (k + 1))) = sH.inv (npow sH (φ.toFun a) (k + 1))
    rw [hom_map_inv, hom_map_npow]

private def evalWord {α G : Type} (sG : SimpleGroup G) (f : α → G) : List (Signed α) → G
  | [] => sG.one
  | (true, x) :: rest => sG.mul (f x) (evalWord sG f rest)
  | (false, x) :: rest => sG.mul (sG.inv (f x)) (evalWord sG f rest)

private theorem evalWord_append {α G : Type} (sG : SimpleGroup G) (f : α → G)
    (u v : List (Signed α)) :
    evalWord sG f (u ++ v) = sG.mul (evalWord sG f u) (evalWord sG f v) := by
  induction u with
  | nil => exact (sG.one_mul _).symm
  | cons l rest ih =>
    rcases l with ⟨b, x⟩
    cases b <;> simp only [List.cons_append, evalWord, ih, sG.mul_assoc]

private theorem evalWord_pos {α G : Type} (sG : SimpleGroup G) (f : α → G) (x : α) :
    evalWord sG f (pos x) = f x :=
  sG.mul_one (f x)

private theorem evalWord_neg {α G : Type} (sG : SimpleGroup G) (f : α → G) (x : α) :
    evalWord sG f (neg x) = sG.inv (f x) :=
  sG.mul_one (sG.inv (f x))

private theorem evalWord_hom {α G H : Type} {sG : SimpleGroup G} {sH : SimpleGroup H}
    (φ : GroupHom sG sH) (f : α → G) (w : List (Signed α)) :
    φ.toFun (evalWord sG f w) = evalWord sH (fun x => φ.toFun (f x)) w := by
  induction w with
  | nil => exact hom_map_one φ
  | cons l rest ih =>
    rcases l with ⟨b, x⟩
    cases b
    · simp only [evalWord, φ.map_mul, hom_map_inv, ih]
    · simp only [evalWord, φ.map_mul, ih]

/-! ### Section 2: Group Structures on `BellQuot` and `DiagQuot` -/

private theorem bellRel_inv_right {g n : Nat} {closed : Bool} (w : List (Signed (BellGen g n))) :
    BellRel g n closed (w ++ invWord w) [] := by
  induction w with
  | nil => exact BellRel.refl []
  | cons l rest ih =>
    rw [show l :: rest = [l] ++ rest from rfl, invWord_append, List.append_assoc]
    have h1 : BellRel g n closed ([l] ++ ((rest ++ invWord rest) ++ invWord [l]))
        ([l] ++ ([] ++ invWord [l])) :=
      BellRel.mul_left [l] (BellRel.mul_right (invWord [l]) ih)
    rw [List.append_assoc rest] at h1
    apply BellRel.trans h1
    rw [List.nil_append]
    rcases l with ⟨b, x⟩
    cases b
    · exact BellRel.inv_left x
    · exact BellRel.inv_right x

private theorem bellRel_inv_left {g n : Nat} {closed : Bool} (w : List (Signed (BellGen g n))) :
    BellRel g n closed (invWord w ++ w) [] := by
  induction w with
  | nil => exact BellRel.refl []
  | cons l rest ih =>
    rw [show l :: rest = [l] ++ rest from rfl, invWord_append, List.append_assoc]
    have h1 : BellRel g n closed (invWord rest ++ (invWord [l] ++ ([l] ++ rest)))
        (invWord rest ++ ([] ++ rest)) := by
      apply BellRel.mul_left (invWord rest)
      rw [← List.append_assoc]
      apply BellRel.mul_right rest
      rcases l with ⟨b, x⟩
      cases b
      · exact BellRel.inv_right x
      · exact BellRel.inv_left x
    apply BellRel.trans h1
    rw [List.nil_append]
    exact ih

private theorem bellRel_inv_congr {g n : Nat} {closed : Bool} {u v : List (Signed (BellGen g n))}
    (h : BellRel g n closed u v) : BellRel g n closed (invWord u) (invWord v) := by
  have h1 : BellRel g n closed (invWord u) (invWord u ++ (v ++ invWord v)) := by
    have hr := BellRel.mul_left (invWord u) (BellRel.symm (bellRel_inv_right (closed := closed) v))
    simpa using hr
  have h2 : BellRel g n closed (invWord u ++ (v ++ invWord v))
      ((invWord u ++ u) ++ invWord v) := by
    rw [← List.append_assoc]
    exact BellRel.mul_right (invWord v) (BellRel.mul_left (invWord u) (BellRel.symm h))
  have h3 : BellRel g n closed ((invWord u ++ u) ++ invWord v) (invWord v) := by
    have hl := BellRel.mul_right (invWord v) (bellRel_inv_left (closed := closed) u)
    simpa using hl
  exact BellRel.trans h1 (BellRel.trans h2 h3)

private def bellMul {g n : Nat} {closed : Bool} (a b : BellQuot g n closed) : BellQuot g n closed :=
  Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk (BellRel g n closed) (u ++ v))
      (fun _ _ h => Quot.sound (BellRel.mul_left u h)) b)
    (fun _ _ h => by
      induction b using Quot.ind with
      | _ v => exact Quot.sound (BellRel.mul_right v h)) a

private def bellGroup (g n : Nat) (closed : Bool) : SimpleGroup (BellQuot g n closed) where
  mul := bellMul
  one := Quot.mk (BellRel g n closed) []
  inv := Quot.lift (fun w => Quot.mk (BellRel g n closed) (invWord w))
    (fun _ _ h => Quot.sound (bellRel_inv_congr h))
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    induction c using Quot.ind with | _ w =>
    exact congrArg (Quot.mk _) (List.append_assoc u v w)
  one_mul := fun a => by
    induction a using Quot.ind with | _ u =>
    exact congrArg (Quot.mk _) (List.nil_append u)
  mul_one := fun a => by
    induction a using Quot.ind with | _ u =>
    exact congrArg (Quot.mk _) (List.append_nil u)
  inv_mul_cancel := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (bellRel_inv_left u)
  mul_inv_cancel := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (bellRel_inv_right u)

private theorem isBellGroupStruct_bellGroup (g n : Nat) (closed : Bool) :
    IsBellGroupStruct g n closed (bellGroup g n closed) :=
  ⟨fun _ _ => rfl, rfl⟩

private theorem diagRel_inv_right {g n : Nat} {closed : Bool} (w : List (Signed (DiagGen g n))) :
    DiagRel g n closed (w ++ invWord w) [] := by
  induction w with
  | nil => exact DiagRel.refl []
  | cons l rest ih =>
    rw [show l :: rest = [l] ++ rest from rfl, invWord_append, List.append_assoc]
    have h1 : DiagRel g n closed ([l] ++ ((rest ++ invWord rest) ++ invWord [l]))
        ([l] ++ ([] ++ invWord [l])) :=
      DiagRel.mul_left [l] (DiagRel.mul_right (invWord [l]) ih)
    rw [List.append_assoc rest] at h1
    apply DiagRel.trans h1
    rw [List.nil_append]
    rcases l with ⟨b, x⟩
    cases b
    · exact DiagRel.r2_neg x
    · exact DiagRel.r2_pos x

private theorem diagRel_inv_left {g n : Nat} {closed : Bool} (w : List (Signed (DiagGen g n))) :
    DiagRel g n closed (invWord w ++ w) [] := by
  induction w with
  | nil => exact DiagRel.refl []
  | cons l rest ih =>
    rw [show l :: rest = [l] ++ rest from rfl, invWord_append, List.append_assoc]
    have h1 : DiagRel g n closed (invWord rest ++ (invWord [l] ++ ([l] ++ rest)))
        (invWord rest ++ ([] ++ rest)) := by
      apply DiagRel.mul_left (invWord rest)
      rw [← List.append_assoc]
      apply DiagRel.mul_right rest
      rcases l with ⟨b, x⟩
      cases b
      · exact DiagRel.r2_pos x
      · exact DiagRel.r2_neg x
    apply DiagRel.trans h1
    rw [List.nil_append]
    exact ih

private theorem diagRel_inv_congr {g n : Nat} {closed : Bool} {u v : List (Signed (DiagGen g n))}
    (h : DiagRel g n closed u v) : DiagRel g n closed (invWord u) (invWord v) := by
  have h1 : DiagRel g n closed (invWord u) (invWord u ++ (v ++ invWord v)) := by
    have hr := DiagRel.mul_left (invWord u) (DiagRel.symm (diagRel_inv_right (closed := closed) v))
    simpa using hr
  have h2 : DiagRel g n closed (invWord u ++ (v ++ invWord v))
      ((invWord u ++ u) ++ invWord v) := by
    rw [← List.append_assoc]
    exact DiagRel.mul_right (invWord v) (DiagRel.mul_left (invWord u) (DiagRel.symm h))
  have h3 : DiagRel g n closed ((invWord u ++ u) ++ invWord v) (invWord v) := by
    have hl := DiagRel.mul_right (invWord v) (diagRel_inv_left (closed := closed) u)
    simpa using hl
  exact DiagRel.trans h1 (DiagRel.trans h2 h3)

private def diagMul {g n : Nat} {closed : Bool} (a b : DiagQuot g n closed) : DiagQuot g n closed :=
  Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk (DiagRel g n closed) (u ++ v))
      (fun _ _ h => Quot.sound (DiagRel.mul_left u h)) b)
    (fun _ _ h => by
      induction b using Quot.ind with
      | _ v => exact Quot.sound (DiagRel.mul_right v h)) a

private def diagGroup (g n : Nat) (closed : Bool) : SimpleGroup (DiagQuot g n closed) where
  mul := diagMul
  one := Quot.mk (DiagRel g n closed) []
  inv := Quot.lift (fun w => Quot.mk (DiagRel g n closed) (invWord w))
    (fun _ _ h => Quot.sound (diagRel_inv_congr h))
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    induction c using Quot.ind with | _ w =>
    exact congrArg (Quot.mk _) (List.append_assoc u v w)
  one_mul := fun a => by
    induction a using Quot.ind with | _ u =>
    exact congrArg (Quot.mk _) (List.nil_append u)
  mul_one := fun a => by
    induction a using Quot.ind with | _ u =>
    exact congrArg (Quot.mk _) (List.append_nil u)
  inv_mul_cancel := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (diagRel_inv_left u)
  mul_inv_cancel := fun a => by
    induction a using Quot.ind with | _ u =>
    exact Quot.sound (diagRel_inv_right u)

private theorem isDiagGroupStruct_diagGroup (g n : Nat) (closed : Bool) :
    IsDiagGroupStruct g n closed (diagGroup g n closed) :=
  ⟨fun _ _ => rfl, rfl⟩

private def diagLiftHom {g n : Nat} {closed : Bool} {H : Type} (sH : SimpleGroup H)
    (f : DiagGen g n → H)
    (hr3 : ∀ (i : Nat) (h : i + 1 < n - 1),
      let si := f (DiagGen.cross ⟨i, Nat.lt_of_succ_lt h⟩)
      let sj := f (DiagGen.cross ⟨i + 1, h⟩)
      sH.mul (sH.mul si sj) si = sH.mul (sH.mul sj si) sj)
    (hfarC : ∀ (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      sH.mul (f (DiagGen.cross i)) (f (DiagGen.cross j)) =
      sH.mul (f (DiagGen.cross j)) (f (DiagGen.cross i)))
    (hfarA : ∀ (i : Fin (n - 1)) (k : Fin n) (r : Fin g), k.val ≠ i.val → k.val ≠ i.val + 1 →
      sH.mul (f (DiagGen.cross i)) (f (DiagGen.handleA k r)) =
      sH.mul (f (DiagGen.handleA k r)) (f (DiagGen.cross i)))
    (hfarB : ∀ (i : Fin (n - 1)) (k : Fin n) (r : Fin g), k.val ≠ i.val → k.val ≠ i.val + 1 →
      sH.mul (f (DiagGen.cross i)) (f (DiagGen.handleB k r)) =
      sH.mul (f (DiagGen.handleB k r)) (f (DiagGen.cross i)))
    (hslideA : ∀ (i : Fin (n - 1)) (r : Fin g),
      f (DiagGen.handleA ⟨i.val + 1, by omega⟩ r) =
      sH.mul (sH.mul (sH.inv (f (DiagGen.cross i))) (f (DiagGen.handleA ⟨i.val, by omega⟩ r)))
        (f (DiagGen.cross i)))
    (hslideB : ∀ (i : Fin (n - 1)) (r : Fin g),
      f (DiagGen.handleB ⟨i.val + 1, by omega⟩ r) =
      sH.mul (sH.mul (sH.inv (f (DiagGen.cross i))) (f (DiagGen.handleB ⟨i.val, by omega⟩ r)))
        (f (DiagGen.cross i)))
    (hsameA : ∀ (h0 : 0 < n - 1) (r : Fin g),
      let s0 := sH.inv (f (DiagGen.cross ⟨0, h0⟩))
      let a0 := f (DiagGen.handleA ⟨0, by omega⟩ r)
      sH.mul (sH.mul (sH.mul s0 a0) s0) a0 = sH.mul (sH.mul (sH.mul a0 s0) a0) s0)
    (hsameB : ∀ (h0 : 0 < n - 1) (r : Fin g),
      let s0 := sH.inv (f (DiagGen.cross ⟨0, h0⟩))
      let b0 := f (DiagGen.handleB ⟨0, by omega⟩ r)
      sH.mul (sH.mul (sH.mul s0 b0) s0) b0 = sH.mul (sH.mul (sH.mul b0 s0) b0) s0)
    (hdiff : ∀ (h0 : 0 < n - 1) (r s : Fin g), r.val < s.val →
      ∀ (x y : DiagGen g n), isDiagHandle0At (by omega) r x → isDiagHandle0At (by omega) s y →
      let s0 := f (DiagGen.cross ⟨0, h0⟩)
      sH.mul (sH.mul (sH.mul (sH.inv s0) (f x)) s0) (f y) =
      sH.mul (sH.mul (sH.mul (f y) (sH.inv s0)) (f x)) s0)
    (hab : ∀ (h0 : 0 < n - 1) (r : Fin g),
      let s0 := f (DiagGen.cross ⟨0, h0⟩)
      let a0 := f (DiagGen.handleA ⟨0, by omega⟩ r)
      let b0 := f (DiagGen.handleB ⟨0, by omega⟩ r)
      sH.mul (sH.mul (sH.mul (sH.inv s0) a0) (sH.inv s0)) b0 =
      sH.mul (sH.mul (sH.mul b0 (sH.inv s0)) a0) s0)
    (hbdy : closed = true → ∀ (hn : 0 < n),
      evalWord sH f (diagCommProd g n hn) = evalWord sH f (diagFullTwist g n)) :
    GroupHom (diagGroup g n closed) sH where
  toFun := Quot.lift (evalWord sH f) (by
    intro u v h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_left w _ ih => rw [evalWord_append, evalWord_append, ih]
    | mul_right w _ ih => rw [evalWord_append, evalWord_append, ih]
    | r2_pos x =>
      rw [evalWord_append, evalWord_pos, evalWord_neg, sH.mul_inv_cancel]; rfl
    | r2_neg x =>
      rw [evalWord_append, evalWord_neg, evalWord_pos, sH.inv_mul_cancel]; rfl
    | r3 i h =>
      simp only [evalWord_append, evalWord_pos]
      exact hr3 i h
    | far_cross i j h =>
      simp only [evalWord_append, evalWord_pos]
      exact hfarC i j h
    | far_handleA i k r h1 h2 =>
      simp only [evalWord_append, evalWord_pos]
      exact hfarA i k r h1 h2
    | far_handleB i k r h1 h2 =>
      simp only [evalWord_append, evalWord_pos]
      exact hfarB i k r h1 h2
    | slideA i r =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hslideA i r
    | slideB i r =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hslideB i r
    | inter_sameA h0 r =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hsameA h0 r
    | inter_sameB h0 r =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hsameB h0 r
    | inter_diff h0 r s hrs x y hx hy =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hdiff h0 r s hrs x y hx hy
    | inter_ab h0 r =>
      simp only [evalWord_append, evalWord_pos, evalWord_neg]
      exact hab h0 r
    | boundary_slide hc hn => exact hbdy hc hn)
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact evalWord_append sH f u v

private theorem diag_evalWord_mk {g n : Nat} {closed : Bool} (w : List (Signed (DiagGen g n))) :
    evalWord (diagGroup g n closed) (fun x => Quot.mk (DiagRel g n closed) (pos x)) w =
      Quot.mk (DiagRel g n closed) w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨b, x⟩
    cases b <;> simp only [evalWord, ih] <;> rfl

/-! ### Section 3: Part 1 — Reidemeister-Bellingeri Group Isomorphism -/

private theorem bellToDiagWord_append {g n : Nat} (hn : 0 < n)
    (u v : List (Signed (BellGen g n))) :
    bellToDiagWord hn (u ++ v) = bellToDiagWord hn u ++ bellToDiagWord hn v :=
  List.map_append

private theorem bellToDiagWord_commProd {g n : Nat} (hn : 0 < n) :
    bellToDiagWord hn (bellCommProd g n) = diagCommProd g n hn := by
  simp only [bellToDiagWord, bellCommProd, diagCommProd, List.map_flatMap]
  congr 1

private theorem bellToDiagWord_fullTwist {g n : Nat} (hn : 0 < n) :
    bellToDiagWord hn (bellFullTwist g n) = diagFullTwist g n := by
  simp only [bellToDiagWord, bellFullTwist, diagFullTwist, List.map_append,
    List.map_reverse, List.map_map]
  rfl

private theorem bellToDiag_respects {g n : Nat} (hn : 0 < n) (closed : Bool)
    {u v : List (Signed (BellGen g n))} (h : BellRel g n closed u v) :
    DiagRel g n closed (bellToDiagWord hn u) (bellToDiagWord hn v) := by
  induction h with
  | refl w => exact DiagRel.refl _
  | symm _ ih => exact DiagRel.symm ih
  | trans _ _ ih1 ih2 => exact DiagRel.trans ih1 ih2
  | mul_left w _ ih =>
    rw [bellToDiagWord_append, bellToDiagWord_append]
    exact DiagRel.mul_left _ ih
  | mul_right w _ ih =>
    rw [bellToDiagWord_append, bellToDiagWord_append]
    exact DiagRel.mul_right _ ih
  | inv_right x => exact DiagRel.r2_pos (bellToDiagGen hn x)
  | inv_left x => exact DiagRel.r2_neg (bellToDiagGen hn x)
  | br_far i j hij => exact DiagRel.far_cross i j hij
  | br_r3 i hi => exact DiagRel.r3 i hi
  | mr_farA i hi r =>
    exact DiagRel.far_handleA i ⟨0, hn⟩ r (by dsimp; omega) (by dsimp; omega)
  | mr_farB i hi r =>
    exact DiagRel.far_handleB i ⟨0, hn⟩ r (by dsimp; omega) (by dsimp; omega)
  | mr_sameA h0 r => exact DiagRel.inter_sameA h0 r
  | mr_sameB h0 r => exact DiagRel.inter_sameB h0 r
  | mr_diff h0 r s hrs x y hx hy =>
    have hx' : isDiagHandle0At (by omega) r (bellToDiagGen hn x) := by
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hy' : isDiagHandle0At (by omega) s (bellToDiagGen hn y) := by
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact DiagRel.inter_diff h0 r s hrs (bellToDiagGen hn x) (bellToDiagGen hn y) hx' hy'
  | mr_ab h0 r => exact DiagRel.inter_ab h0 r
  | surface_rel hc =>
    rw [bellToDiagWord_commProd, bellToDiagWord_fullTwist]
    exact DiagRel.boundary_slide hc hn

private def bellToDiagHom {g n : Nat} (hn : 0 < n) (closed : Bool) :
    GroupHom (bellGroup g n closed) (diagGroup g n closed) where
  toFun := Quot.lift (fun w => Quot.mk (DiagRel g n closed) (bellToDiagWord hn w))
    (fun _ _ h => Quot.sound (bellToDiag_respects hn closed h))
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact congrArg (Quot.mk _) (bellToDiagWord_append hn u v)

/-- Conjugation chain `σ_{k-1}⁻¹ ⋯ σ_0⁻¹ x σ_0 ⋯ σ_{k-1}` in `bellGroup g n closed`. -/
private def bellConj {g n : Nat} {closed : Bool} (x : BellQuot g n closed) :
    (k : Nat) → k < n → BellQuot g n closed
  | 0, _ => x
  | k + 1, hk =>
    let G := bellGroup g n closed
    let sk : BellQuot g n closed := Quot.mk (BellRel g n closed) (pos (BellGen.sigma ⟨k, by omega⟩))
    G.mul (G.mul (G.inv sk) (bellConj x k (by omega))) sk

private theorem bell_r3_eq {g n : Nat} {closed : Bool} (i : Nat) (h : i + 1 < n - 1) :
    let G := bellGroup g n closed
    let si : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨i, Nat.lt_of_succ_lt h⟩))
    let sj : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨i + 1, h⟩))
    G.mul (G.mul si sj) si = G.mul (G.mul sj si) sj :=
  Quot.sound (BellRel.br_r3 i h)

private theorem bell_r3_inv_push {g n : Nat} {closed : Bool} (i : Nat) (h : i + 1 < n - 1) :
    let G := bellGroup g n closed
    let si : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨i, Nat.lt_of_succ_lt h⟩))
    let sj : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨i + 1, h⟩))
    G.mul (G.mul si (G.inv sj)) (G.inv si) = G.mul (G.mul (G.inv sj) (G.inv si)) sj := by
  intro G si sj
  have hr3 : G.mul (G.mul si sj) si = G.mul (G.mul sj si) sj := bell_r3_eq i h
  apply mul_right_cancel G (c := si)
  apply mul_right_cancel G (c := sj)
  rw [G.mul_assoc (G.mul si (G.inv sj)) (G.inv si) si, G.inv_mul_cancel, G.mul_one]
  rw [G.mul_assoc si (G.inv sj) sj, G.inv_mul_cancel, G.mul_one]
  rw [G.mul_assoc (G.mul (G.inv sj) (G.inv si)) sj si,
      G.mul_assoc (G.mul (G.inv sj) (G.inv si)) (G.mul sj si) sj, ← hr3]
  rw [← G.mul_assoc (G.mul (G.inv sj) (G.inv si)) (G.mul si sj) si]
  rw [G.mul_assoc (G.inv sj) (G.inv si) (G.mul si sj),
      ← G.mul_assoc (G.inv si) si sj, G.inv_mul_cancel, G.one_mul,
      G.inv_mul_cancel, G.one_mul]

private theorem bell_comm_inv {G : Type} (sG : SimpleGroup G) {a b : G}
    (h : sG.mul a b = sG.mul b a) : sG.mul a (sG.inv b) = sG.mul (sG.inv b) a := by
  apply mul_left_cancel sG (a := b)
  apply mul_right_cancel sG (c := b)
  rw [← sG.mul_assoc b a (sG.inv b), ← h, sG.mul_assoc a b (sG.inv b), sG.mul_inv_cancel, sG.mul_one]
  rw [← sG.mul_assoc b (sG.inv b) a, sG.mul_inv_cancel, sG.one_mul]

private theorem bell_far_comm {g n : Nat} {closed : Bool} (i j : Fin (n - 1))
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    let G := bellGroup g n closed
    let si : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma i))
    let sj : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma j))
    G.mul si sj = G.mul sj si := by
  rcases h with h1 | h2
  · exact Quot.sound (BellRel.br_far i j h1)
  · exact (Quot.sound (BellRel.br_far j i h2)).symm

private theorem bell_comm_conj_lt {g n : Nat} {closed : Bool}
    (x : BellQuot g n closed)
    (hx : ∀ (j : Fin (n - 1)), 1 ≤ j.val →
      (bellGroup g n closed).mul (Quot.mk _ (pos (BellGen.sigma j))) x =
      (bellGroup g n closed).mul x (Quot.mk _ (pos (BellGen.sigma j))))
    (i : Fin (n - 1)) :
    ∀ (k : Nat) (hk : k < n), k < i.val →
      (bellGroup g n closed).mul (Quot.mk _ (pos (BellGen.sigma i))) (bellConj x k hk) =
      (bellGroup g n closed).mul (bellConj x k hk) (Quot.mk _ (pos (BellGen.sigma i))) := by
  intro k
  induction k with
  | zero =>
    intro _ hlt
    exact hx i (by omega)
  | succ m ih =>
    intro hk hlt
    let G := bellGroup g n closed
    let si : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma i))
    let sm : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩))
    have hsm : G.mul si sm = G.mul sm si := bell_far_comm i ⟨m, by omega⟩ (Or.inr (by dsimp; omega))
    have hsm_inv : G.mul si (G.inv sm) = G.mul (G.inv sm) si := bell_comm_inv G hsm
    have hih : G.mul si (bellConj x m (by omega)) = G.mul (bellConj x m (by omega)) si :=
      ih (by omega) (by omega)
    change G.mul si (G.mul (G.mul (G.inv sm) (bellConj x m (by omega))) sm) =
      G.mul (G.mul (G.mul (G.inv sm) (bellConj x m (by omega))) sm) si
    rw [← G.mul_assoc, ← G.mul_assoc, hsm_inv, G.mul_assoc (G.inv sm) si, hih,
        ← G.mul_assoc (G.inv sm), G.mul_assoc (G.mul (G.inv sm) _), hsm, ← G.mul_assoc]

private theorem bell_comm_conj_gt {g n : Nat} {closed : Bool}
    (x : BellQuot g n closed)
    (hx : ∀ (j : Fin (n - 1)), 1 ≤ j.val →
      (bellGroup g n closed).mul (Quot.mk _ (pos (BellGen.sigma j))) x =
      (bellGroup g n closed).mul x (Quot.mk _ (pos (BellGen.sigma j))))
    (i : Fin (n - 1)) :
    ∀ (k : Nat) (hk : k < n), i.val + 2 ≤ k →
      (bellGroup g n closed).mul (Quot.mk _ (pos (BellGen.sigma i))) (bellConj x k hk) =
      (bellGroup g n closed).mul (bellConj x k hk) (Quot.mk _ (pos (BellGen.sigma i))) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ m ih =>
    intro hk hge
    let G := bellGroup g n closed
    let si : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma i))
    by_cases heq : m = i.val + 1
    · subst heq
      have hi1 : i.val + 1 < n - 1 := by omega
      let sj : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨i.val + 1, hi1⟩))
      let c := bellConj x i.val (by omega)
      have hcj : G.mul sj c = G.mul c sj :=
        bell_comm_conj_lt x hx ⟨i.val + 1, hi1⟩ i.val (by omega) (by dsimp; omega)
      have hpush : G.mul (G.mul si (G.inv sj)) (G.inv si) =
          G.mul (G.mul (G.inv sj) (G.inv si)) sj := bell_r3_inv_push i.val hi1
      have hr3 : G.mul (G.mul sj si) sj = G.mul (G.mul si sj) si := (bell_r3_eq i.val hi1).symm
      change G.mul si (G.mul (G.mul (G.inv sj) (G.mul (G.mul (G.inv si) c) si)) sj) =
        G.mul (G.mul (G.mul (G.inv sj) (G.mul (G.mul (G.inv si) c) si)) sj) si
      calc
        G.mul si (G.mul (G.mul (G.inv sj) (G.mul (G.mul (G.inv si) c) si)) sj)
            = G.mul (G.mul (G.mul (G.mul si (G.inv sj)) (G.inv si)) c) (G.mul si sj) := by
                simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.mul (G.mul (G.inv sj) (G.inv si)) sj) c) (G.mul si sj) := by
              rw [hpush]
        _ = G.mul (G.mul (G.inv sj) (G.inv si)) (G.mul (G.mul sj c) (G.mul si sj)) := by
              simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.inv sj) (G.inv si)) (G.mul (G.mul c sj) (G.mul si sj)) := by
              rw [hcj]
        _ = G.mul (G.mul (G.mul (G.inv sj) (G.inv si)) c) (G.mul (G.mul sj si) sj) := by
              simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.mul (G.inv sj) (G.inv si)) c) (G.mul (G.mul si sj) si) := by
              rw [hr3]
        _ = G.mul (G.mul (G.mul (G.inv sj) (G.mul (G.mul (G.inv si) c) si)) sj) si := by
              simp only [G.mul_assoc]
    · have hge' : i.val + 2 ≤ m := by omega
      let sm : BellQuot g n closed := Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩))
      have hsm : G.mul si sm = G.mul sm si := bell_far_comm i ⟨m, by omega⟩ (Or.inl (by dsimp; omega))
      have hsm_inv : G.mul si (G.inv sm) = G.mul (G.inv sm) si := bell_comm_inv G hsm
      have hih : G.mul si (bellConj x m (by omega)) = G.mul (bellConj x m (by omega)) si :=
        ih (by omega) hge'
      change G.mul si (G.mul (G.mul (G.inv sm) (bellConj x m (by omega))) sm) =
        G.mul (G.mul (G.mul (G.inv sm) (bellConj x m (by omega))) sm) si
      rw [← G.mul_assoc, ← G.mul_assoc, hsm_inv, G.mul_assoc (G.inv sm) si, hih,
          ← G.mul_assoc (G.inv sm), G.mul_assoc (G.mul (G.inv sm) _), hsm, ← G.mul_assoc]

private def diagToBellGen {g n : Nat} (closed : Bool) : DiagGen g n → BellQuot g n closed
  | DiagGen.cross i => Quot.mk (BellRel g n closed) (pos (BellGen.sigma i))
  | DiagGen.handleA k r =>
      bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genA r))) k.val k.isLt
  | DiagGen.handleB k r =>
      bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genB r))) k.val k.isLt

private theorem evalWord_diagToBell_commProd {g n : Nat} (closed : Bool) (hn : 0 < n) :
    evalWord (bellGroup g n closed) (diagToBellGen closed) (diagCommProd g n hn) =
      Quot.mk (BellRel g n closed) (bellCommProd g n) := by
  simp only [diagCommProd, bellCommProd]
  induction (List.finRange g) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, evalWord_append, ih]
    rfl

private theorem evalWord_diagToBell_fullTwist {g n : Nat} (closed : Bool) :
    evalWord (bellGroup g n closed) (diagToBellGen closed) (diagFullTwist g n) =
      Quot.mk (BellRel g n closed) (bellFullTwist g n) := by
  simp only [diagFullTwist, bellFullTwist, evalWord_append]
  have hmap : ∀ l : List (Fin (n - 1)),
      evalWord (bellGroup g n closed) (diagToBellGen closed)
        (l.map (fun i => (true, DiagGen.cross i))) =
      Quot.mk (BellRel g n closed) (l.map (fun i => (true, BellGen.sigma i))) := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, evalWord, diagToBellGen, ih]
      rfl
  rw [hmap, ← List.map_reverse, hmap, ← List.map_reverse]
  rfl

private def diagToBellHom (g n : Nat) (closed : Bool) :
    GroupHom (diagGroup g n closed) (bellGroup g n closed) :=
  diagLiftHom (bellGroup g n closed) (diagToBellGen closed)
    (fun i h => Quot.sound (BellRel.br_r3 i h))
    (fun i j hij => Quot.sound (BellRel.br_far i j hij))
    (fun i k r h1 h2 => by
      by_cases hlt : k.val < i.val
      · exact bell_comm_conj_lt (g := g) (n := n) (closed := closed)
          (Quot.mk (BellRel g n closed) (pos (BellGen.genA r)))
          (fun j hj => Quot.sound (BellRel.mr_farA j hj r)) i k.val k.isLt hlt
      · exact bell_comm_conj_gt (g := g) (n := n) (closed := closed)
          (Quot.mk (BellRel g n closed) (pos (BellGen.genA r)))
          (fun j hj => Quot.sound (BellRel.mr_farA j hj r)) i k.val k.isLt (by omega))
    (fun i k r h1 h2 => by
      by_cases hlt : k.val < i.val
      · exact bell_comm_conj_lt (g := g) (n := n) (closed := closed)
          (Quot.mk (BellRel g n closed) (pos (BellGen.genB r)))
          (fun j hj => Quot.sound (BellRel.mr_farB j hj r)) i k.val k.isLt hlt
      · exact bell_comm_conj_gt (g := g) (n := n) (closed := closed)
          (Quot.mk (BellRel g n closed) (pos (BellGen.genB r)))
          (fun j hj => Quot.sound (BellRel.mr_farB j hj r)) i k.val k.isLt (by omega))
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun h0 r => Quot.sound (BellRel.mr_sameA h0 r))
    (fun h0 r => Quot.sound (BellRel.mr_sameB h0 r))
    (fun h0 r s hrs x y hx hy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Quot.sound (BellRel.mr_diff h0 r s hrs _ _ (Or.inl rfl) (Or.inl rfl))
      · exact Quot.sound (BellRel.mr_diff h0 r s hrs _ _ (Or.inl rfl) (Or.inr rfl))
      · exact Quot.sound (BellRel.mr_diff h0 r s hrs _ _ (Or.inr rfl) (Or.inl rfl))
      · exact Quot.sound (BellRel.mr_diff h0 r s hrs _ _ (Or.inr rfl) (Or.inr rfl)))
    (fun h0 r => Quot.sound (BellRel.mr_ab h0 r))
    (fun hc hn => by
      rw [evalWord_diagToBell_commProd, evalWord_diagToBell_fullTwist]
      exact Quot.sound (BellRel.surface_rel hc))

private theorem bellToDiag_bellConj {g n : Nat} (hn : 0 < n) (closed : Bool)
    (r : Fin g) :
    (∀ (k : Nat) (hk : k < n),
      (bellToDiagHom (g := g) hn closed).toFun
        (bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genA r))) k hk) =
      Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨k, hk⟩ r))) ∧
    (∀ (k : Nat) (hk : k < n),
      (bellToDiagHom (g := g) hn closed).toFun
        (bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genB r))) k hk) =
      Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨k, hk⟩ r))) := by
  constructor
  · intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hk
      let f := bellToDiagHom (g := g) hn closed
      change f.toFun ((bellGroup g n closed).mul
        ((bellGroup g n closed).mul
          ((bellGroup g n closed).inv (Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩))))
          (bellConj _ m (by omega)))
        (Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩)))) = _
      rw [f.map_mul, f.map_mul, hom_map_inv f, ih (by omega)]
      exact (Quot.sound (DiagRel.slideA (n := n) ⟨m, by omega⟩ r)).symm
  · intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hk
      let f := bellToDiagHom (g := g) hn closed
      change f.toFun ((bellGroup g n closed).mul
        ((bellGroup g n closed).mul
          ((bellGroup g n closed).inv (Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩))))
          (bellConj _ m (by omega)))
        (Quot.mk _ (pos (BellGen.sigma ⟨m, by omega⟩)))) = _
      rw [f.map_mul, f.map_mul, hom_map_inv f, ih (by omega)]
      exact (Quot.sound (DiagRel.slideB (n := n) ⟨m, by omega⟩ r)).symm

private def bellToDiagIso {g n : Nat} (hn : 0 < n) (closed : Bool) :
    GroupIso (bellGroup g n closed) (diagGroup g n closed) where
  toHom := bellToDiagHom hn closed
  invHom := diagToBellHom g n closed
  left_inv := fun a => by
    induction a using Quot.ind with | _ w =>
    induction w with
    | nil => rfl
    | cons l rest ih =>
      have h1 : Quot.mk (BellRel g n closed) (l :: rest) =
          (bellGroup g n closed).mul (Quot.mk _ [l]) (Quot.mk _ rest) := rfl
      rw [h1, (bellToDiagHom hn closed).map_mul, (diagToBellHom g n closed).map_mul, ih]
      congr 1
      rcases l with ⟨b, x⟩
      cases b <;> cases x <;> rfl
  right_inv := fun b => by
    induction b using Quot.ind with | _ w =>
    induction w with
    | nil => rfl
    | cons l rest ih =>
      have h1 : Quot.mk (DiagRel g n closed) (l :: rest) =
          (diagGroup g n closed).mul (Quot.mk _ [l]) (Quot.mk _ rest) := rfl
      rw [h1, (diagToBellHom g n closed).map_mul, (bellToDiagHom hn closed).map_mul, ih]
      congr 1
      rcases l with ⟨sgn, x⟩
      have hpos : (bellToDiagHom hn closed).toFun
          ((diagToBellHom g n closed).toFun (Quot.mk (DiagRel g n closed) (pos x))) =
          Quot.mk (DiagRel g n closed) (pos x) := by
        cases x with
        | cross i => rfl
        | handleA k r =>
          have hval : (diagToBellHom g n closed).toFun
              (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA k r))) =
              bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genA r))) k.val k.isLt :=
            (bellGroup g n closed).mul_one _
          rw [hval]
          exact (bellToDiag_bellConj hn closed r).1 k.val k.isLt
        | handleB k r =>
          have hval : (diagToBellHom g n closed).toFun
              (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB k r))) =
              bellConj (Quot.mk (BellRel g n closed) (pos (BellGen.genB r))) k.val k.isLt :=
            (bellGroup g n closed).mul_one _
          rw [hval]
          exact (bellToDiag_bellConj hn closed r).2 k.val k.isLt
      cases sgn
      · have hneg : Quot.mk (DiagRel g n closed) (neg x) =
            (diagGroup g n closed).inv (Quot.mk (DiagRel g n closed) (pos x)) := rfl
        change (bellToDiagHom hn closed).toFun
          ((diagToBellHom g n closed).toFun (Quot.mk (DiagRel g n closed) (neg x))) =
          Quot.mk (DiagRel g n closed) (neg x)
        rw [hneg, hom_map_inv (diagToBellHom g n closed), hom_map_inv (bellToDiagHom hn closed), hpos]
      · exact hpos

/-! ### Section 4: Part 2 — Surjective Homomorphism onto Wreath Product `(ℤ^{2g})^n ⋊ S_n` -/

private theorem finPerm_ext {n : Nat} {p q : FinPerm n} (h : ∀ x : Fin n, p.toFun x = q.toFun x) :
    p = q := by
  cases p with | mk pf pfi pli pri =>
  cases q with | mk qf qfi qli qri =>
  have hfun : pf = qf := funext h
  subst hfun
  have hinv : pfi = qfi := by
    funext y
    calc pfi y = pfi (pf (qfi y)) := by rw [qri]
      _ = qfi y := pli (qfi y)
  subst hinv
  rfl

private theorem wreathElem_ext {g n : Nat} {a b : WreathElem g n}
    (hw : ∀ k r, a.wind k r = b.wind k r) (hp : ∀ x, a.perm.toFun x = b.perm.toFun x) :
    a = b := by
  cases a; cases b
  congr 1
  · funext k r; exact hw k r
  · exact finPerm_ext hp

private def swapFn {n : Nat} (i : Fin (n - 1)) (x : Fin n) : Fin n :=
  if x.val = i.val then ⟨i.val + 1, by omega⟩
  else if x.val = i.val + 1 then ⟨i.val, by omega⟩
  else x

private theorem swapFn_eq_left {n : Nat} (i : Fin (n - 1)) (x : Fin n) (h : x.val = i.val) :
    swapFn i x = ⟨i.val + 1, by omega⟩ := by
  unfold swapFn; simp [h]

private theorem swapFn_eq_right {n : Nat} (i : Fin (n - 1)) (x : Fin n) (h : x.val = i.val + 1) :
    swapFn i x = ⟨i.val, by omega⟩ := by
  unfold swapFn
  have hne : ¬ (x.val = i.val) := by omega
  rw [if_neg hne, if_pos h]

private theorem swapFn_eq_other {n : Nat} (i : Fin (n - 1)) (x : Fin n)
    (h1 : x.val ≠ i.val) (h2 : x.val ≠ i.val + 1) :
    swapFn i x = x := by
  unfold swapFn; simp [h1, h2]

private theorem swapFn_invol {n : Nat} (i : Fin (n - 1)) (x : Fin n) :
    swapFn i (swapFn i x) = x := by
  by_cases h1 : x.val = i.val
  · rw [swapFn_eq_left i x h1, swapFn_eq_right i _ rfl]
    exact Fin.ext h1.symm
  · by_cases h2 : x.val = i.val + 1
    · rw [swapFn_eq_right i x h2, swapFn_eq_left i _ rfl]
      exact Fin.ext h2.symm
    · rw [swapFn_eq_other i x h1 h2, swapFn_eq_other i x h1 h2]

private def adjSwap {n : Nat} (i : Fin (n - 1)) : FinPerm n where
  toFun := swapFn i
  invFun := swapFn i
  left_inv := swapFn_invol i
  right_inv := swapFn_invol i

private def wreathCross (g n : Nat) (i : Fin (n - 1)) : WreathElem g n where
  wind := fun _ _ => (0, 0)
  perm := adjSwap i

private def wreathHandleA (g n : Nat) (k : Fin n) (r : Fin g) : WreathElem g n where
  wind := fun k' r' => if k' = k ∧ r' = r then (1, 0) else (0, 0)
  perm := FinPerm.idPerm n

private def wreathHandleB (g n : Nat) (k : Fin n) (r : Fin g) : WreathElem g n where
  wind := fun k' r' => if k' = k ∧ r' = r then (0, 1) else (0, 0)
  perm := FinPerm.idPerm n

private def diagToWreathGen (g n : Nat) : DiagGen g n → WreathElem g n
  | DiagGen.cross i => wreathCross g n i
  | DiagGen.handleA k r => wreathHandleA g n k r
  | DiagGen.handleB k r => wreathHandleB g n k r

private theorem swapFn_r3 {n : Nat} (i : Nat) (h : i + 1 < n - 1) (x : Fin n) :
    let si : Fin (n - 1) := ⟨i, Nat.lt_of_succ_lt h⟩
    let sj : Fin (n - 1) := ⟨i + 1, h⟩
    swapFn si (swapFn sj (swapFn si x)) = swapFn sj (swapFn si (swapFn sj x)) := by
  intro si sj
  have hsi : si.val = i := rfl
  have hsj : sj.val = i + 1 := rfl
  by_cases hx0 : x.val = i
  · have hl : swapFn si (swapFn sj (swapFn si x)) = ⟨i + 2, by omega⟩ := by
      rw [swapFn_eq_left si x (by omega), swapFn_eq_left sj _ rfl,
          swapFn_eq_other si _ (by dsimp [si, sj]; omega) (by dsimp [si, sj]; omega)]
    have hr : swapFn sj (swapFn si (swapFn sj x)) = ⟨i + 2, by omega⟩ := by
      rw [swapFn_eq_other sj x (by omega) (by omega), swapFn_eq_left si x (by omega),
          swapFn_eq_left sj _ rfl]
    rw [hl, hr]
  · by_cases hx1 : x.val = i + 1
    · have hl : swapFn si (swapFn sj (swapFn si x)) = ⟨i + 1, by omega⟩ := by
        rw [swapFn_eq_right si x (by omega),
            swapFn_eq_other sj _ (by dsimp [si, sj]; omega) (by dsimp [si, sj]; omega),
            swapFn_eq_left si _ rfl]
      have hr : swapFn sj (swapFn si (swapFn sj x)) = ⟨i + 1, by omega⟩ := by
        rw [swapFn_eq_left sj x (by omega),
            swapFn_eq_other si _ (by dsimp [si, sj]; omega) (by dsimp [si, sj]; omega),
            swapFn_eq_right sj _ rfl]
      rw [hl, hr]
    · by_cases hx2 : x.val = i + 2
      · have hl : swapFn si (swapFn sj (swapFn si x)) = ⟨i, by omega⟩ := by
          rw [swapFn_eq_other si x (by omega) (by omega),
              swapFn_eq_right sj x (by omega),
              swapFn_eq_right si _ rfl]
        have hr : swapFn sj (swapFn si (swapFn sj x)) = ⟨i, by omega⟩ := by
          rw [swapFn_eq_right sj x (by omega),
              swapFn_eq_right si _ rfl,
              swapFn_eq_other sj _ (by dsimp [si, sj]; omega) (by dsimp [si, sj]; omega)]
        rw [hl, hr]
      · have hl : swapFn si (swapFn sj (swapFn si x)) = x := by
          rw [swapFn_eq_other si x (by omega) (by omega),
              swapFn_eq_other sj x (by omega) (by omega),
              swapFn_eq_other si x (by omega) (by omega)]
        have hr : swapFn sj (swapFn si (swapFn sj x)) = x := by
          rw [swapFn_eq_other sj x (by omega) (by omega),
              swapFn_eq_other si x (by omega) (by omega),
              swapFn_eq_other sj x (by omega) (by omega)]
        rw [hl, hr]

private theorem swapFn_far {n : Nat} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) (x : Fin n) :
    swapFn i (swapFn j x) = swapFn j (swapFn i x) := by
  by_cases h1 : x.val = i.val
  · rw [swapFn_eq_other j x (by omega) (by omega), swapFn_eq_left i x h1,
        swapFn_eq_other j _ (by dsimp; omega) (by dsimp; omega)]
  · by_cases h2 : x.val = i.val + 1
    · rw [swapFn_eq_other j x (by omega) (by omega), swapFn_eq_right i x h2,
          swapFn_eq_other j _ (by dsimp; omega) (by dsimp; omega)]
    · by_cases h3 : x.val = j.val
      · rw [swapFn_eq_left j x h3, swapFn_eq_other i _ (by dsimp; omega) (by dsimp; omega),
            swapFn_eq_other i x h1 h2, swapFn_eq_left j x h3]
      · by_cases h4 : x.val = j.val + 1
        · rw [swapFn_eq_right j x h4, swapFn_eq_other i _ (by dsimp; omega) (by dsimp; omega),
              swapFn_eq_other i x h1 h2, swapFn_eq_right j x h4]
        · rw [swapFn_eq_other j x h3 h4, swapFn_eq_other i x h1 h2,
              swapFn_eq_other j x h3 h4]

private theorem evalWord_wreath_commProd (g n : Nat) (hn : 0 < n) :
    evalWord (wreathGroup g n) (diagToWreathGen g n) (diagCommProd g n hn) =
      WreathElem.one g n := by
  simp only [diagCommProd]
  induction (List.finRange g) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, evalWord_append, ih, evalWord_pos, evalWord_neg]
    rw [show WreathElem.one g n = (wreathGroup g n).one from rfl, (wreathGroup g n).mul_one]
    apply wreathElem_ext
    · intro k r'
      simp only [diagToWreathGen, wreathHandleA, wreathHandleB, wreathGroup,
        WreathElem.mul, WreathElem.inv, WreathElem.one, FinPerm.comp, FinPerm.inv, FinPerm.idPerm]
      by_cases hc : k = ⟨0, hn⟩ ∧ r' = r <;> simp [hc]
    · intro x; rfl

private theorem evalWord_wreath_fullTwist (g n : Nat) :
    evalWord (wreathGroup g n) (diagToWreathGen g n) (diagFullTwist g n) =
      WreathElem.one g n := by
  simp only [diagFullTwist]
  have hgen : ∀ l : List (Fin (n - 1)),
      evalWord (wreathGroup g n) (diagToWreathGen g n)
        (l.map (fun i => (true, DiagGen.cross i)) ++
          (l.map (fun i => (true, DiagGen.cross i))).reverse) =
      WreathElem.one g n := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.reverse_cons, List.cons_append]
      rw [evalWord, ← List.append_assoc, evalWord_append, ih,
          show WreathElem.one g n = (wreathGroup g n).one from rfl, (wreathGroup g n).one_mul]
      simp only [evalWord, diagToWreathGen, (wreathGroup g n).mul_one]
      apply wreathElem_ext
      · intro k r; rfl
      · intro x
        change swapFn i (swapFn i x) = x
        exact swapFn_invol i x
  exact hgen (List.finRange (n - 1))

private def diagToWreathHom (g n : Nat) (closed : Bool) :
    GroupHom (diagGroup g n closed) (wreathGroup g n) :=
  diagLiftHom (wreathGroup g n) (diagToWreathGen g n)
    (fun i h => by
      apply wreathElem_ext
      · intro k r; rfl
      · intro x; exact swapFn_r3 i h x)
    (fun i j hij => by
      apply wreathElem_ext
      · intro k r; rfl
      · intro x; exact swapFn_far i j hij x)
    (fun i k r h1 h2 => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleA, wreathGroup, WreathElem.mul,
          adjSwap, FinPerm.idPerm]
        have hswap : (swapFn i k' = k) ↔ (k' = k) := by
          constructor
          · intro heq
            have hinv := congrArg (swapFn i) heq
            rw [swapFn_invol] at hinv
            rw [hinv, swapFn_eq_other i k h1 h2]
          · intro heq; rw [heq]; exact swapFn_eq_other i k h1 h2
        by_cases hc : k' = k ∧ r' = r
        · have hsw : swapFn i k' = k ∧ r' = r := ⟨hswap.mpr hc.1, hc.2⟩
          rw [if_pos hsw, if_pos hc]; rfl
        · have hsw : ¬ (swapFn i k' = k ∧ r' = r) := fun ⟨a, b⟩ => hc ⟨hswap.mp a, b⟩
          rw [if_neg hsw, if_neg hc]
      · intro x; rfl)
    (fun i k r h1 h2 => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleB, wreathGroup, WreathElem.mul,
          adjSwap, FinPerm.idPerm]
        have hswap : (swapFn i k' = k) ↔ (k' = k) := by
          constructor
          · intro heq
            have hinv := congrArg (swapFn i) heq
            rw [swapFn_invol] at hinv
            rw [hinv, swapFn_eq_other i k h1 h2]
          · intro heq; rw [heq]; exact swapFn_eq_other i k h1 h2
        by_cases hc : k' = k ∧ r' = r
        · have hsw : swapFn i k' = k ∧ r' = r := ⟨hswap.mpr hc.1, hc.2⟩
          rw [if_pos hsw, if_pos hc]; rfl
        · have hsw : ¬ (swapFn i k' = k ∧ r' = r) := fun ⟨a, b⟩ => hc ⟨hswap.mp a, b⟩
          rw [if_neg hsw, if_neg hc]
      · intro x; rfl)
    (fun i r => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleA, wreathGroup, WreathElem.mul,
          WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm]
        have hswap : (swapFn i k' = ⟨i.val, by omega⟩) ↔ (k' = ⟨i.val + 1, by omega⟩) := by
          constructor
          · intro heq
            have hinv := congrArg (swapFn i) heq
            rw [swapFn_invol] at hinv
            rw [hinv, swapFn_eq_left i _ rfl]
          · intro heq
            rw [heq, swapFn_eq_right i _ rfl]
        by_cases hc : k' = ⟨i.val + 1, by omega⟩ ∧ r' = r
        · have hsw : swapFn i k' = ⟨i.val, by omega⟩ ∧ r' = r := ⟨hswap.mpr hc.1, hc.2⟩
          rw [if_pos hc, if_pos hsw]; rfl
        · have hsw : ¬ (swapFn i k' = ⟨i.val, by omega⟩ ∧ r' = r) :=
            fun ⟨a, b⟩ => hc ⟨hswap.mp a, b⟩
          rw [if_neg hc, if_neg hsw]; rfl
      · intro x
        change x = swapFn i (swapFn i x)
        exact (swapFn_invol i x).symm)
    (fun i r => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleB, wreathGroup, WreathElem.mul,
          WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm]
        have hswap : (swapFn i k' = ⟨i.val, by omega⟩) ↔ (k' = ⟨i.val + 1, by omega⟩) := by
          constructor
          · intro heq
            have hinv := congrArg (swapFn i) heq
            rw [swapFn_invol] at hinv
            rw [hinv, swapFn_eq_left i _ rfl]
          · intro heq
            rw [heq, swapFn_eq_right i _ rfl]
        by_cases hc : k' = ⟨i.val + 1, by omega⟩ ∧ r' = r
        · have hsw : swapFn i k' = ⟨i.val, by omega⟩ ∧ r' = r := ⟨hswap.mpr hc.1, hc.2⟩
          rw [if_pos hc, if_pos hsw]; rfl
        · have hsw : ¬ (swapFn i k' = ⟨i.val, by omega⟩ ∧ r' = r) :=
            fun ⟨a, b⟩ => hc ⟨hswap.mp a, b⟩
          rw [if_neg hc, if_neg hsw]; rfl
      · intro x
        change x = swapFn i (swapFn i x)
        exact (swapFn_invol i x).symm)
    (fun h0 r => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleA, wreathGroup, WreathElem.mul,
          WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm, swapFn_invol]
        by_cases h1 : swapFn ⟨0, h0⟩ k' = ⟨0, by omega⟩ ∧ r' = r <;>
        by_cases h2 : k' = ⟨0, by omega⟩ ∧ r' = r <;>
        simp [h1, h2, Int.add_comm]
      · intro x; rfl)
    (fun h0 r => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleB, wreathGroup, WreathElem.mul,
          WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm, swapFn_invol]
        by_cases h1 : swapFn ⟨0, h0⟩ k' = ⟨0, by omega⟩ ∧ r' = r <;>
        by_cases h2 : k' = ⟨0, by omega⟩ ∧ r' = r <;>
        simp [h1, h2, Int.add_comm]
      · intro x; rfl)
    (fun h0 r s _ x y hx hy => by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · apply wreathElem_ext
        · intro k' r'
          simp only [diagToWreathGen, wreathCross, wreathHandleA, wreathHandleB, wreathGroup,
            WreathElem.mul, WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm,
            swapFn_invol, Int.add_zero]
          split <;> split <;> simp [Int.add_comm]
        · intro x; rfl)
    (fun h0 r => by
      apply wreathElem_ext
      · intro k' r'
        simp only [diagToWreathGen, wreathCross, wreathHandleA, wreathHandleB, wreathGroup,
          WreathElem.mul, WreathElem.inv, adjSwap, FinPerm.comp, FinPerm.inv, FinPerm.idPerm,
          swapFn_invol, Int.add_zero]
        split <;> split <;> simp [Int.add_comm]
      · intro x; rfl)
    (fun _ hn => by
      rw [evalWord_wreath_commProd, evalWord_wreath_fullTwist])

/-! #### Surjectivity of `diagToWreathHom` -/

private theorem nodup_product {α β : Type} (L1 : List α) (L2 : List β)
    (h1 : L1.Nodup) (h2 : L2.Nodup) :
    (L1.flatMap (fun a => L2.map (fun b => (a, b)))).Nodup := by
  induction L1 with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (fun b => (a, b)) (fun _ _ hne heq => hne (congrArg Prod.snd heq)) h2,
      ih h1.2, ?_⟩
    intro p1 hp1 p2 hp2 heq
    subst heq
    rw [List.mem_map] at hp1
    rw [List.mem_flatMap] at hp2
    rcases hp1 with ⟨b1, _, rfl⟩
    rcases hp2 with ⟨a2, ha2, hb2⟩
    rw [List.mem_map] at hb2
    rcases hb2 with ⟨b2, _, heq2⟩
    have haeq : a2 = a := congrArg Prod.fst heq2
    subst haeq
    exact h1.1 ha2

private theorem wreath_pure_wind_in_image (g n : Nat) (closed : Bool)
    (v : Fin n → Fin g → Int × Int) :
    ∃ x : DiagQuot g n closed,
      (diagToWreathHom g n closed).toFun x = ⟨v, FinPerm.idPerm n⟩ := by
  let D := diagGroup g n closed
  let W := wreathGroup g n
  let φ := diagToWreathHom g n closed
  have hsingle : ∀ (k : Fin n) (r : Fin g) (p : Int × Int),
      ∃ x : DiagQuot g n closed,
        φ.toFun x = ⟨fun k' r' => if k' = k ∧ r' = r then p else (0, 0), FinPerm.idPerm n⟩ := by
    intro k r p
    let xa : DiagQuot g n closed := zpow D (Quot.mk _ (pos (DiagGen.handleA k r))) p.1
    let xb : DiagQuot g n closed := zpow D (Quot.mk _ (pos (DiagGen.handleB k r))) p.2
    refine ⟨D.mul xa xb, ?_⟩
    rw [φ.map_mul, hom_map_zpow φ, hom_map_zpow φ]
    have hza : ∀ z : Int,
        zpow W (wreathHandleA g n k r) z =
        ⟨fun k' r' => if k' = k ∧ r' = r then (z, 0) else (0, 0), FinPerm.idPerm n⟩ := by
      have hna : ∀ m : Nat,
          npow W (wreathHandleA g n k r) m =
          ⟨fun k' r' => if k' = k ∧ r' = r then ((m : Int), 0) else (0, 0), FinPerm.idPerm n⟩ := by
        intro m
        induction m with
        | zero =>
          apply wreathElem_ext
          · intro k' r'
            change (0, 0) = if k' = k ∧ r' = r then ((0 : Int), 0) else (0, 0)
            split <;> rfl
          · intro x; rfl
        | succ m ih =>
          rw [npow, ih]
          apply wreathElem_ext
          · intro k' r'
            simp only [W, wreathGroup, WreathElem.mul, wreathHandleA, FinPerm.idPerm]
            split <;> simp [Int.natCast_succ]
          · intro x; rfl
      intro z
      cases z with
      | ofNat m => exact hna m
      | negSucc m =>
        change W.inv (npow W (wreathHandleA g n k r) (m + 1)) = _
        rw [hna (m + 1)]
        apply wreathElem_ext
        · intro k' r'
          simp only [W, wreathGroup, WreathElem.inv, FinPerm.idPerm]
          split
          · rfl
          · simp
        · intro x; rfl
    have hzb : ∀ z : Int,
        zpow W (wreathHandleB g n k r) z =
        ⟨fun k' r' => if k' = k ∧ r' = r then (0, z) else (0, 0), FinPerm.idPerm n⟩ := by
      have hnb : ∀ m : Nat,
          npow W (wreathHandleB g n k r) m =
          ⟨fun k' r' => if k' = k ∧ r' = r then (0, (m : Int)) else (0, 0), FinPerm.idPerm n⟩ := by
        intro m
        induction m with
        | zero =>
          apply wreathElem_ext
          · intro k' r'
            change (0, 0) = if k' = k ∧ r' = r then (0, (0 : Int)) else (0, 0)
            split <;> rfl
          · intro x; rfl
        | succ m ih =>
          rw [npow, ih]
          apply wreathElem_ext
          · intro k' r'
            simp only [W, wreathGroup, WreathElem.mul, wreathHandleB, FinPerm.idPerm]
            split <;> simp [Int.natCast_succ]
          · intro x; rfl
      intro z
      cases z with
      | ofNat m => exact hnb m
      | negSucc m =>
        change W.inv (npow W (wreathHandleB g n k r) (m + 1)) = _
        rw [hnb (m + 1)]
        apply wreathElem_ext
        · intro k' r'
          simp only [W, wreathGroup, WreathElem.inv, FinPerm.idPerm]
          split
          · rfl
          · simp
        · intro x; rfl
    have hφA : φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA k r))) =
        wreathHandleA g n k r := W.mul_one _
    have hφB : φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB k r))) =
        wreathHandleB g n k r := W.mul_one _
    rw [hφA, hφB, hza p.1, hzb p.2]
    apply wreathElem_ext
    · intro k' r'
      simp only [wreathGroup, WreathElem.mul, FinPerm.idPerm]
      split <;> simp
    · intro x; rfl
  have hfold : ∀ (L : List (Fin n × Fin g)), L.Nodup →
      ∃ x : DiagQuot g n closed,
        φ.toFun x = ⟨fun k' r' => if (k', r') ∈ L then v k' r' else (0, 0), FinPerm.idPerm n⟩ := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨D.one, ?_⟩
      rw [hom_map_one φ]
      apply wreathElem_ext
      · intro k' r'; rfl
      · intro x; rfl
    | cons kr rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rcases hsingle kr.1 kr.2 (v kr.1 kr.2) with ⟨x1, hx1⟩
      rcases ih hnd.2 with ⟨x2, hx2⟩
      refine ⟨D.mul x1 x2, ?_⟩
      rw [φ.map_mul, hx1, hx2]
      apply wreathElem_ext
      · intro k' r'
        simp only [wreathGroup, WreathElem.mul, FinPerm.idPerm, List.mem_cons]
        by_cases heq : k' = kr.1 ∧ r' = kr.2
        · rcases kr with ⟨k0, r0⟩
          rcases heq with ⟨rfl, rfl⟩
          simp [hnd.1]
        · have hp : (k', r') ≠ kr := fun h => heq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          by_cases hmem : (k', r') ∈ rest <;> simp [heq, hp, hmem]
      · intro x; rfl
  let allPairs : List (Fin n × Fin g) :=
    (List.finRange n).flatMap (fun k => (List.finRange g).map (fun r => (k, r)))
  have hnd_all : allPairs.Nodup :=
    nodup_product (List.finRange n) (List.finRange g) (List.nodup_finRange n) (List.nodup_finRange g)
  rcases hfold allPairs hnd_all with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [hx]
  apply wreathElem_ext
  · intro k' r'
    have hmem : (k', r') ∈ allPairs := by
      simp only [allPairs, List.mem_flatMap, List.mem_map]
      exact ⟨k', List.mem_finRange k', r', List.mem_finRange r', rfl⟩
    simp [hmem]
  · intro x'; rfl

/-- Bubble-swap permutation sending `n` to `j` by composing `s_j ⋯ s_{n-1}`. -/
private def bubbleSwapList : (n j : Nat) → j ≤ n → List (Fin n)
  | 0, _, _ => []
  | n + 1, j, hj =>
    if hlt : j < n + 1 then
      ⟨j, hlt⟩ :: bubbleSwapList (n + 1) (j + 1) (by omega)
    else []
termination_by n j _ => n - j

private def applySwaps {n : Nat} (swaps : List (Fin (n - 1))) : FinPerm n :=
  swaps.foldr (fun i p => FinPerm.comp (adjSwap i) p) (FinPerm.idPerm n)

private theorem applySwaps_append {n : Nat} (u v : List (Fin (n - 1))) :
    applySwaps (u ++ v) = FinPerm.comp (applySwaps u) (applySwaps v) := by
  induction u with
  | nil =>
    apply finPerm_ext; intro x; rfl
  | cons i is ih =>
    simp only [List.cons_append, applySwaps, List.foldr_cons]
    change FinPerm.comp (adjSwap i) (applySwaps (is ++ v)) =
      FinPerm.comp (FinPerm.comp (adjSwap i) (applySwaps is)) (applySwaps v)
    rw [ih]
    apply finPerm_ext; intro x; rfl

private theorem bubbleSwap_sends_last (m : Nat) :
    ∀ (j : Nat) (hj : j ≤ m),
      (applySwaps (n := m + 1) (bubbleSwapList m j hj)).toFun ⟨m, Nat.lt_succ_self m⟩ =
        ⟨j, Nat.lt_succ_of_le hj⟩ := by
  intro j hj
  induction hdiff : m - j generalizing j with
  | zero =>
    have heq : j = m := by omega
    subst heq
    revert hj hdiff
    cases j with
    | zero =>
      intros
      unfold bubbleSwapList
      rfl
    | succ k =>
      intros
      unfold bubbleSwapList
      have hnot : ¬ (k + 1 < k + 1) := by omega
      simp only [hnot, ↓reduceDIte, applySwaps, List.foldr_nil, FinPerm.idPerm]
  | succ d ih =>
    have hlt : j < m := by omega
    revert ih hj hdiff hlt
    cases m with
    | zero => intros; omega
    | succ k =>
      intro ih hj hdiff hlt
      unfold bubbleSwapList
      simp only [hlt, ↓reduceDIte, applySwaps, List.foldr_cons]
      change swapFn ⟨j, hlt⟩ ((applySwaps (n := k + 2)
        (bubbleSwapList (k + 1) (j + 1) (by omega))).toFun
        ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = ⟨j, Nat.lt_succ_of_le hj⟩
      rw [ih (j + 1) (by omega) (by omega)]
      exact swapFn_eq_right ⟨j, hlt⟩ ⟨j + 1, by omega⟩ rfl

private def liftSwap {n : Nat} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

private theorem swapFn_lift_castSucc {n : Nat} (i : Fin (n - 1)) (y : Fin n) :
    swapFn (n := n + 1) (liftSwap i) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ =
      ⟨(swapFn i y).val, Nat.lt_succ_of_lt (swapFn i y).isLt⟩ := by
  by_cases h1 : y.val = i.val
  · rw [swapFn_eq_left (n := n + 1) (liftSwap i) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ h1,
        swapFn_eq_left i y h1]
    rfl
  · by_cases h2 : y.val = i.val + 1
    · rw [swapFn_eq_right (n := n + 1) (liftSwap i) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ h2,
          swapFn_eq_right i y h2]
      rfl
    · rw [swapFn_eq_other (n := n + 1) (liftSwap i) ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ h1 h2,
          swapFn_eq_other i y h1 h2]

private theorem applySwaps_lift_castSucc {n : Nat} (swaps : List (Fin (n - 1))) (x : Fin n) :
    (applySwaps (n := n + 1) (swaps.map liftSwap)).toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ =
      ⟨((applySwaps swaps).toFun x).val, Nat.lt_succ_of_lt ((applySwaps swaps).toFun x).isLt⟩ := by
  induction swaps with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, applySwaps, List.foldr_cons]
    change swapFn (liftSwap i) ((applySwaps (n := n + 1) (is.map liftSwap)).toFun
      ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) =
      ⟨(swapFn i ((applySwaps is).toFun x)).val, _⟩
    rw [ih]
    exact swapFn_lift_castSucc i ((applySwaps is).toFun x)

private theorem applySwaps_lift_last {n : Nat} (swaps : List (Fin (n - 1))) :
    (applySwaps (n := n + 1) (swaps.map liftSwap)).toFun ⟨n, Nat.lt_succ_self n⟩ =
      ⟨n, Nat.lt_succ_self n⟩ := by
  induction swaps with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, applySwaps, List.foldr_cons]
    change swapFn (liftSwap i) ((applySwaps (n := n + 1) (is.map liftSwap)).toFun
      ⟨n, Nat.lt_succ_self n⟩) = ⟨n, Nat.lt_succ_self n⟩
    rw [ih]
    exact swapFn_eq_other (liftSwap i) ⟨n, Nat.lt_succ_self n⟩ (by dsimp [liftSwap]; omega)
      (by dsimp [liftSwap]; omega)

private theorem applySwaps_reverse_inv {n : Nat} (swaps : List (Fin (n - 1))) :
    FinPerm.comp (applySwaps swaps) (applySwaps swaps.reverse) = FinPerm.idPerm n := by
  induction swaps with
  | nil => apply finPerm_ext; intro x; rfl
  | cons i is ih =>
    rw [List.reverse_cons, show i :: is = [i] ++ is from rfl]
    rw [applySwaps_append [i] is, applySwaps_append is.reverse [i]]
    apply finPerm_ext
    intro x
    change swapFn i ((FinPerm.comp (applySwaps is) (applySwaps is.reverse)).toFun (swapFn i x)) = x
    rw [ih]
    exact swapFn_invol i x

private theorem finPerm_is_swaps : ∀ (n : Nat) (p : FinPerm n),
    ∃ swaps : List (Fin (n - 1)), applySwaps swaps = p
  | 0, p => ⟨[], finPerm_ext (fun x => Fin.elim0 x)⟩
  | n + 1, p => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let j : Fin (n + 1) := p.invFun last
    let bswaps : List (Fin n) := bubbleSwapList n j.val (Nat.le_of_lt_succ j.isLt)
    let q : FinPerm (n + 1) := FinPerm.comp p (applySwaps (n := n + 1) bswaps)
    have hq_last : q.toFun last = last := by
      change p.toFun ((applySwaps (n := n + 1) bswaps).toFun last) = last
      rw [bubbleSwap_sends_last n j.val (Nat.le_of_lt_succ j.isLt)]
      exact p.right_inv last
    have hq_inv_last : q.invFun last = last := by
      have h := congrArg q.invFun hq_last
      rw [q.left_inv] at h
      exact h.symm
    have hq_lt : ∀ x : Fin n, (q.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n := by
      intro x
      have hle : (q.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < n + 1 := (q.toFun _).isLt
      have hne : q.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro heq
        have h := congrArg q.invFun heq
        rw [q.left_inv, hq_inv_last] at h
        have hval := congrArg Fin.val h
        dsimp only [last] at hval
        omega
      have hvalne : (q.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ n :=
        fun h => hne (Fin.ext h)
      omega
    have hq_inv_lt : ∀ y : Fin n, (q.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < n := by
      intro y
      have hle : (q.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < n + 1 := (q.invFun _).isLt
      have hne : q.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ ≠ last := by
        intro heq
        have h := congrArg q.toFun heq
        rw [q.right_inv, hq_last] at h
        have hval := congrArg Fin.val h
        dsimp only [last] at hval
        omega
      have hvalne : (q.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≠ n :=
        fun h => hne (Fin.ext h)
      omega
    let qRestr : FinPerm n :=
      { toFun := fun x => ⟨(q.toFun ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hq_lt x⟩
        invFun := fun y => ⟨(q.invFun ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val, hq_inv_lt y⟩
        left_inv := fun x => Fin.ext (by
          dsimp only
          have h := q.left_inv ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          exact congrArg Fin.val h)
        right_inv := fun y => Fin.ext (by
          dsimp only
          have h := q.right_inv ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
          exact congrArg Fin.val h) }
    rcases finPerm_is_swaps n qRestr with ⟨rswaps, hrswaps⟩
    refine ⟨rswaps.map liftSwap ++ bswaps.reverse, ?_⟩
    rw [applySwaps_append (n := n + 1)]
    have hlift : applySwaps (n := n + 1) (rswaps.map liftSwap) = q := by
      apply finPerm_ext
      intro x
      by_cases hx : x.val < n
      · have hx' : x = ⟨x.val, Nat.lt_succ_of_lt hx⟩ := rfl
        rw [hx', applySwaps_lift_castSucc rswaps ⟨x.val, hx⟩, hrswaps]
      · have hxeq : x = last := Fin.ext (by have := x.isLt; dsimp [last]; omega)
        rw [hxeq, applySwaps_lift_last, hq_last]
    rw [hlift]
    apply finPerm_ext
    intro x
    change p.toFun ((FinPerm.comp (applySwaps (n := n + 1) bswaps)
      (applySwaps (n := n + 1) bswaps.reverse)).toFun x) = p.toFun x
    rw [applySwaps_reverse_inv (n := n + 1)]
    rfl

private theorem wreath_pure_perm_in_image (g n : Nat) (closed : Bool) (p : FinPerm n) :
    ∃ x : DiagQuot g n closed,
      (diagToWreathHom g n closed).toFun x = ⟨fun _ _ => (0, 0), p⟩ := by
  rcases finPerm_is_swaps n p with ⟨swaps, rfl⟩
  let w : List (Signed (DiagGen g n)) := swaps.map (fun i => (true, DiagGen.cross i))
  refine ⟨Quot.mk (DiagRel g n closed) w, ?_⟩
  change evalWord (wreathGroup g n) (diagToWreathGen g n) w = _
  induction swaps with
  | nil => rfl
  | cons i is ih =>
    simp only [w, List.map_cons, evalWord]
    change (wreathGroup g n).mul (wreathCross g n i)
      (evalWord (wreathGroup g n) (diagToWreathGen g n)
        (is.map (fun j => (true, DiagGen.cross j)))) = _
    rw [ih]
    apply wreathElem_ext
    · intro k r; rfl
    · intro x; rfl

private theorem diagToWreath_surjective (g n : Nat) (closed : Bool) :
    ∀ y : WreathElem g n, ∃ x : DiagQuot g n closed,
      (diagToWreathHom g n closed).toFun x = y := by
  intro y
  rcases wreath_pure_wind_in_image g n closed y.wind with ⟨x1, hx1⟩
  rcases wreath_pure_perm_in_image g n closed y.perm with ⟨x2, hx2⟩
  refine ⟨(diagGroup g n closed).mul x1 x2, ?_⟩
  rw [(diagToWreathHom g n closed).map_mul, hx1, hx2]
  apply wreathElem_ext
  · intro k r
    simp only [wreathGroup, WreathElem.mul, FinPerm.idPerm, Int.add_zero]
  · intro x; rfl

/-! ### Section 5: Part 3 — Exact Abelianization Classification -/

private theorem abelian_cross_eq {g n : Nat} {closed : Bool} {B : Type} {sB : SimpleGroup B}
    (hB : IsAbelian sB) (φ : GroupHom (diagGroup g n closed) sB) (h0 : 0 < n - 1) :
    ∀ i : Fin (n - 1),
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross i))) =
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨0, h0⟩))) := by
  have hstep : ∀ (j : Nat) (hj : j + 1 < n - 1),
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨j + 1, hj⟩))) =
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨j, Nat.lt_of_succ_lt hj⟩))) := by
    intro j hj
    let si := φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨j, Nat.lt_of_succ_lt hj⟩)))
    let sj := φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨j + 1, hj⟩)))
    have hr3 : sB.mul (sB.mul si sj) si = sB.mul (sB.mul sj si) sj := by
      have h := congrArg φ.toFun (Quot.sound (DiagRel.r3 (g := g) (n := n) (closed := closed) j hj))
      change φ.toFun ((diagGroup g n closed).mul
        ((diagGroup g n closed).mul (Quot.mk _ (pos (DiagGen.cross ⟨j, Nat.lt_of_succ_lt hj⟩)))
          (Quot.mk _ (pos (DiagGen.cross ⟨j + 1, hj⟩))))
        (Quot.mk _ (pos (DiagGen.cross ⟨j, Nat.lt_of_succ_lt hj⟩)))) =
        φ.toFun ((diagGroup g n closed).mul
          ((diagGroup g n closed).mul (Quot.mk _ (pos (DiagGen.cross ⟨j + 1, hj⟩)))
            (Quot.mk _ (pos (DiagGen.cross ⟨j, Nat.lt_of_succ_lt hj⟩))))
          (Quot.mk _ (pos (DiagGen.cross ⟨j + 1, hj⟩)))) at h
      rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul] at h
      exact h
    rw [hB si sj] at hr3
    exact (mul_left_cancel sB hr3).symm
  intro i
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => rfl
  | succ k ih =>
    exact (hstep k hm).trans (ih (Nat.lt_of_succ_lt hm))

private theorem abelian_handle_eq {g n : Nat} {closed : Bool} {B : Type} {sB : SimpleGroup B}
    (hB : IsAbelian sB) (φ : GroupHom (diagGroup g n closed) sB) (hn : 0 < n) (r : Fin g) :
    (∀ k : Fin n,
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA k r))) =
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨0, hn⟩ r)))) ∧
    (∀ k : Fin n,
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB k r))) =
      φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨0, hn⟩ r)))) := by
  constructor
  · intro ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ k ih =>
      have h := congrArg φ.toFun
        (Quot.sound (DiagRel.slideA (g := g) (n := n) (closed := closed) ⟨k, by omega⟩ r))
      have h1 : φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨k + 1, hm⟩ r))) =
          sB.mul (sB.mul (sB.inv (φ.toFun (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))))
            (φ.toFun (Quot.mk _ (pos (DiagGen.handleA ⟨k, by omega⟩ r)))))
            (φ.toFun (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))) := by
        change φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨k + 1, hm⟩ r))) =
          φ.toFun ((diagGroup g n closed).mul
            ((diagGroup g n closed).mul
              ((diagGroup g n closed).inv (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩))))
              (Quot.mk _ (pos (DiagGen.handleA ⟨k, by omega⟩ r))))
            (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))) at h
        rw [φ.map_mul, φ.map_mul, hom_map_inv φ] at h
        exact h
      rw [h1, hB (sB.inv _), sB.mul_assoc, sB.inv_mul_cancel, sB.mul_one]
      exact ih (by omega)
  · intro ⟨m, hm⟩
    induction m with
    | zero => rfl
    | succ k ih =>
      have h := congrArg φ.toFun
        (Quot.sound (DiagRel.slideB (g := g) (n := n) (closed := closed) ⟨k, by omega⟩ r))
      have h1 : φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨k + 1, hm⟩ r))) =
          sB.mul (sB.mul (sB.inv (φ.toFun (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))))
            (φ.toFun (Quot.mk _ (pos (DiagGen.handleB ⟨k, by omega⟩ r)))))
            (φ.toFun (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))) := by
        change φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨k + 1, hm⟩ r))) =
          φ.toFun ((diagGroup g n closed).mul
            ((diagGroup g n closed).mul
              ((diagGroup g n closed).inv (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩))))
              (Quot.mk _ (pos (DiagGen.handleB ⟨k, by omega⟩ r))))
            (Quot.mk _ (pos (DiagGen.cross ⟨k, by omega⟩)))) at h
        rw [φ.map_mul, φ.map_mul, hom_map_inv φ] at h
        exact h
      rw [h1, hB (sB.inv _), sB.mul_assoc, sB.inv_mul_cancel, sB.mul_one]
      exact ih (by omega)

/-! #### Case 3a: Disk (`g = 0`, `closed = false`, `n ≥ 2`) -/

private def diskAbGen (n : Nat) : DiagGen 0 n → Int
  | DiagGen.cross _ => 1
  | DiagGen.handleA _ r => Fin.elim0 r
  | DiagGen.handleB _ r => Fin.elim0 r

private def diskAbHom (n : Nat) : GroupHom (diagGroup 0 n false) intGroup :=
  diagLiftHom intGroup (diskAbGen n)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ r _ _ => Fin.elim0 r)
    (fun _ _ r _ _ => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r _ _ _ _ _ _ => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun hc _ => Bool.noConfusion hc)

private theorem diskAb_isAbelianization (n : Nat) (hn : 2 ≤ n) :
    IsAbelianization (diskAbHom n) := by
  refine ⟨Int.add_comm, fun B sB hB φ => ?_⟩
  let g0 : B := φ.toFun (Quot.mk (DiagRel 0 n false) (pos (DiagGen.cross ⟨0, by omega⟩)))
  let ψ : GroupHom intGroup sB :=
    { toFun := fun z => zpow sB g0 z
      map_mul := fun x y => zpow_add sB g0 x y }
  have hcomm : ∀ x : DiagQuot 0 n false, ψ.toFun ((diskAbHom n).toFun x) = φ.toFun x := by
    intro x
    induction x using Quot.ind with | _ w =>
    rw [← diag_evalWord_mk w, evalWord_hom (diskAbHom n), evalWord_hom φ, evalWord_hom ψ]
    congr 1
    funext gen
    cases gen with
    | cross i =>
      change zpow sB g0 1 = φ.toFun (Quot.mk _ (pos (DiagGen.cross i)))
      rw [zpow_one]
      exact (abelian_cross_eq hB φ (by omega) i).symm
    | handleA _ r => exact Fin.elim0 r
    | handleB _ r => exact Fin.elim0 r
  refine ⟨ψ, hcomm, fun ψ' hψ' => ?_⟩
  apply hom_ext
  intro z
  have h1 : ψ'.toFun 1 = g0 := by
    have h := hψ' (Quot.mk (DiagRel 0 n false) (pos (DiagGen.cross ⟨0, by omega⟩)))
    have hval : (diskAbHom n).toFun (Quot.mk (DiagRel 0 n false) (pos (DiagGen.cross ⟨0, by omega⟩))) = 1 :=
      Int.add_zero 1
    rw [hval] at h
    exact h
  have hz : z = zpow intGroup 1 z := by
    have hnat : ∀ m : Nat, (m : Int) = npow intGroup 1 m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [npow, ← ih]
        exact Int.natCast_succ k
    cases z with
    | ofNat m => exact hnat m
    | negSucc m =>
      change Int.negSucc m = Int.neg (npow intGroup 1 (m + 1))
      rw [← hnat (m + 1)]
      rfl
  calc ψ'.toFun z = ψ'.toFun (zpow intGroup 1 z) := congrArg ψ'.toFun hz
    _ = zpow sB (ψ'.toFun 1) z := hom_map_zpow ψ' 1 z
    _ = zpow sB g0 z := by rw [h1]

private theorem disk_r1_obstruction (n : Nat) (hn : 2 ≤ n) (k : Nat) (hk : 0 < k) :
    Quot.mk (DiagRel 0 n false)
      (List.replicate k (true, DiagGen.cross (g := 0) (n := n) ⟨0, by omega⟩)) ≠
    Quot.mk (DiagRel 0 n false) [] := by
  have hrep : ∀ m : Nat, evalWord intGroup (diskAbGen n)
      (List.replicate m (true, DiagGen.cross (g := 0) (n := n) ⟨0, by omega⟩)) = (m : Int) := by
    intro m
    induction m with
    | zero => rfl
    | succ j ih =>
      rw [List.replicate_succ, evalWord, ih]
      change (1 : Int) + (j : Int) = ((j + 1 : Nat) : Int)
      omega
  intro heq
  have h := congrArg (diskAbHom n).toFun heq
  change evalWord intGroup (diskAbGen n)
      (List.replicate k (true, DiagGen.cross (g := 0) (n := n) ⟨0, by omega⟩)) = (0 : Int) at h
  rw [hrep k] at h
  change (k : Int) = 0 at h
  omega

/-! #### Case 3b: Sphere (`g = 0`, `closed = true`, `n ≥ 2`) -/

private def sphereAbGen (n : Nat) (hn : 2 ≤ n) : DiagGen 0 n → Fin (2 * (n - 1))
  | DiagGen.cross _ => ⟨1 % (2 * (n - 1)), Nat.mod_lt 1 (by omega)⟩
  | DiagGen.handleA _ r => Fin.elim0 r
  | DiagGen.handleB _ r => Fin.elim0 r

private theorem evalWord_zmod_list (m : Nat) (hm : 0 < m) {α : Type} (f : α → Fin m)
    (c : Nat) (hc : ∀ x, (f x).val = c % m) (l : List α) :
    (evalWord (zmodGroup m hm) f (l.map (fun x => (true, x)))).val = (l.length * c) % m := by
  induction l with
  | nil => simp [evalWord, zmodGroup]
  | cons a rest ih =>
    rw [List.map_cons, evalWord, List.length_cons]
    change ((f a).val + (evalWord (zmodGroup m hm) f (rest.map (fun x => (true, x)))).val) % m =
      (rest.length + 1) * c % m
    rw [ih, hc a, Nat.mod_add_mod, Nat.add_mod_mod]
    have hsum : c + rest.length * c = (rest.length + 1) * c := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hsum]

private def sphereAbHom (n : Nat) (hn : 2 ≤ n) :
    GroupHom (diagGroup 0 n true) (zmodGroup (2 * (n - 1)) (by omega)) :=
  diagLiftHom (zmodGroup (2 * (n - 1)) (by omega)) (sphereAbGen n hn)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ r _ _ => Fin.elim0 r)
    (fun _ _ r _ _ => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ r _ _ _ _ _ _ => Fin.elim0 r)
    (fun _ r => Fin.elim0 r)
    (fun _ _ => by
      let m := 2 * (n - 1)
      have hm : 0 < m := by omega
      apply Fin.ext
      simp only [diagCommProd, diagFullTwist, List.finRange_zero, List.flatMap_nil, evalWord,
        evalWord_append]
      have h1 := evalWord_zmod_list m hm (sphereAbGen n hn) 1
        (fun x => by cases x with | cross _ => rfl | handleA _ r => exact Fin.elim0 r | handleB _ r => exact Fin.elim0 r)
        ((List.finRange (n - 1)).map DiagGen.cross)
      have h2 := evalWord_zmod_list m hm (sphereAbGen n hn) 1
        (fun x => by cases x with | cross _ => rfl | handleA _ r => exact Fin.elim0 r | handleB _ r => exact Fin.elim0 r)
        ((List.finRange (n - 1)).reverse.map DiagGen.cross)
      simp only [List.map_map, List.length_map, List.length_reverse, List.length_finRange,
        Nat.mul_one] at h1 h2
      change 0 = ((evalWord (zmodGroup m hm) (sphereAbGen n hn)
          ((List.finRange (n - 1)).map (fun i => (true, DiagGen.cross i)))).val +
        (evalWord (zmodGroup m hm) (sphereAbGen n hn)
          ((List.finRange (n - 1)).map (fun i => (true, DiagGen.cross i))).reverse).val) % m
      rw [← List.map_reverse]
      have hl1 : List.map (fun i => (true, DiagGen.cross (g := 0) (n := n) i)) (List.finRange (n - 1)) =
          List.map ((fun x => (true, x)) ∘ DiagGen.cross (g := 0) (n := n)) (List.finRange (n - 1)) := rfl
      have hl2 : List.map (fun i => (true, DiagGen.cross (g := 0) (n := n) i)) (List.finRange (n - 1)).reverse =
          List.map ((fun x => (true, x)) ∘ DiagGen.cross (g := 0) (n := n)) (List.finRange (n - 1)).reverse := rfl
      rw [hl1, hl2, h1, h2, Nat.mod_add_mod, Nat.add_mod_mod]
      have h2n : (n - 1) + (n - 1) = m := by omega
      rw [h2n, Nat.mod_self])

private theorem sphereAb_isAbelianization (n : Nat) (hn : 2 ≤ n) :
    IsAbelianization (sphereAbHom n hn) := by
  let m := 2 * (n - 1)
  have hm : 0 < m := by omega
  refine ⟨fun a b => Fin.ext (by dsimp [zmodGroup]; rw [Nat.add_comm]), fun B sB hB φ => ?_⟩
  let g0 : B := φ.toFun (Quot.mk (DiagRel 0 n true) (pos (DiagGen.cross ⟨0, by omega⟩)))
  have hord : npow sB g0 m = sB.one := by
    have hbd := congrArg φ.toFun
      (Quot.sound (DiagRel.boundary_slide (g := 0) (n := n) (closed := true) rfl (by omega)))
    have hcomm_nil : diagCommProd 0 n (by omega) = [] := rfl
    rw [hcomm_nil] at hbd
    have h1 : φ.toFun (Quot.mk (DiagRel 0 n true) []) = sB.one := hom_map_one φ
    rw [h1] at hbd
    have htwist : ∀ l : List (Fin (n - 1)),
        φ.toFun (Quot.mk (DiagRel 0 n true) (l.map (fun i => (true, DiagGen.cross i)))) =
          npow sB g0 l.length := by
      intro l
      induction l with
      | nil => exact hom_map_one φ
      | cons i is ih =>
        have hcons : Quot.mk (DiagRel 0 n true) ((i :: is).map (fun j => (true, DiagGen.cross j))) =
            (diagGroup 0 n true).mul (Quot.mk _ (pos (DiagGen.cross i)))
              (Quot.mk _ (is.map (fun j => (true, DiagGen.cross j)))) := rfl
        rw [hcons, φ.map_mul, ih, abelian_cross_eq hB φ (by omega) i, List.length_cons, npow]
        exact hB g0 (npow sB g0 is.length)
    have hft : φ.toFun (Quot.mk (DiagRel 0 n true) (diagFullTwist 0 n)) = npow sB g0 m := by
      simp only [diagFullTwist]
      have happ : Quot.mk (DiagRel 0 n true)
          (List.map (fun i => (true, DiagGen.cross i)) (List.finRange (n - 1)) ++
            (List.map (fun i => (true, DiagGen.cross i)) (List.finRange (n - 1))).reverse) =
          (diagGroup 0 n true).mul
            (Quot.mk _ (List.map (fun i => (true, DiagGen.cross i)) (List.finRange (n - 1))))
            (Quot.mk _ (List.map (fun i => (true, DiagGen.cross i)) (List.finRange (n - 1)).reverse)) := by
        rw [List.map_reverse]
        rfl
      rw [happ, φ.map_mul, htwist, htwist, List.length_reverse, List.length_finRange, ← npow_add]
      have h2n : (n - 1) + (n - 1) = m := by omega
      rw [h2n]
    rw [hft] at hbd
    exact hbd.symm
  have hmod_npow : ∀ k : Nat, npow sB g0 (k % m) = npow sB g0 k := by
    intro k
    have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
    calc npow sB g0 (k % m)
        = sB.mul sB.one (npow sB g0 (k % m)) := (sB.one_mul _).symm
      _ = sB.mul (npow sB (npow sB g0 m) (k / m)) (npow sB g0 (k % m)) := by
            rw [hord, npow_one_eq_one]
      _ = npow sB g0 (m * (k / m) + k % m) := by rw [← npow_mul, ← npow_add]
      _ = npow sB g0 k := by rw [hdiv]
  let ψ : GroupHom (zmodGroup m hm) sB :=
    { toFun := fun a => npow sB g0 a.val
      map_mul := fun a b => by
        change npow sB g0 ((a.val + b.val) % m) = sB.mul (npow sB g0 a.val) (npow sB g0 b.val)
        rw [hmod_npow, npow_add] }
  have hcomm : ∀ x : DiagQuot 0 n true, ψ.toFun ((sphereAbHom n hn).toFun x) = φ.toFun x := by
    intro x
    induction x using Quot.ind with | _ w =>
    rw [← diag_evalWord_mk w, evalWord_hom (sphereAbHom n hn), evalWord_hom φ, evalWord_hom ψ]
    congr 1
    funext gen
    cases gen with
    | cross i =>
      have hval : (sphereAbHom n hn).toFun (Quot.mk (DiagRel 0 n true) (pos (DiagGen.cross i))) =
          ⟨1 % m, Nat.mod_lt 1 hm⟩ := (zmodGroup m hm).mul_one _
      rw [hval]
      change npow sB g0 (1 % m) = φ.toFun (Quot.mk _ (pos (DiagGen.cross i)))
      rw [hmod_npow]
      change sB.mul sB.one g0 = _
      rw [sB.one_mul]
      exact (abelian_cross_eq hB φ (by omega) i).symm
    | handleA _ r => exact Fin.elim0 r
    | handleB _ r => exact Fin.elim0 r
  refine ⟨ψ, hcomm, fun ψ' hψ' => ?_⟩
  apply hom_ext
  intro a
  have h1 : ψ'.toFun ⟨1 % m, Nat.mod_lt 1 hm⟩ = g0 := by
    have h := hψ' (Quot.mk (DiagRel 0 n true) (pos (DiagGen.cross ⟨0, by omega⟩)))
    have hval : (sphereAbHom n hn).toFun (Quot.mk (DiagRel 0 n true) (pos (DiagGen.cross ⟨0, by omega⟩))) =
        ⟨1 % m, Nat.mod_lt 1 hm⟩ := (zmodGroup m hm).mul_one _
    rw [hval] at h
    exact h
  have ha : a = npow (zmodGroup m hm) ⟨1 % m, Nat.mod_lt 1 hm⟩ a.val := by
    have hgen : ∀ k : Nat, (npow (zmodGroup m hm) ⟨1 % m, Nat.mod_lt 1 hm⟩ k).val = k % m := by
      intro k
      induction k with
      | zero => simp [npow, zmodGroup]
      | succ j ih =>
        rw [npow]
        change ((npow (zmodGroup m hm) ⟨1 % m, Nat.mod_lt 1 hm⟩ j).val + 1 % m) % m = (j + 1) % m
        rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]
    apply Fin.ext
    rw [hgen a.val, Nat.mod_eq_of_lt a.isLt]
  calc ψ'.toFun a = ψ'.toFun (npow (zmodGroup m hm) ⟨1 % m, Nat.mod_lt 1 hm⟩ a.val) :=
        congrArg ψ'.toFun ha
    _ = npow sB (ψ'.toFun ⟨1 % m, Nat.mod_lt 1 hm⟩) a.val := hom_map_npow ψ' _ a.val
    _ = npow sB g0 a.val := by rw [h1]

private theorem sphere_n2_witness :
    Quot.mk (DiagRel 0 2 true)
        (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩) ++
          pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) =
      Quot.mk (DiagRel 0 2 true) [] ∧
    Quot.mk (DiagRel 0 2 true) (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) ≠
      Quot.mk (DiagRel 0 2 true) [] := by
  constructor
  · exact (Quot.sound (DiagRel.boundary_slide (g := 0) (n := 2) (closed := true) rfl (by decide))).symm
  · intro heq
    have h := congrArg (sphereAbHom 2 (by decide)).toFun heq
    have hval := congrArg Fin.val h
    exact Nat.one_ne_zero hval

/-! #### Case 3c: Higher Genus (`g ≥ 1`, `n ≥ 2`, `closed : Bool`) -/

private def genusAbGen (g n : Nat) : DiagGen g n → (Fin g → Int × Int) × Bool
  | DiagGen.cross _ => (fun _ => (0, 0), true)
  | DiagGen.handleA _ r => (fun r' => if r' = r then (1, 0) else (0, 0), false)
  | DiagGen.handleB _ r => (fun r' => if r' = r then (0, 1) else (0, 0), false)

private theorem z2gCrossZ2_comm (g : Nat) : IsAbelian (z2gCrossZ2Group g) := by
  intro a b
  cases a; cases b
  simp only [z2gCrossZ2Group, Prod.mk.injEq, Bool.xor_comm, and_true]
  funext r
  simp [Int.add_comm]

private theorem evalWord_genusAb_commProd (g n : Nat) (hn : 0 < n) :
    evalWord (z2gCrossZ2Group g) (genusAbGen g n) (diagCommProd g n hn) =
      (z2gCrossZ2Group g).one := by
  simp only [diagCommProd]
  induction (List.finRange g) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, evalWord_append, ih, evalWord_pos, evalWord_neg]
    rw [(z2gCrossZ2Group g).mul_one]
    apply Prod.ext
    · funext r'
      simp only [genusAbGen, z2gCrossZ2Group]
      split <;> simp
    · rfl

private theorem evalWord_genusAb_fullTwist (g n : Nat) :
    evalWord (z2gCrossZ2Group g) (genusAbGen g n) (diagFullTwist g n) =
      (z2gCrossZ2Group g).one := by
  simp only [diagFullTwist]
  have hgen : ∀ l : List (Fin (n - 1)),
      evalWord (z2gCrossZ2Group g) (genusAbGen g n)
        (l.map (fun i => (true, DiagGen.cross i)) ++
          (l.map (fun i => (true, DiagGen.cross i))).reverse) =
      (z2gCrossZ2Group g).one := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, List.reverse_cons, List.cons_append]
      rw [evalWord, ← List.append_assoc, evalWord_append, ih, (z2gCrossZ2Group g).one_mul]
      simp only [evalWord, genusAbGen, z2gCrossZ2Group]
      rfl
  exact hgen (List.finRange (n - 1))

private def genusAbHom (g n : Nat) (closed : Bool) :
    GroupHom (diagGroup g n closed) (z2gCrossZ2Group g) :=
  diagLiftHom (z2gCrossZ2Group g) (genusAbGen g n)
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => z2gCrossZ2_comm g _ _)
    (fun _ _ _ _ _ => z2gCrossZ2_comm g _ _)
    (fun _ r => by
      apply Prod.ext
      · funext r'; simp only [genusAbGen, z2gCrossZ2Group]; split <;> simp
      · rfl)
    (fun _ r => by
      apply Prod.ext
      · funext r'; simp only [genusAbGen, z2gCrossZ2Group]; split <;> simp
      · rfl)
    (fun _ r => by
      apply Prod.ext
      · funext r'; simp only [genusAbGen, z2gCrossZ2Group]; split <;> simp
      · rfl)
    (fun _ r => by
      apply Prod.ext
      · funext r'; simp only [genusAbGen, z2gCrossZ2Group]; split <;> simp
      · rfl)
    (fun _ _ _ _ x y _ _ => by
      dsimp only
      rw [z2gCrossZ2_comm g _ (genusAbGen g n y)]
      simp only [(z2gCrossZ2Group g).mul_assoc])
    (fun _ r => by
      apply Prod.ext
      · funext r'; simp only [genusAbGen, z2gCrossZ2Group]; split <;> simp
      · rfl)
    (fun _ hn => by
      rw [evalWord_genusAb_commProd, evalWord_genusAb_fullTwist])

private def prodFin {B : Type} (sB : SimpleGroup B) {g : Nat} (f : Fin g → B) : B :=
  (List.finRange g).foldr (fun r acc => sB.mul (f r) acc) sB.one

private theorem prodFin_mul {B : Type} {sB : SimpleGroup B} (hB : IsAbelian sB) {g : Nat}
    (f1 f2 : Fin g → B) :
    prodFin sB (fun r => sB.mul (f1 r) (f2 r)) = sB.mul (prodFin sB f1) (prodFin sB f2) := by
  unfold prodFin
  induction (List.finRange g) with
  | nil => exact (sB.one_mul sB.one).symm
  | cons r rs ih =>
    simp only [List.foldr_cons, ih]
    rw [sB.mul_assoc, ← sB.mul_assoc (f2 r), hB (f2 r) _, sB.mul_assoc, ← sB.mul_assoc]

private theorem prodFin_single {B : Type} {sB : SimpleGroup B} {g : Nat} (r0 : Fin g) (b : B) :
    prodFin sB (fun r => if r = r0 then b else sB.one) = b := by
  have hgen : ∀ (L : List (Fin g)), L.Nodup →
      L.foldr (fun r acc => sB.mul (if r = r0 then b else sB.one) acc) sB.one =
        if r0 ∈ L then b else sB.one := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
      by_cases heq : r = r0
      · subst heq
        simp [hnd.1, sB.mul_one]
      · have hne : r0 ≠ r := fun h => heq h.symm
        simp [heq, hne, sB.one_mul]
  unfold prodFin
  rw [hgen (List.finRange g) (List.nodup_finRange g)]
  simp [List.mem_finRange]

private theorem genusAb_isAbelianization (g n : Nat) (hg : 1 ≤ g) (hn : 2 ≤ n) (closed : Bool) :
    IsAbelianization (genusAbHom g n closed) := by
  refine ⟨z2gCrossZ2_comm g, fun B sB hB φ => ?_⟩
  let g0 : B := φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨0, by omega⟩)))
  let a0 : Fin g → B := fun r =>
    φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨0, by omega⟩ r)))
  let b0 : Fin g → B := fun r =>
    φ.toFun (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨0, by omega⟩ r)))
  have hg0_sq : sB.mul g0 g0 = sB.one := by
    let r0 : Fin g := ⟨0, hg⟩
    have hab := congrArg φ.toFun
      (Quot.sound (DiagRel.inter_ab (g := g) (n := n) (closed := closed) (by omega) r0))
    have h1 : sB.mul (sB.mul (sB.mul (sB.inv g0) (a0 r0)) (sB.inv g0)) (b0 r0) =
        sB.mul (sB.mul (sB.mul (b0 r0) (sB.inv g0)) (a0 r0)) g0 := by
      change φ.toFun ((diagGroup g n closed).mul
        ((diagGroup g n closed).mul
          ((diagGroup g n closed).mul
            ((diagGroup g n closed).inv (Quot.mk _ (pos (DiagGen.cross ⟨0, by omega⟩))))
            (Quot.mk _ (pos (DiagGen.handleA ⟨0, by omega⟩ r0))))
          ((diagGroup g n closed).inv (Quot.mk _ (pos (DiagGen.cross ⟨0, by omega⟩)))))
        (Quot.mk _ (pos (DiagGen.handleB ⟨0, by omega⟩ r0)))) =
        φ.toFun ((diagGroup g n closed).mul
          ((diagGroup g n closed).mul
            ((diagGroup g n closed).mul
              (Quot.mk _ (pos (DiagGen.handleB ⟨0, by omega⟩ r0)))
              ((diagGroup g n closed).inv (Quot.mk _ (pos (DiagGen.cross ⟨0, by omega⟩)))))
            (Quot.mk _ (pos (DiagGen.handleA ⟨0, by omega⟩ r0))))
          (Quot.mk _ (pos (DiagGen.cross ⟨0, by omega⟩)))) at hab
      rw [φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul,
          hom_map_inv φ] at hab
      exact hab
    have h2 : sB.mul (sB.mul (a0 r0) (b0 r0)) (sB.mul (sB.inv g0) (sB.inv g0)) =
        sB.mul (sB.mul (a0 r0) (b0 r0)) (sB.mul (sB.inv g0) g0) := by
      calc sB.mul (sB.mul (a0 r0) (b0 r0)) (sB.mul (sB.inv g0) (sB.inv g0))
          = sB.mul (a0 r0) (sB.mul (b0 r0) (sB.mul (sB.inv g0) (sB.inv g0))) :=
              sB.mul_assoc _ _ _
        _ = sB.mul (a0 r0) (sB.mul (sB.mul (sB.inv g0) (sB.inv g0)) (b0 r0)) := by
              rw [hB (b0 r0)]
        _ = sB.mul (sB.mul (a0 r0) (sB.mul (sB.inv g0) (sB.inv g0))) (b0 r0) :=
              (sB.mul_assoc _ _ _).symm
        _ = sB.mul (sB.mul (sB.mul (a0 r0) (sB.inv g0)) (sB.inv g0)) (b0 r0) := by
              rw [← sB.mul_assoc (a0 r0)]
        _ = sB.mul (sB.mul (sB.mul (sB.inv g0) (a0 r0)) (sB.inv g0)) (b0 r0) := by
              rw [hB (a0 r0) (sB.inv g0)]
        _ = sB.mul (sB.mul (sB.mul (b0 r0) (sB.inv g0)) (a0 r0)) g0 := h1
        _ = sB.mul (sB.mul (a0 r0) (b0 r0)) (sB.mul (sB.inv g0) g0) := by
              rw [sB.mul_assoc (b0 r0), hB (sB.inv g0) (a0 r0), ← sB.mul_assoc (b0 r0),
                  hB (b0 r0) (a0 r0), sB.mul_assoc]
    have h3 : sB.mul (sB.inv g0) (sB.inv g0) = sB.one := by
      have h := mul_left_cancel sB h2
      rw [sB.inv_mul_cancel] at h
      exact h
    have h4 := congrArg (fun x => sB.mul (sB.mul g0 g0) x) h3
    rw [sB.mul_one, sB.mul_assoc g0 g0, ← sB.mul_assoc g0 (sB.inv g0),
        sB.mul_inv_cancel, sB.one_mul, sB.mul_inv_cancel] at h4
    exact h4.symm
  let ψFun : (Fin g → Int × Int) × Bool → B := fun p =>
    sB.mul (prodFin sB (fun r => sB.mul (zpow sB (a0 r) (p.1 r).1) (zpow sB (b0 r) (p.1 r).2)))
      (if p.2 then g0 else sB.one)
  let ψ : GroupHom (z2gCrossZ2Group g) sB :=
    { toFun := ψFun
      map_mul := fun x y => by
        dsimp only [ψFun, z2gCrossZ2Group]
        have hbool : (if xor x.2 y.2 then g0 else sB.one) =
            sB.mul (if x.2 then g0 else sB.one) (if y.2 then g0 else sB.one) := by
          cases x.2 <;> cases y.2 <;> simp [sB.one_mul, sB.mul_one, hg0_sq]
        rw [hbool]
        have hprod : prodFin sB (fun r =>
            sB.mul (zpow sB (a0 r) ((x.1 r).1 + (y.1 r).1))
              (zpow sB (b0 r) ((x.1 r).2 + (y.1 r).2))) =
            sB.mul
              (prodFin sB (fun r => sB.mul (zpow sB (a0 r) (x.1 r).1) (zpow sB (b0 r) (x.1 r).2)))
              (prodFin sB (fun r => sB.mul (zpow sB (a0 r) (y.1 r).1) (zpow sB (b0 r) (y.1 r).2))) := by
          rw [← prodFin_mul hB]
          congr 1
          funext r
          rw [zpow_add, zpow_add, sB.mul_assoc, ← sB.mul_assoc (zpow sB (a0 r) (y.1 r).1),
              hB (zpow sB (a0 r) (y.1 r).1), sB.mul_assoc, ← sB.mul_assoc]
        rw [hprod, sB.mul_assoc, ← sB.mul_assoc _ (if x.2 then g0 else sB.one),
            hB _ (if x.2 then g0 else sB.one), sB.mul_assoc, ← sB.mul_assoc] }
  have hcomm : ∀ x : DiagQuot g n closed, ψ.toFun ((genusAbHom g n closed).toFun x) = φ.toFun x := by
    intro x
    induction x using Quot.ind with | _ w =>
    rw [← diag_evalWord_mk w, evalWord_hom (genusAbHom g n closed), evalWord_hom φ, evalWord_hom ψ]
    congr 1
    funext gen
    cases gen with
    | cross i =>
      have h1 : prodFin sB (fun r => sB.mul (zpow sB (a0 r) 0) (zpow sB (b0 r) 0)) = sB.one := by
        have : (fun r => sB.mul (zpow sB (a0 r) 0) (zpow sB (b0 r) 0)) = fun _ => sB.one := by
          funext r; exact sB.one_mul sB.one
        rw [this]
        unfold prodFin
        induction (List.finRange g) with
        | nil => rfl
        | cons _ _ ih =>
          rw [List.foldr_cons, ih, sB.one_mul]
      have hgen : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.cross i))) =
          (fun _ => (0, 0), true) := (z2gCrossZ2Group g).mul_one _
      rw [hgen]
      change sB.mul (prodFin sB (fun r => sB.mul (zpow sB (a0 r) 0) (zpow sB (b0 r) 0))) g0 = _
      rw [h1, sB.one_mul]
      exact (abelian_cross_eq hB φ (by omega) i).symm
    | handleA k r =>
      have hgen : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.handleA k r))) =
          (fun r' => if r' = r then (1, 0) else (0, 0), false) := (z2gCrossZ2Group g).mul_one _
      rw [hgen]
      change sB.mul (prodFin sB (fun r' => sB.mul
        (zpow sB (a0 r') (if r' = r then (1, 0) else (0, 0)).1)
        (zpow sB (b0 r') (if r' = r then (1, 0) else (0, 0)).2))) sB.one = _
      have hsimp : (fun r' => sB.mul
          (zpow sB (a0 r') (if r' = r then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))).1)
          (zpow sB (b0 r') (if r' = r then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))).2)) =
          fun r' => if r' = r then a0 r else sB.one := by
        funext r'
        by_cases heq : r' = r
        · subst heq
          simp only [↓reduceIte]
          rw [zpow_one, zpow_zero, sB.mul_one]
        · simp only [heq, ↓reduceIte]
          rw [zpow_zero, zpow_zero, sB.one_mul]
      rw [sB.mul_one]
      have hpf : prodFin sB (fun r' => sB.mul
          (zpow sB (a0 r') (if r' = r then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))).1)
          (zpow sB (b0 r') (if r' = r then ((1 : Int), (0 : Int)) else ((0 : Int), (0 : Int))).2)) =
          prodFin sB (fun r' => if r' = r then a0 r else sB.one) :=
        congrArg (prodFin sB) hsimp
      exact hpf.trans ((prodFin_single r (a0 r)).trans ((abelian_handle_eq hB φ (by omega) r).1 k).symm)
    | handleB k r =>
      have hgen : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.handleB k r))) =
          (fun r' => if r' = r then (0, 1) else (0, 0), false) := (z2gCrossZ2Group g).mul_one _
      rw [hgen]
      change sB.mul (prodFin sB (fun r' => sB.mul
        (zpow sB (a0 r') (if r' = r then (0, 1) else (0, 0)).1)
        (zpow sB (b0 r') (if r' = r then (0, 1) else (0, 0)).2))) sB.one = _
      have hsimp : (fun r' => sB.mul
          (zpow sB (a0 r') (if r' = r then ((0 : Int), (1 : Int)) else ((0 : Int), (0 : Int))).1)
          (zpow sB (b0 r') (if r' = r then ((0 : Int), (1 : Int)) else ((0 : Int), (0 : Int))).2)) =
          fun r' => if r' = r then b0 r else sB.one := by
        funext r'
        by_cases heq : r' = r
        · subst heq
          simp only [↓reduceIte]
          rw [zpow_zero, zpow_one, sB.one_mul]
        · simp only [heq, ↓reduceIte]
          rw [zpow_zero, zpow_zero, sB.one_mul]
      rw [sB.mul_one]
      have hpf : prodFin sB (fun r' => sB.mul
          (zpow sB (a0 r') (if r' = r then ((0 : Int), (1 : Int)) else ((0 : Int), (0 : Int))).1)
          (zpow sB (b0 r') (if r' = r then ((0 : Int), (1 : Int)) else ((0 : Int), (0 : Int))).2)) =
          prodFin sB (fun r' => if r' = r then b0 r else sB.one) :=
        congrArg (prodFin sB) hsimp
      exact hpf.trans ((prodFin_single r (b0 r)).trans ((abelian_handle_eq hB φ (by omega) r).2 k).symm)
  refine ⟨ψ, hcomm, fun ψ' hψ' => ?_⟩
  apply hom_ext
  intro p
  let A := z2gCrossZ2Group g
  have hgen_s0 : ψ'.toFun (fun _ => (0, 0), true) = g0 := by
    have h := hψ' (Quot.mk (DiagRel g n closed) (pos (DiagGen.cross ⟨0, by omega⟩)))
    have hval : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.cross ⟨0, by omega⟩))) =
        (fun _ => (0, 0), true) := A.mul_one _
    rw [hval] at h
    exact h
  have hgen_a : ∀ r : Fin g, ψ'.toFun (fun r' => if r' = r then (1, 0) else (0, 0), false) = a0 r := by
    intro r
    have h := hψ' (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleA ⟨0, by omega⟩ r)))
    have hval : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.handleA ⟨0, by omega⟩ r))) =
        (fun r' => if r' = r then (1, 0) else (0, 0), false) := A.mul_one _
    rw [hval] at h
    exact h
  have hgen_b : ∀ r : Fin g, ψ'.toFun (fun r' => if r' = r then (0, 1) else (0, 0), false) = b0 r := by
    intro r
    have h := hψ' (Quot.mk (DiagRel g n closed) (pos (DiagGen.handleB ⟨0, by omega⟩ r)))
    have hval : (genusAbHom g n closed).toFun (Quot.mk _ (pos (DiagGen.handleB ⟨0, by omega⟩ r))) =
        (fun r' => if r' = r then (0, 1) else (0, 0), false) := A.mul_one _
    rw [hval] at h
    exact h
  have hdecomp : p = A.mul
      (prodFin A (fun r => A.mul
        (zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) (p.1 r).1)
        (zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) (p.1 r).2)))
      (if p.2 then (fun _ => (0, 0), true) else A.one) := by
    have hza : ∀ (r : Fin g) (z : Int),
        zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) z =
        (fun r' => if r' = r then (z, 0) else (0, 0), false) := by
      have hna : ∀ (r : Fin g) (m : Nat),
          npow A (fun r' => if r' = r then (1, 0) else (0, 0), false) m =
          (fun r' => if r' = r then ((m : Int), 0) else (0, 0), false) := by
        intro r m
        induction m with
        | zero =>
          simp only [npow, A, z2gCrossZ2Group, Prod.mk.injEq, and_true]
          funext r'; split <;> rfl
        | succ m ih =>
          rw [npow, ih]
          simp only [A, z2gCrossZ2Group, Prod.mk.injEq, Bool.false_xor, and_true]
          funext r'; split <;> simp [Int.natCast_succ]
      intro r z
      cases z with
      | ofNat m => exact hna r m
      | negSucc m =>
        change A.inv (npow A _ (m + 1)) = _
        rw [hna r (m + 1)]
        apply Prod.ext
        · funext r'
          simp only [A, z2gCrossZ2Group]
          split
          · apply Prod.ext <;> simp; omega
          · rfl
        · rfl
    have hzb : ∀ (r : Fin g) (z : Int),
        zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) z =
        (fun r' => if r' = r then (0, z) else (0, 0), false) := by
      have hnb : ∀ (r : Fin g) (m : Nat),
          npow A (fun r' => if r' = r then (0, 1) else (0, 0), false) m =
          (fun r' => if r' = r then (0, (m : Int)) else (0, 0), false) := by
        intro r m
        induction m with
        | zero =>
          simp only [npow, A, z2gCrossZ2Group, Prod.mk.injEq, and_true]
          funext r'; split <;> rfl
        | succ m ih =>
          rw [npow, ih]
          simp only [A, z2gCrossZ2Group, Prod.mk.injEq, Bool.false_xor, and_true]
          funext r'; split <;> simp [Int.natCast_succ]
      intro r z
      cases z with
      | ofNat m => exact hnb r m
      | negSucc m =>
        change A.inv (npow A _ (m + 1)) = _
        rw [hnb r (m + 1)]
        apply Prod.ext
        · funext r'
          simp only [A, z2gCrossZ2Group]
          split
          · apply Prod.ext <;> simp; omega
          · rfl
        · rfl
    have hfold : ∀ (L : List (Fin g)), L.Nodup →
        L.foldr (fun r acc => A.mul
          (A.mul (zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) (p.1 r).1)
            (zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) (p.1 r).2)) acc) A.one =
        (fun r' => if r' ∈ L then p.1 r' else (0, 0), false) := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldr_cons, ih hnd.2, hza, hzb]
        apply Prod.ext
        · funext r'
          simp only [A, z2gCrossZ2Group, List.mem_cons]
          by_cases heq : r' = r
          · subst heq; simp [hnd.1]
          · by_cases hmem : r' ∈ rs <;> simp [heq, hmem]
        · rfl
    unfold prodFin
    rw [hfold (List.finRange g) (List.nodup_finRange g)]
    cases p with
    | mk v b =>
      cases b <;>
      · apply Prod.ext
        · funext r'
          apply Prod.ext <;> simp [A, z2gCrossZ2Group, List.mem_finRange]
        · rfl
  have hhom_prodFin : ∀ (f : Fin g → (Fin g → Int × Int) × Bool),
      ψ'.toFun (prodFin A f) = prodFin sB (fun r => ψ'.toFun (f r)) := by
    intro f
    unfold prodFin
    induction (List.finRange g) with
    | nil => exact hom_map_one ψ'
    | cons r rs ih =>
      change ψ'.toFun (A.mul (f r) _) = sB.mul (ψ'.toFun (f r)) _
      rw [ψ'.map_mul, ih]
  have h1 : prodFin sB (fun r => ψ'.toFun (A.mul
      (zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) (p.1 r).1)
      (zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) (p.1 r).2))) =
      prodFin sB (fun r => sB.mul (zpow sB (a0 r) (p.1 r).1) (zpow sB (b0 r) (p.1 r).2)) := by
    congr 1
    funext r
    rw [ψ'.map_mul, hom_map_zpow ψ', hom_map_zpow ψ', hgen_a r, hgen_b r]
  have h2 : ψ'.toFun (if p.2 then (fun _ => (0, 0), true) else A.one) =
      if p.2 then g0 else sB.one := by
    cases p.2
    · exact hom_map_one ψ'
    · exact hgen_s0
  calc ψ'.toFun p
      = ψ'.toFun (A.mul
          (prodFin A (fun r => A.mul
            (zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) (p.1 r).1)
            (zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) (p.1 r).2)))
          (if p.2 then (fun _ => (0, 0), true) else A.one)) := congrArg ψ'.toFun hdecomp
    _ = sB.mul (prodFin sB (fun r => ψ'.toFun (A.mul
          (zpow A (fun r' => if r' = r then (1, 0) else (0, 0), false) (p.1 r).1)
          (zpow A (fun r' => if r' = r then (0, 1) else (0, 0), false) (p.1 r).2))))
          (ψ'.toFun (if p.2 then (fun _ => (0, 0), true) else A.one)) := by
            rw [ψ'.map_mul, hhom_prodFin]
    _ = ψ.toFun p := by rw [h1, h2]

/-! ### Section 6: Part 4 — Non-Commutativity & R3 Witness (`n = 3`) -/

private theorem noncomm_and_r3_witness (g : Nat) (closed : Bool) :
    let s0 : DiagGen g 3 := DiagGen.cross ⟨0, by decide⟩
    let s1 : DiagGen g 3 := DiagGen.cross ⟨1, by decide⟩
    Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1) ≠
      Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0) ∧
    Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1 ++ pos s0) =
      Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0 ++ pos s1) := by
  intro s0 s1
  refine ⟨?_, Quot.sound (DiagRel.r3 0 (by decide))⟩
  intro heq
  have h := congrArg (fun x => ((diagToWreathHom g 3 closed).toFun x).perm.toFun ⟨0, by decide⟩) heq
  have hl : ((diagToWreathHom g 3 closed).toFun
      (Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1))).perm.toFun ⟨0, by decide⟩ =
      ⟨1, by decide⟩ := rfl
  have hr : ((diagToWreathHom g 3 closed).toFun
      (Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0))).perm.toFun ⟨0, by decide⟩ =
      ⟨2, by decide⟩ := rfl
  rw [hl, hr] at h
  exact absurd (congrArg Fin.val h) (by decide)

/-! ### Section 7: Assembly of `OMA.solution` -/

private theorem main_proof :
    (∀ (g n : Nat) (hn : 0 < n) (closed : Bool),
      ∃ (GB : SimpleGroup (BellQuot g n closed)) (GD : SimpleGroup (DiagQuot g n closed)),
        IsBellGroupStruct g n closed GB ∧
        IsDiagGroupStruct g n closed GD ∧
        (∃ iso : GroupIso GB GD,
          ∀ w : List (Signed (BellGen g n)),
            iso.toHom.toFun (Quot.mk (BellRel g n closed) w) =
              Quot.mk (DiagRel g n closed) (bellToDiagWord hn w)) ∧
        (∃ φ : GroupHom GD (wreathGroup g n),
          ∀ y : WreathElem g n, ∃ x : DiagQuot g n closed, φ.toFun x = y)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (GD : SimpleGroup (DiagQuot 0 n false)), IsDiagGroupStruct 0 n false GD ∧
        (∃ ab : GroupHom GD intGroup, IsAbelianization ab) ∧
        (∀ k : Nat, 0 < k →
          Quot.mk (DiagRel 0 n false)
            (List.replicate k (true, DiagGen.cross (g := 0) (n := n) ⟨0, by omega⟩)) ≠
          Quot.mk (DiagRel 0 n false) [])) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      ∃ (GD : SimpleGroup (DiagQuot 0 n true)), IsDiagGroupStruct 0 n true GD ∧
        (∃ ab : GroupHom GD (zmodGroup (2 * (n - 1)) (by omega)), IsAbelianization ab)) ∧
    (Quot.mk (DiagRel 0 2 true)
        (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩) ++
          pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) =
      Quot.mk (DiagRel 0 2 true) [] ∧
     Quot.mk (DiagRel 0 2 true) (pos (DiagGen.cross (g := 0) (n := 2) ⟨0, by decide⟩)) ≠
      Quot.mk (DiagRel 0 2 true) []) ∧
    (∀ (g n : Nat), 1 ≤ g → 2 ≤ n → ∀ (closed : Bool),
      ∃ (GD : SimpleGroup (DiagQuot g n closed)), IsDiagGroupStruct g n closed GD ∧
        (∃ ab : GroupHom GD (z2gCrossZ2Group g), IsAbelianization ab)) ∧
    (∀ (g : Nat) (closed : Bool),
      let s0 : DiagGen g 3 := DiagGen.cross ⟨0, by decide⟩
      let s1 : DiagGen g 3 := DiagGen.cross ⟨1, by decide⟩
      Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1) ≠
        Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0) ∧
      Quot.mk (DiagRel g 3 closed) (pos s0 ++ pos s1 ++ pos s0) =
        Quot.mk (DiagRel g 3 closed) (pos s1 ++ pos s0 ++ pos s1)) :=
  ⟨fun g n hn closed =>
    ⟨bellGroup g n closed, diagGroup g n closed,
      isBellGroupStruct_bellGroup g n closed,
      isDiagGroupStruct_diagGroup g n closed,
      ⟨bellToDiagIso hn closed, fun _ => rfl⟩,
      ⟨diagToWreathHom g n closed, diagToWreath_surjective g n closed⟩⟩,
   fun n hn =>
    ⟨diagGroup 0 n false, isDiagGroupStruct_diagGroup 0 n false,
      ⟨diskAbHom n, diskAb_isAbelianization n hn⟩,
      disk_r1_obstruction n hn⟩,
   fun n hn =>
    ⟨diagGroup 0 n true, isDiagGroupStruct_diagGroup 0 n true,
      ⟨sphereAbHom n hn, sphereAb_isAbelianization n hn⟩⟩,
   sphere_n2_witness,
   fun g n hg hn closed =>
    ⟨diagGroup g n closed, isDiagGroupStruct_diagGroup g n closed,
      ⟨genusAbHom g n closed, genusAb_isAbelianization g n hg hn closed⟩⟩,
   noncomm_and_r3_witness⟩

end OMA.P_mo_257225

theorem OMA.solution : type_of% @OMA.S_mo_257225.main :=
  OMA.P_mo_257225.main_proof
