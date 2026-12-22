import OMAReductions.R_oeis_a383586_R1_H2_R1

/-!
# Proof of `oeis-a383586.R1.H2.R1.H1`: Tail non-emptiability for pouring diameters `d = 3, 5, 6`

For every `S > 39` (`d = 3`), `S > 204` (`d = 5`), and `S > 472` (`d = 6`), we prove
`¬ hasDiameter S d` by exhibiting a 4-vessel state of total sum `S` that cannot be emptied
within `d` pouring moves (`¬ canEmptyWithin d a`, hence `¬ diameterAtMost S d`).

Our certificate combines two kernel-verified, pure-`rfl` engines:
1. A symbolic linear-form non-emptiability checker `symSafe` that tracks exact `ℤ`-linear
   expressions `k * S + c` across all legal pouring sequences down to depth `2` (closed by an
   exact `canEmptyWithin 2` criterion `checkCan2Sym`), collecting the finite exception set of
   sums `S` into a balanced BST `BST`. Intersecting a small cover of symbolic triples
   `(x, y, z, S - (x + y + z))` settles all `S ≥ S_min` except a tiny finite set of sums.
2. A branching-factor-6 concrete checker `canEmptyFast` (also terminating at depth `2`) that
   certifies one explicit 4-vessel witness for each remaining sum in the intersection.
-/

namespace OMA.Proof_oeis_a383586_R1_H2_R1_H1

open OMA.S_oeis_a383586
open OMA.R_oeis_a383586_R1
open OMA.PouringTail

private inductive BST where
  | leaf : BST
  | node : ℕ → BST → BST → BST

private abbrev L : BST := .leaf
private abbrev N (v : ℕ) (l r : BST) : BST := .node v l r
private abbrev B (v : ℕ) : BST := .node v .leaf .leaf

private def BST.mem (x : ℕ) : BST → Bool
  | .leaf => false
  | .node v l r =>
    if Nat.beq x v then true
    else if Nat.blt x v then l.mem x
    else r.mem x

private def BST.all (p : ℕ → Bool) : BST → Bool
  | .leaf => true
  | .node v l r => p v && l.all p && r.all p

private lemma BST.all_sound {p : ℕ → Bool} {t : BST} (h : t.all p = true) :
    ∀ x, t.mem x = true → p x = true := by
  induction t with
  | leaf => intro x hx; cases hx
  | node v l r ihl ihr =>
    simp only [BST.all, Bool.and_eq_true] at h
    intro x hx
    simp only [BST.mem] at hx
    split_ifs at hx with h1 h2
    · rw [Nat.beq_eq] at h1; subst h1; exact h.1.1
    · exact ihl h.1.2 x hx
    · exact ihr h.2 x hx

/-! ## Concrete depth-2 and fast branching-factor-6 checker -/

private def can2Pair (x y u v : ℕ) : Bool :=
  let dx := Nat.add x x
  let dy := Nat.sub y x
  Nat.beq dx dy || Nat.beq dx u || Nat.beq dx v || Nat.beq dy u || Nat.beq dy v

private def can2Raw (a b c d : ℕ) : Bool :=
  Nat.beq a 0 || Nat.beq b 0 || Nat.beq c 0 || Nat.beq d 0 ||
  Nat.beq a b || Nat.beq a c || Nat.beq a d || Nat.beq b c || Nat.beq b d || Nat.beq c d ||
  (if Nat.ble a b then can2Pair a b c d else can2Pair b a c d) ||
  (if Nat.ble a c then can2Pair a c b d else can2Pair c a b d) ||
  (if Nat.ble a d then can2Pair a d b c else can2Pair d a b c) ||
  (if Nat.ble b c then can2Pair b c a d else can2Pair c b a d) ||
  (if Nat.ble b d then can2Pair b d a c else can2Pair d b a c) ||
  (if Nat.ble c d then can2Pair c d a b else can2Pair d c a b)

private def canEmptyFast : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => can2Raw a b c d
  | k + 1, a, b, c, d =>
    Nat.beq a 0 || Nat.beq b 0 || Nat.beq c 0 || Nat.beq d 0 ||
    (if Nat.ble a b then canEmptyFast k (Nat.add a a) (Nat.sub b a) c d
     else canEmptyFast k (Nat.sub a b) (Nat.add b b) c d) ||
    (if Nat.ble a c then canEmptyFast k (Nat.add a a) b (Nat.sub c a) d
     else canEmptyFast k (Nat.sub a c) b (Nat.add c c) d) ||
    (if Nat.ble a d then canEmptyFast k (Nat.add a a) b c (Nat.sub d a)
     else canEmptyFast k (Nat.sub a d) b c (Nat.add d d)) ||
    (if Nat.ble b c then canEmptyFast k a (Nat.add b b) (Nat.sub c b) d
     else canEmptyFast k a (Nat.sub b c) (Nat.add c c) d) ||
    (if Nat.ble b d then canEmptyFast k a (Nat.add b b) c (Nat.sub d b)
     else canEmptyFast k a (Nat.sub b d) c (Nat.add d d)) ||
    (if Nat.ble c d then canEmptyFast k a b (Nat.add c c) (Nat.sub d c)
     else canEmptyFast k a b (Nat.sub c d) (Nat.add d d))

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h hab; subst hab; simp at h
  · intro h; cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp hb) h

private lemma nadd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nsub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

private lemma can2Raw_sound {a b c d : ℕ} (h : can2Raw a b c d = false) :
    ¬ canEmptyWithin 2 ![a, b, c, d] := by
  simp only [can2Raw, Bool.or_eq_false_iff, nat_beq_false_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, hc0⟩, hd0⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩,
    hp01⟩, hp02⟩, hp03⟩, hp12⟩, hp13⟩, hp23⟩
  rintro (⟨k, hk⟩ | ⟨st, ⟨i, j, hij, hle, rfl⟩, h1⟩)
  · fin_cases k <;> simp at hk <;> contradiction
  · have perm1 : ∀ (x0 x1 x2 x3 : ℕ), canEmptyWithin 1 ![x0, x1, x2, x3] →
        (x0 = 0 ∨ x1 = 0 ∨ x2 = 0 ∨ x3 = 0 ∨
         x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x1 = x2 ∨ x1 = x3 ∨ x2 = x3) := by
      intro x0 x1 x2 x3 hce
      rw [← one_bool_iff] at hce
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Bool.or_eq_true, beq_iff_eq] at hce
      tauto
    have h1' := perm1 _ _ _ _ (by
      have heq : Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j
          (![a, b, c, d] j - ![a, b, c, d] i) =
          ![Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j (![a, b, c, d] j - ![a, b, c, d] i) 0,
            Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j (![a, b, c, d] j - ![a, b, c, d] i) 1,
            Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j (![a, b, c, d] j - ![a, b, c, d] i) 2,
            Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j (![a, b, c, d] j - ![a, b, c, d] i) 3] := by
        ext k; fin_cases k <;> rfl
      rwa [← heq])
    fin_cases i <;> fin_cases j <;> simp at hij hle h1'
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp01
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp01; omega
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp02
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp02; omega
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp03
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp03; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp01
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp01; omega
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp12
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp12; omega
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp13
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp13; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp02
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp02; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp12
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp12; omega
    · rw [if_pos (Nat.ble_eq.mpr hle)] at hp23
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp23; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp03
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp03; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp13
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp13; omega
    · rw [if_neg (by rw [Nat.ble_eq]; omega)] at hp23
      simp only [can2Pair, nadd_eq, nsub_eq, Bool.or_eq_false_iff, nat_beq_false_iff] at hp23; omega

private lemma canEmptyFast_sound (k : ℕ) :
    ∀ a b c d : ℕ, canEmptyFast k a b c d = false → ¬ canEmptyWithin (k + 2) ![a, b, c, d] := by
  induction k with
  | zero => exact fun a b c d h => can2Raw_sound h
  | succ k ih =>
    intro a b c d h
    simp only [canEmptyFast, Bool.or_eq_false_iff, nat_beq_false_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, hb0⟩, hc0⟩, hd0⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
    rintro (⟨r, hr⟩ | ⟨st, ⟨i, j, hij, hle, rfl⟩, hnext⟩)
    · fin_cases r <;> simp at hr <;> contradiction
    · have hst : ∀ (x0 x1 x2 x3 : ℕ),
          Function.update (Function.update ![a, b, c, d] i (2 * ![a, b, c, d] i)) j
            (![a, b, c, d] j - ![a, b, c, d] i) = ![x0, x1, x2, x3] →
          canEmptyFast k x0 x1 x2 x3 = false → False := by
        intro x0 x1 x2 x3 heq hfc
        rw [heq] at hnext
        exact ih x0 x1 x2 x3 hfc hnext
      have hdbl (n : ℕ) : 2 * n = Nat.add n n := by rw [nadd_eq]; omega
      fin_cases i <;> fin_cases j <;> simp at hij hle
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h01
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h01
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h02
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h02
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h03
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h03
      · by_cases hab : a = b
        · rw [if_pos (Nat.ble_eq.mpr (by omega : a ≤ b))] at h01; subst hab; simp at h01
          exact ih (Nat.add a a) 0 c d h01 (by cases k <;> exact Or.inl ⟨1, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h01
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h01
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h12
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h12
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h13
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h13
      · by_cases hac : a = c
        · rw [if_pos (Nat.ble_eq.mpr (by omega : a ≤ c))] at h02; subst hac; simp at h02
          exact ih (Nat.add a a) b 0 d h02 (by cases k <;> exact Or.inl ⟨2, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h02
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h02
      · by_cases hbc : b = c
        · rw [if_pos (Nat.ble_eq.mpr (by omega : b ≤ c))] at h12; subst hbc; simp at h12
          exact ih a (Nat.add b b) 0 d h12 (by cases k <;> exact Or.inl ⟨2, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h12
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h12
      · rw [if_pos (Nat.ble_eq.mpr hle)] at h23
        exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h23
      · by_cases had : a = d
        · rw [if_pos (Nat.ble_eq.mpr (by omega : a ≤ d))] at h03; subst had; simp at h03
          exact ih (Nat.add a a) b c 0 h03 (by cases k <;> exact Or.inl ⟨3, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h03
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h03
      · by_cases hbd : b = d
        · rw [if_pos (Nat.ble_eq.mpr (by omega : b ≤ d))] at h13; subst hbd; simp at h13
          exact ih a (Nat.add b b) c 0 h13 (by cases k <;> exact Or.inl ⟨3, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h13
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h13
      · by_cases hcd : c = d
        · rw [if_pos (Nat.ble_eq.mpr (by omega : c ≤ d))] at h23; subst hcd; simp at h23
          exact ih a b (Nat.add c c) 0 h23 (by cases k <;> exact Or.inl ⟨3, rfl⟩)
        · rw [if_neg (by rw [Nat.ble_eq]; omega)] at h23
          exact hst _ _ _ _ (by ext r; fin_cases r <;> simp [hdbl]) h23

private lemma not_diam_of_concrete {k S a b c d : ℕ}
    (hsum : a + b + c + d = S) (hfc : canEmptyFast k a b c d = false) :
    ¬ diameterAtMost S (k + 2) := by
  intro hall
  exact canEmptyFast_sound k a b c d hfc (hall ![a, b, c, d] (by rw [total_eq]; simpa using hsum))

/-! ## Zero-typeclass symbolic linear-form non-emptiability checker -/

private abbrev Lin := ℤ × ℤ

private def evalLin (S : ℕ) (f : Lin) : ℤ := f.1 * (S : ℤ) + f.2

private def inRange (S : ℕ) (lo : ℤ) (hi : Option ℤ) : Prop :=
  lo ≤ (S : ℤ) ∧ match hi with | none => True | some h => (S : ℤ) ≤ h

private def zge0 : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

private def zeq0 : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

private def zle (a b : ℤ) : Bool := zge0 (Int.sub b a)
private def zlt (a b : ℤ) : Bool := zge0 (Int.sub b (Int.add a 1))
private def zmin (a b : ℤ) : ℤ := if zle a b then a else b
private def zmax (a b : ℤ) : ℤ := if zle a b then b else a

private lemma zge0_eq (z : ℤ) : zge0 z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [zge0]
  | negSucc n =>
    simp only [zge0, Bool.false_eq_true, false_iff, not_le]
    exact Int.negSucc_lt_zero n

private lemma zeq0_eq (z : ℤ) : zeq0 z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m =>
      have h : zeq0 (Int.ofNat (m + 1)) = false := rfl
      rw [h]
      constructor
      · intro hf; cases hf
      · intro h0; change ((m + 1 : ℕ) : ℤ) = 0 at h0; omega
  | negSucc n =>
    have h : zeq0 (Int.negSucc n) = false := rfl
    rw [h]
    constructor
    · intro hf; cases hf
    · intro h0; omega

private lemma zle_eq (a b : ℤ) : zle a b = true ↔ a ≤ b := by
  simp only [zle, zge0_eq]; change 0 ≤ b - a ↔ a ≤ b; omega

private lemma zlt_eq (a b : ℤ) : zlt a b = true ↔ a < b := by
  simp only [zlt, zge0_eq]; change 0 ≤ b - (a + 1) ↔ a < b; omega

private lemma zmin_eq (a b : ℤ) : zmin a b = min a b := by
  unfold zmin
  by_cases h : a ≤ b
  · rw [if_pos ((zle_eq a b).mpr h), min_eq_left h]
  · rw [if_neg (by rw [zle_eq]; exact h), min_eq_right (le_of_not_ge h)]

private lemma zmax_eq (a b : ℤ) : zmax a b = max a b := by
  unfold zmax
  by_cases h : a ≤ b
  · rw [if_pos ((zle_eq a b).mpr h), max_eq_right h]
  · rw [if_neg (by rw [zle_eq]; exact h), max_eq_left (le_of_not_ge h)]

private def refineRange (dk dc lo : ℤ) (hi : Option ℤ) : Option (ℤ × Option ℤ) :=
  match dk with
  | .ofNat 0 => if zle dc 0 then some (lo, hi) else none
  | .ofNat 1 =>
    let ub := Int.neg dc
    let hi2 := match hi with | none => ub | some h => zmin h ub
    if zle lo hi2 then some (lo, some hi2) else none
  | .ofNat (n + 2) =>
    let ub := Int.ediv (Int.neg dc) (.ofNat (n + 2))
    let hi2 := match hi with | none => ub | some h => zmin h ub
    if zle lo hi2 then some (lo, some hi2) else none
  | .negSucc 0 =>
    let lo2 := zmax lo dc
    match hi with
    | none => some (lo2, none)
    | some h => if zle lo2 h then some (lo2, some h) else none
  | .negSucc (n + 1) =>
    let m : ℤ := .ofNat (n + 2)
    let lb := Int.ediv (Int.sub (Int.add dc m) 1) m
    let lo2 := zmax lo lb
    match hi with
    | none => some (lo2, none)
    | some h => if zle lo2 h then some (lo2, some h) else none

private lemma refineRange_sound {dk dc lo : ℤ} {hi : Option ℤ} {S : ℕ}
    (hr : inRange S lo hi) (hle : dk * (S : ℤ) + dc ≤ 0) :
    ∃ lo2 hi2, refineRange dk dc lo hi = some (lo2, hi2) ∧ inRange S lo2 hi2 := by
  unfold refineRange
  cases dk with
  | ofNat n =>
    cases n with
    | zero =>
      dsimp only
      have hdc : dc ≤ 0 := by
        change (0 : ℤ) * (S : ℤ) + dc ≤ 0 at hle; omega
      rw [if_pos ((zle_eq dc 0).mpr hdc)]
      exact ⟨lo, hi, rfl, hr⟩
    | succ n =>
      cases n with
      | zero =>
        dsimp only
        have hub : (S : ℤ) ≤ Int.neg dc := by
          change (1 : ℤ) * (S : ℤ) + dc ≤ 0 at hle
          change (S : ℤ) ≤ -dc; omega
        cases hi with
        | none =>
          dsimp only
          have hlo : lo ≤ Int.neg dc := le_trans hr.1 hub
          rw [if_pos ((zle_eq _ _).mpr hlo)]
          exact ⟨lo, some (Int.neg dc), rfl, hr.1, hub⟩
        | some h =>
          dsimp only
          have hmin : (S : ℤ) ≤ zmin h (Int.neg dc) := by rw [zmin_eq]; exact le_min hr.2 hub
          have hlo : lo ≤ zmin h (Int.neg dc) := le_trans hr.1 hmin
          rw [if_pos ((zle_eq _ _).mpr hlo)]
          exact ⟨lo, some (zmin h (Int.neg dc)), rfl, hr.1, hmin⟩
      | succ n =>
        dsimp only
        have hpos : (0 : ℤ) < Int.ofNat (n + 2) := by
          change (0 : ℤ) < ((n + 2 : ℕ) : ℤ); omega
        have hmul : Int.ofNat (n + 2) * (S : ℤ) ≤ Int.neg dc := by
          change ((n + 2 : ℕ) : ℤ) * (S : ℤ) + dc ≤ 0 at hle
          change ((n + 2 : ℕ) : ℤ) * (S : ℤ) ≤ -dc; linarith
        have hub : (S : ℤ) ≤ Int.ediv (Int.neg dc) (Int.ofNat (n + 2)) := by
          change (S : ℤ) ≤ Int.neg dc / Int.ofNat (n + 2)
          rw [Int.le_ediv_iff_mul_le hpos]; linarith
        cases hi with
        | none =>
          dsimp only
          have hlo : lo ≤ Int.ediv (Int.neg dc) (Int.ofNat (n + 2)) := le_trans hr.1 hub
          rw [if_pos ((zle_eq _ _).mpr hlo)]
          exact ⟨lo, some (Int.ediv (Int.neg dc) (Int.ofNat (n + 2))), rfl, hr.1, hub⟩
        | some h =>
          dsimp only
          have hmin : (S : ℤ) ≤ zmin h (Int.ediv (Int.neg dc) (Int.ofNat (n + 2))) := by
            rw [zmin_eq]; exact le_min hr.2 hub
          have hlo : lo ≤ zmin h (Int.ediv (Int.neg dc) (Int.ofNat (n + 2))) := le_trans hr.1 hmin
          rw [if_pos ((zle_eq _ _).mpr hlo)]
          exact ⟨lo, some (zmin h (Int.ediv (Int.neg dc) (Int.ofNat (n + 2)))), rfl, hr.1, hmin⟩
  | negSucc n =>
    cases n with
    | zero =>
      dsimp only
      have hlb : dc ≤ (S : ℤ) := by
        have h1 : Int.negSucc 0 = -1 := rfl
        rw [h1] at hle; linarith
      have hlo2 : zmax lo dc ≤ (S : ℤ) := by rw [zmax_eq]; exact max_le hr.1 hlb
      cases hi with
      | none => exact ⟨zmax lo dc, none, rfl, hlo2, trivial⟩
      | some h =>
        dsimp only
        have hle2 : zmax lo dc ≤ h := le_trans hlo2 hr.2
        rw [if_pos ((zle_eq _ _).mpr hle2)]
        exact ⟨zmax lo dc, some h, rfl, hlo2, hr.2⟩
    | succ n =>
      dsimp only
      set m : ℤ := Int.ofNat (n + 2)
      have hm : 0 < m := by dsimp [m]; omega
      have hmul : dc ≤ m * (S : ℤ) := by
        have h1 : Int.negSucc (n + 1) = -m := by dsimp [m]; omega
        rw [h1] at hle; linarith
      have hlb : Int.ediv (Int.sub (Int.add dc m) 1) m ≤ (S : ℤ) := by
        change (dc + m - 1) / m ≤ (S : ℤ)
        have hdm := Int.mul_ediv_add_emod (dc + m - 1) m
        have hmn := Int.emod_nonneg (dc + m - 1) (ne_of_gt hm)
        have h2 : m * ((dc + m - 1) / m) < m * ((S : ℤ) + 1) := by linarith
        have h3 : (dc + m - 1) / m < (S : ℤ) + 1 := lt_of_mul_lt_mul_left h2 (le_of_lt hm)
        omega
      have hlo2 : zmax lo (Int.ediv (Int.sub (Int.add dc m) 1) m) ≤ (S : ℤ) := by
        rw [zmax_eq]; exact max_le hr.1 hlb
      cases hi with
      | none => exact ⟨zmax lo (Int.ediv (Int.sub (Int.add dc m) 1) m), none, rfl, hlo2, trivial⟩
      | some h =>
        dsimp only
        have hle2 : zmax lo (Int.ediv (Int.sub (Int.add dc m) 1) m) ≤ h := le_trans hlo2 hr.2
        rw [if_pos ((zle_eq _ _).mpr hle2)]
        exact ⟨zmax lo (Int.ediv (Int.sub (Int.add dc m) 1) m), some h, rfl, hlo2, hr.2⟩

private def checkInSkip (skip : BST) (s lo : ℤ) (hi : Option ℤ) : Bool :=
  if zlt s lo then true
  else match hi with
    | some h => if zlt h s then true else skip.mem s.toNat
    | none => skip.mem s.toNat

private lemma checkInSkip_sound {skip : BST} {lo : ℤ} {hi : Option ℤ} {S : ℕ}
    (hc : checkInSkip skip (S : ℤ) lo hi = true)
    (hr : inRange S lo hi) (hskip : skip.mem S = false) : False := by
  unfold checkInSkip at hc
  have h1 : zlt (S : ℤ) lo = false := by
    cases hz : zlt (S : ℤ) lo with
    | false => rfl
    | true => exact absurd ((zlt_eq _ _).mp hz) (not_lt.mpr hr.1)
  rw [h1] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
  cases hi with
  | none =>
    simp only [Int.toNat_natCast] at hc
    rw [hskip] at hc; cases hc
  | some h =>
    dsimp only at hc
    have h2 : zlt h (S : ℤ) = false := by
      cases hz : zlt h (S : ℤ) with
      | false => rfl
      | true => exact absurd ((zlt_eq _ _).mp hz) (not_lt.mpr hr.2)
    rw [h2] at hc; simp only [Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast] at hc
    rw [hskip] at hc; cases hc

private def checkNzGeneral (skip : BST) (k c lo : ℤ) (hi : Option ℤ) : Bool :=
  let nc := Int.neg c
  if !zeq0 (Int.emod nc k) then true
  else checkInSkip skip (Int.ediv nc k) lo hi

private def checkNz (skip : BST) (k c lo : ℤ) (hi : Option ℤ) : Bool :=
  match k with
  | .ofNat 0 => !zeq0 c
  | .ofNat 1 => checkInSkip skip (Int.neg c) lo hi
  | .ofNat (_ + 2) => checkNzGeneral skip k c lo hi
  | .negSucc 0 => checkInSkip skip c lo hi
  | .negSucc (_ + 1) => checkNzGeneral skip k c lo hi

private lemma checkNzGeneral_sound {skip : BST} {k c lo : ℤ} {hi : Option ℤ} {S : ℕ}
    (hk : k ≠ 0) (hc : checkNzGeneral skip k c lo hi = true)
    (hr : inRange S lo hi) (hskip : skip.mem S = false)
    (heq : k * (S : ℤ) + c = 0) : False := by
  unfold checkNzGeneral at hc
  have hmul : k * (S : ℤ) = Int.neg c := by change k * (S : ℤ) = -c; linarith
  have hmod : Int.emod (Int.neg c) k = 0 := by
    change Int.neg c % k = 0
    rw [← hmul, Int.mul_emod_right]
  have hdiv : Int.ediv (Int.neg c) k = (S : ℤ) := by
    change Int.neg c / k = (S : ℤ)
    have hdm := Int.mul_ediv_add_emod (Int.neg c) k
    rw [show Int.neg c % k = 0 from hmod, add_zero] at hdm
    exact Int.eq_of_mul_eq_mul_left hk (hdm.trans hmul.symm)
  have hzeq : zeq0 0 = true := rfl
  dsimp only at hc
  rw [hmod, hdiv, hzeq] at hc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  exact checkInSkip_sound hc hr hskip

private lemma checkNz_sound {skip : BST} {k c lo : ℤ} {hi : Option ℤ} {S : ℕ}
    (hc : checkNz skip k c lo hi = true) (hr : inRange S lo hi) (hskip : skip.mem S = false) :
    k * (S : ℤ) + c ≠ 0 := by
  intro heq
  unfold checkNz at hc
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      dsimp only at hc
      have hcz : c = 0 := by
        change (0 : ℤ) * (S : ℤ) + c = 0 at heq; omega
      rw [(zeq0_eq c).mpr hcz] at hc; cases hc
    | succ n =>
      cases n with
      | zero =>
        dsimp only at hc
        have hnc : Int.neg c = (S : ℤ) := by
          change (1 : ℤ) * (S : ℤ) + c = 0 at heq
          change -c = (S : ℤ); omega
        rw [hnc] at hc
        exact checkInSkip_sound hc hr hskip
      | succ n =>
        dsimp only at hc
        exact checkNzGeneral_sound (by change ((n + 2 : ℕ) : ℤ) ≠ 0; omega) hc hr hskip heq
  | negSucc n =>
    cases n with
    | zero =>
      dsimp only at hc
      have hceq : c = (S : ℤ) := by
        have h1 : Int.negSucc 0 = -1 := rfl
        rw [h1] at heq; linarith
      rw [hceq] at hc
      exact checkInSkip_sound hc hr hskip
    | succ n =>
      dsimp only at hc
      exact checkNzGeneral_sound (by omega) hc hr hskip heq

private def checkPairSym (skip : BST) (x y u v : Lin) (lo : ℤ) (hi : Option ℤ) : Bool :=
  match refineRange (Int.sub x.1 y.1) (Int.sub x.2 y.2) lo hi with
  | none => true
  | some (lo2, hi2) =>
    let x2_1 := Int.add x.1 x.1
    let x2_2 := Int.add x.2 x.2
    let ymx_1 := Int.sub y.1 x.1
    let ymx_2 := Int.sub y.2 x.2
    checkNz skip (Int.sub x2_1 ymx_1) (Int.sub x2_2 ymx_2) lo2 hi2 &&
    checkNz skip (Int.sub x2_1 u.1) (Int.sub x2_2 u.2) lo2 hi2 &&
    checkNz skip (Int.sub x2_1 v.1) (Int.sub x2_2 v.2) lo2 hi2 &&
    checkNz skip (Int.sub ymx_1 u.1) (Int.sub ymx_2 u.2) lo2 hi2 &&
    checkNz skip (Int.sub ymx_1 v.1) (Int.sub ymx_2 v.2) lo2 hi2

private def checkCan2Sym (skip : BST) (a b c d : Lin) (lo : ℤ) (hi : Option ℤ) : Bool :=
  checkNz skip a.1 a.2 lo hi &&
  checkNz skip b.1 b.2 lo hi &&
  checkNz skip c.1 c.2 lo hi &&
  checkNz skip d.1 d.2 lo hi &&
  checkNz skip (Int.sub a.1 b.1) (Int.sub a.2 b.2) lo hi &&
  checkNz skip (Int.sub a.1 c.1) (Int.sub a.2 c.2) lo hi &&
  checkNz skip (Int.sub a.1 d.1) (Int.sub a.2 d.2) lo hi &&
  checkNz skip (Int.sub b.1 c.1) (Int.sub b.2 c.2) lo hi &&
  checkNz skip (Int.sub b.1 d.1) (Int.sub b.2 d.2) lo hi &&
  checkNz skip (Int.sub c.1 d.1) (Int.sub c.2 d.2) lo hi &&
  checkPairSym skip a b c d lo hi &&
  checkPairSym skip b a c d lo hi &&
  checkPairSym skip a c b d lo hi &&
  checkPairSym skip c a b d lo hi &&
  checkPairSym skip a d b c lo hi &&
  checkPairSym skip d a b c lo hi &&
  checkPairSym skip b c a d lo hi &&
  checkPairSym skip c b a d lo hi &&
  checkPairSym skip b d a c lo hi &&
  checkPairSym skip d b a c lo hi &&
  checkPairSym skip c d a b lo hi &&
  checkPairSym skip d c a b lo hi

private def linDouble (x : Lin) : Lin := (Int.add x.1 x.1, Int.add x.2 x.2)
private def linSub (y x : Lin) : Lin := (Int.sub y.1 x.1, Int.sub y.2 x.2)

private def symStep (f : Lin → Lin → Lin → Lin → ℤ → Option ℤ → Bool)
    (a b c d : Lin) (lo : ℤ) (hi : Option ℤ) : Bool :=
  (match refineRange (Int.sub a.1 b.1) (Int.sub a.2 b.2) lo hi with
    | none => true | some (l, h) => f (linDouble a) (linSub b a) c d l h) &&
  (match refineRange (Int.sub b.1 a.1) (Int.sub b.2 a.2) lo hi with
    | none => true | some (l, h) => f (linSub a b) (linDouble b) c d l h) &&
  (match refineRange (Int.sub a.1 c.1) (Int.sub a.2 c.2) lo hi with
    | none => true | some (l, h) => f (linDouble a) b (linSub c a) d l h) &&
  (match refineRange (Int.sub c.1 a.1) (Int.sub c.2 a.2) lo hi with
    | none => true | some (l, h) => f (linSub a c) b (linDouble c) d l h) &&
  (match refineRange (Int.sub a.1 d.1) (Int.sub a.2 d.2) lo hi with
    | none => true | some (l, h) => f (linDouble a) b c (linSub d a) l h) &&
  (match refineRange (Int.sub d.1 a.1) (Int.sub d.2 a.2) lo hi with
    | none => true | some (l, h) => f (linSub a d) b c (linDouble d) l h) &&
  (match refineRange (Int.sub b.1 c.1) (Int.sub b.2 c.2) lo hi with
    | none => true | some (l, h) => f a (linDouble b) (linSub c b) d l h) &&
  (match refineRange (Int.sub c.1 b.1) (Int.sub c.2 b.2) lo hi with
    | none => true | some (l, h) => f a (linSub b c) (linDouble c) d l h) &&
  (match refineRange (Int.sub b.1 d.1) (Int.sub b.2 d.2) lo hi with
    | none => true | some (l, h) => f a (linDouble b) c (linSub d b) l h) &&
  (match refineRange (Int.sub d.1 b.1) (Int.sub d.2 b.2) lo hi with
    | none => true | some (l, h) => f a (linSub b d) c (linDouble d) l h) &&
  (match refineRange (Int.sub c.1 d.1) (Int.sub c.2 d.2) lo hi with
    | none => true | some (l, h) => f a b (linDouble c) (linSub d c) l h) &&
  (match refineRange (Int.sub d.1 c.1) (Int.sub d.2 c.2) lo hi with
    | none => true | some (l, h) => f a b (linSub c d) (linDouble d) l h)

private def symSafe (skip : BST) : ℕ → Lin → Lin → Lin → Lin → ℤ → Option ℤ → Bool
  | 0, a, b, c, d, lo, hi => checkCan2Sym skip a b c d lo hi
  | k + 1, a, b, c, d, lo, hi =>
    checkNz skip a.1 a.2 lo hi &&
    checkNz skip b.1 b.2 lo hi &&
    checkNz skip c.1 c.2 lo hi &&
    checkNz skip d.1 d.2 lo hi &&
    symStep (symSafe skip k) a b c d lo hi

private lemma symSafe_succ_intro {skip : BST} {k : ℕ} {a b c d : Lin} {lo : ℤ} {hi : Option ℤ}
    (ha : checkNz skip a.1 a.2 lo hi = true)
    (hb : checkNz skip b.1 b.2 lo hi = true)
    (hc : checkNz skip c.1 c.2 lo hi = true)
    (hd : checkNz skip d.1 d.2 lo hi = true)
    (h01 : (match refineRange (Int.sub a.1 b.1) (Int.sub a.2 b.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linDouble a) (linSub b a) c d l h) = true)
    (h10 : (match refineRange (Int.sub b.1 a.1) (Int.sub b.2 a.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linSub a b) (linDouble b) c d l h) = true)
    (h02 : (match refineRange (Int.sub a.1 c.1) (Int.sub a.2 c.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linDouble a) b (linSub c a) d l h) = true)
    (h20 : (match refineRange (Int.sub c.1 a.1) (Int.sub c.2 a.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linSub a c) b (linDouble c) d l h) = true)
    (h03 : (match refineRange (Int.sub a.1 d.1) (Int.sub a.2 d.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linDouble a) b c (linSub d a) l h) = true)
    (h30 : (match refineRange (Int.sub d.1 a.1) (Int.sub d.2 a.2) lo hi with
      | none => true | some (l, h) => symSafe skip k (linSub a d) b c (linDouble d) l h) = true)
    (h12 : (match refineRange (Int.sub b.1 c.1) (Int.sub b.2 c.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a (linDouble b) (linSub c b) d l h) = true)
    (h21 : (match refineRange (Int.sub c.1 b.1) (Int.sub c.2 b.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a (linSub b c) (linDouble c) d l h) = true)
    (h13 : (match refineRange (Int.sub b.1 d.1) (Int.sub b.2 d.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a (linDouble b) c (linSub d b) l h) = true)
    (h31 : (match refineRange (Int.sub d.1 b.1) (Int.sub d.2 b.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a (linSub b d) c (linDouble d) l h) = true)
    (h23 : (match refineRange (Int.sub c.1 d.1) (Int.sub c.2 d.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a b (linDouble c) (linSub d c) l h) = true)
    (h32 : (match refineRange (Int.sub d.1 c.1) (Int.sub d.2 c.2) lo hi with
      | none => true | some (l, h) => symSafe skip k a b (linSub c d) (linDouble d) l h) = true) :
    symSafe skip (k + 1) a b c d lo hi = true := by
  unfold symSafe symStep
  rw [ha, hb, hc, hd, h01, h10, h02, h20, h03, h30, h12, h21, h13, h31, h23, h32]
  rfl

private lemma checkPairSym_sound {skip : BST} {x y u v : Lin} {lo : ℤ} {hi : Option ℤ} {S : ℕ}
    {xv yv uv vv : ℕ}
    (hp : checkPairSym skip x y u v lo hi = true)
    (hr : inRange S lo hi) (hskip : skip.mem S = false)
    (hx : (xv : ℤ) = evalLin S x) (hy : (yv : ℤ) = evalLin S y)
    (hu : (uv : ℤ) = evalLin S u) (hv : (vv : ℤ) = evalLin S v)
    (hle : xv ≤ yv) :
    2 * xv ≠ yv - xv ∧ 2 * xv ≠ uv ∧ 2 * xv ≠ vv ∧ yv - xv ≠ uv ∧ yv - xv ≠ vv := by
  have hleZ : (Int.sub x.1 y.1) * (S : ℤ) + (Int.sub x.2 y.2) ≤ 0 := by
    have : (xv : ℤ) ≤ (yv : ℤ) := Int.ofNat_le.mpr hle
    simp only [evalLin] at hx hy
    change (x.1 - y.1) * (S : ℤ) + (x.2 - y.2) ≤ 0; linarith
  obtain ⟨lo2, hi2, hrf, hr2⟩ := refineRange_sound hr hleZ
  unfold checkPairSym at hp
  rw [hrf] at hp
  dsimp only at hp
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have n1 := checkNz_sound h1 hr2 hskip
  have n2 := checkNz_sound h2 hr2 hskip
  have n3 := checkNz_sound h3 hr2 hskip
  have n4 := checkNz_sound h4 hr2 hskip
  have n5 := checkNz_sound h5 hr2 hskip
  change ((x.1 + x.1) - (y.1 - x.1)) * (S : ℤ) + ((x.2 + x.2) - (y.2 - x.2)) ≠ 0 at n1
  change ((x.1 + x.1) - u.1) * (S : ℤ) + ((x.2 + x.2) - u.2) ≠ 0 at n2
  change ((x.1 + x.1) - v.1) * (S : ℤ) + ((x.2 + x.2) - v.2) ≠ 0 at n3
  change ((y.1 - x.1) - u.1) * (S : ℤ) + ((y.2 - x.2) - u.2) ≠ 0 at n4
  change ((y.1 - x.1) - v.1) * (S : ℤ) + ((y.2 - x.2) - v.2) ≠ 0 at n5
  simp only [evalLin] at hx hy hu hv
  have hsub : ((yv - xv : ℕ) : ℤ) = (yv : ℤ) - (xv : ℤ) := Nat.cast_sub hle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
  · have hZ : ((2 * xv : ℕ) : ℤ) = ((yv - xv : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [hsub] at hZ; push_cast at hZ; exact n1 (by linarith)
  · have hZ : ((2 * xv : ℕ) : ℤ) = (uv : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    push_cast at hZ; exact n2 (by linarith)
  · have hZ : ((2 * xv : ℕ) : ℤ) = (vv : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    push_cast at hZ; exact n3 (by linarith)
  · have hZ : ((yv - xv : ℕ) : ℤ) = (uv : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [hsub] at hZ; exact n4 (by linarith)
  · have hZ : ((yv - xv : ℕ) : ℤ) = (vv : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [hsub] at hZ; exact n5 (by linarith)

private lemma checkCan2Sym_sound {skip : BST} {a b c d : Lin} {lo : ℤ} {hi : Option ℤ} {S : ℕ}
    {st : State}
    (hc : checkCan2Sym skip a b c d lo hi = true)
    (hr : inRange S lo hi) (hskip : skip.mem S = false)
    (h0 : (st 0 : ℤ) = evalLin S a) (h1 : (st 1 : ℤ) = evalLin S b)
    (h2 : (st 2 : ℤ) = evalLin S c) (h3 : (st 3 : ℤ) = evalLin S d) :
    ¬ canEmptyWithin 2 st := by
  simp only [checkCan2Sym, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨na, nb⟩, nc⟩, nd⟩,
    nab⟩, nac⟩, nad⟩, nbc⟩, nbd⟩, ncd⟩,
    p01⟩, p10⟩, p02⟩, p20⟩, p03⟩, p30⟩, p12⟩, p21⟩, p13⟩, p31⟩, p23⟩, p32⟩
  have ne_of_sub : ∀ {u v : ℕ} {fu fv : Lin},
      checkNz skip (Int.sub fu.1 fv.1) (Int.sub fu.2 fv.2) lo hi = true →
      (u : ℤ) = evalLin S fu → (v : ℤ) = evalLin S fv → u ≠ v := by
    intro u v fu fv hnz hu hv huv
    have hns := checkNz_sound hnz hr hskip
    change (fu.1 - fv.1) * (S : ℤ) + (fu.2 - fv.2) ≠ 0 at hns
    simp only [evalLin] at hu hv
    exact hns (by linarith [show (u : ℤ) = (v : ℤ) from by exact_mod_cast huv])
  have ha0 : st 0 ≠ 0 := by intro h; exact checkNz_sound na hr hskip (by simp [evalLin] at h0; omega)
  have hb0 : st 1 ≠ 0 := by intro h; exact checkNz_sound nb hr hskip (by simp [evalLin] at h1; omega)
  have hc0 : st 2 ≠ 0 := by intro h; exact checkNz_sound nc hr hskip (by simp [evalLin] at h2; omega)
  have hd0 : st 3 ≠ 0 := by intro h; exact checkNz_sound nd hr hskip (by simp [evalLin] at h3; omega)
  have hab : st 0 ≠ st 1 := ne_of_sub nab h0 h1
  have hac : st 0 ≠ st 2 := ne_of_sub nac h0 h2
  have had : st 0 ≠ st 3 := ne_of_sub nad h0 h3
  have hbc : st 1 ≠ st 2 := ne_of_sub nbc h1 h2
  have hbd : st 1 ≠ st 3 := ne_of_sub nbd h1 h3
  have hcd : st 2 ≠ st 3 := ne_of_sub ncd h2 h3
  rintro (⟨k, hk⟩ | ⟨st', ⟨i, j, hij, hle, rfl⟩, hce1⟩)
  · fin_cases k <;> contradiction
  · rw [← one_bool_iff] at hce1
    simp only [Bool.or_eq_true, beq_iff_eq] at hce1
    fin_cases i <;> fin_cases j <;> simp at hij hle hce1
    · have := checkPairSym_sound p01 hr hskip h0 h1 h2 h3 hle; omega
    · have := checkPairSym_sound p02 hr hskip h0 h2 h1 h3 hle; omega
    · have := checkPairSym_sound p03 hr hskip h0 h3 h1 h2 hle; omega
    · have := checkPairSym_sound p10 hr hskip h1 h0 h2 h3 hle; omega
    · have := checkPairSym_sound p12 hr hskip h1 h2 h0 h3 hle; omega
    · have := checkPairSym_sound p13 hr hskip h1 h3 h0 h2 hle; omega
    · have := checkPairSym_sound p20 hr hskip h2 h0 h1 h3 hle; omega
    · have := checkPairSym_sound p21 hr hskip h2 h1 h0 h3 hle; omega
    · have := checkPairSym_sound p23 hr hskip h2 h3 h0 h1 hle; omega
    · have := checkPairSym_sound p30 hr hskip h3 h0 h1 h2 hle; omega
    · have := checkPairSym_sound p31 hr hskip h3 h1 h0 h2 hle; omega
    · have := checkPairSym_sound p32 hr hskip h3 h2 h0 h1 hle; omega

private lemma symSafe_sound (skip : BST) (k : ℕ) :
    ∀ (a b c d : Lin) (lo : ℤ) (hi : Option ℤ),
      symSafe skip k a b c d lo hi = true →
      ∀ (S : ℕ) (st : State),
        inRange S lo hi → skip.mem S = false →
        (st 0 : ℤ) = evalLin S a → (st 1 : ℤ) = evalLin S b →
        (st 2 : ℤ) = evalLin S c → (st 3 : ℤ) = evalLin S d →
        ¬ canEmptyWithin (k + 2) st := by
  induction k with
  | zero =>
    intro a b c d lo hi hc S st hr hskip h0 h1 h2 h3
    exact checkCan2Sym_sound hc hr hskip h0 h1 h2 h3
  | succ k ih =>
    intro a b c d lo hi hc S st hr hskip h0 h1 h2 h3
    simp only [symSafe, symStep, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨⟨na, nb⟩, nc⟩, nd⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m01, m10⟩, m02⟩, m20⟩, m03⟩, m30⟩, m12⟩, m21⟩, m13⟩, m31⟩, m23⟩, m32⟩⟩
    have ha0 : st 0 ≠ 0 := by intro h; exact checkNz_sound na hr hskip (by simp [evalLin] at h0; omega)
    have hb0 : st 1 ≠ 0 := by intro h; exact checkNz_sound nb hr hskip (by simp [evalLin] at h1; omega)
    have hc0 : st 2 ≠ 0 := by intro h; exact checkNz_sound nc hr hskip (by simp [evalLin] at h2; omega)
    have hd0 : st 3 ≠ 0 := by intro h; exact checkNz_sound nd hr hskip (by simp [evalLin] at h3; omega)
    rintro (⟨r, hrz⟩ | ⟨st', ⟨i, j, hij, hle, rfl⟩, hnext⟩)
    · fin_cases r <;> contradiction
    · have eval_dbl : ∀ (v : ℕ) (f : Lin), (v : ℤ) = evalLin S f →
          ((2 * v : ℕ) : ℤ) = evalLin S (linDouble f) := by
        intro v f hv; simp only [evalLin, linDouble] at hv ⊢
        change ((2 * v : ℕ) : ℤ) = (f.1 + f.1) * (S : ℤ) + (f.2 + f.2); push_cast; linarith
      have eval_sub : ∀ (u v : ℕ) (fu fv : Lin), u ≤ v →
          (u : ℤ) = evalLin S fu → (v : ℤ) = evalLin S fv →
          ((v - u : ℕ) : ℤ) = evalLin S (linSub fv fu) := by
        intro u v fu fv huv hu hv
        rw [Nat.cast_sub huv]; simp only [evalLin, linSub] at hu hv ⊢
        change (v : ℤ) - (u : ℤ) = (fv.1 - fu.1) * (S : ℤ) + (fv.2 - fu.2); linarith
      have leZ : ∀ (u v : ℕ) (fu fv : Lin), u ≤ v →
          (u : ℤ) = evalLin S fu → (v : ℤ) = evalLin S fv →
          (Int.sub fu.1 fv.1) * (S : ℤ) + (Int.sub fu.2 fv.2) ≤ 0 := by
        intro u v fu fv huv hu hv
        have : (u : ℤ) ≤ (v : ℤ) := Int.ofNat_le.mpr huv
        simp only [evalLin] at hu hv
        change (fu.1 - fv.1) * (S : ℤ) + (fu.2 - fv.2) ≤ 0; linarith
      fin_cases i <;> fin_cases j <;> simp at hij hle
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ a b hle h0 h1)
        rw [hrf] at m01
        exact ih _ _ _ _ l h m01 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_dbl _ _ h0)
          (by simpa [Function.update_apply] using eval_sub _ _ a b hle h0 h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ a c hle h0 h2)
        rw [hrf] at m02
        exact ih _ _ _ _ l h m02 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_dbl _ _ h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using eval_sub _ _ a c hle h0 h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ a d hle h0 h3)
        rw [hrf] at m03
        exact ih _ _ _ _ l h m03 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_dbl _ _ h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using eval_sub _ _ a d hle h0 h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ b a hle h1 h0)
        rw [hrf] at m10
        exact ih _ _ _ _ l h m10 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_sub _ _ b a hle h1 h0)
          (by simpa [Function.update_apply] using eval_dbl _ _ h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ b c hle h1 h2)
        rw [hrf] at m12
        exact ih _ _ _ _ l h m12 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using eval_dbl _ _ h1)
          (by simpa [Function.update_apply] using eval_sub _ _ b c hle h1 h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ b d hle h1 h3)
        rw [hrf] at m13
        exact ih _ _ _ _ l h m13 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using eval_dbl _ _ h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using eval_sub _ _ b d hle h1 h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ c a hle h2 h0)
        rw [hrf] at m20
        exact ih _ _ _ _ l h m20 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_sub _ _ c a hle h2 h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using eval_dbl _ _ h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ c b hle h2 h1)
        rw [hrf] at m21
        exact ih _ _ _ _ l h m21 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using eval_sub _ _ c b hle h2 h1)
          (by simpa [Function.update_apply] using eval_dbl _ _ h2)
          (by simpa [Function.update_apply] using h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ c d hle h2 h3)
        rw [hrf] at m23
        exact ih _ _ _ _ l h m23 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using eval_dbl _ _ h2)
          (by simpa [Function.update_apply] using eval_sub _ _ c d hle h2 h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ d a hle h3 h0)
        rw [hrf] at m30
        exact ih _ _ _ _ l h m30 S _ hr2 hskip
          (by simpa [Function.update_apply] using eval_sub _ _ d a hle h3 h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using eval_dbl _ _ h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ d b hle h3 h1)
        rw [hrf] at m31
        exact ih _ _ _ _ l h m31 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using eval_sub _ _ d b hle h3 h1)
          (by simpa [Function.update_apply] using h2)
          (by simpa [Function.update_apply] using eval_dbl _ _ h3) hnext
      · obtain ⟨l, h, hrf, hr2⟩ := refineRange_sound hr (leZ _ _ d c hle h3 h2)
        rw [hrf] at m32
        exact ih _ _ _ _ l h m32 S _ hr2 hskip
          (by simpa [Function.update_apply] using h0)
          (by simpa [Function.update_apply] using h1)
          (by simpa [Function.update_apply] using eval_sub _ _ d c hle h3 h2)
          (by simpa [Function.update_apply] using eval_dbl _ _ h3) hnext

private lemma not_diam_of_sym {skip : BST} {k x y z Smin : ℕ}
    (hsym : symSafe skip k (0, (x : ℤ)) (0, (y : ℤ)) (0, (z : ℤ))
      (1, -((x + y + z : ℕ) : ℤ)) (Smin : ℤ) none = true)
    (hM : x + y + z ≤ Smin) :
    ∀ S : ℕ, Smin ≤ S → skip.mem S = false → ¬ diameterAtMost S (k + 2) := by
  intro S hS hskip hall
  let st : State := ![x, y, z, S - (x + y + z)]
  have htot : total st = S := by
    rw [total_eq]
    simp only [st, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  have hsub : ((S - (x + y + z) : ℕ) : ℤ) = 1 * (S : ℤ) + -((x + y + z : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : x + y + z ≤ S)]; ring
  exact symSafe_sound skip k _ _ _ _ (Smin : ℤ) none hsym S st
    ⟨Int.ofNat_le.mpr hS, trivial⟩ hskip
    (by simp [st, evalLin]) (by simp [st, evalLin]) (by simp [st, evalLin])
    (by simpa [st, evalLin] using hsub)
    (hall st htot)

private inductive WMap where
  | leaf : WMap
  | node : ℕ → ℕ → ℕ → ℕ → ℕ → WMap → WMap → WMap

private abbrev WL : WMap := .leaf
private abbrev WN (k a b c d : ℕ) (l r : WMap) : WMap := .node k a b c d l r
private abbrev WB (k a b c d : ℕ) : WMap := .node k a b c d .leaf .leaf

private def WMap.find (x : ℕ) : WMap → Option (ℕ × ℕ × ℕ × ℕ)
  | .leaf => none
  | .node k a b c d l r =>
    if Nat.beq x k then some (a, b, c, d)
    else if Nat.blt x k then l.find x
    else r.find x

private def WMap.all (p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : WMap → Bool
  | .leaf => true
  | .node k a b c d l r => p k a b c d && l.all p && r.all p

private lemma WMap.all_sound {p : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {m : WMap} (h : m.all p = true) :
    ∀ x a b c d, m.find x = some (a, b, c, d) → p x a b c d = true := by
  induction m with
  | leaf => intro x a b c d hf; cases hf
  | node k a0 b0 c0 d0 l r ihl ihr =>
    simp only [WMap.all, Bool.and_eq_true] at h
    intro x a b c d hf
    simp only [WMap.find] at hf
    split_ifs at hf with h1 h2
    · rw [Nat.beq_eq] at h1; subst h1
      injection hf with htu
      rcases Prod.mk.inj htu with ⟨rfl, htu2⟩
      rcases Prod.mk.inj htu2 with ⟨rfl, htu3⟩
      rcases Prod.mk.inj htu3 with ⟨rfl, rfl⟩
      exact h.1.1
    · exact ihl h.1.2 x a b c d hf
    · exact ihr h.2 x a b c d hf

private def checkConcreteRow (k : ℕ) (S a b c d : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add a b) c) d) S && !canEmptyFast k a b c d

private lemma not_diam_of_wmap {k : ℕ} {m : WMap} (hm : m.all (checkConcreteRow k) = true) :
    ∀ S, (m.find S).isSome = true → ¬ diameterAtMost S (k + 2) := by
  intro S hsome
  cases hfind : m.find S with
  | none => rw [hfind] at hsome; cases hsome
  | some tup =>
    rcases tup with ⟨a, b, c, d⟩
    have hok := WMap.all_sound hm S a b c d hfind
    simp only [checkConcreteRow, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok
    exact not_diam_of_concrete hok.1 hok.2


/-! ## Depth d = 3 (S ≥ 40) -/

private def bst_d3_0 : BST := (N 51 (N 44 (N 42 (B 41) (B 43)) (N 47 (B 45) (B 49))) (N 63 (N 59 (B 54) (B 60)) (N 67 (B 66) (B 119))))
private theorem sym_d3_0 : symSafe bst_d3_0 1 (0, 3) (0, 4) (0, 14) (1, -21) 40 none = true := rfl
private def bst_d3_1 : BST := (N 56 (N 46 (N 43 (N 41 (B 40) (B 42)) (N 45 (B 44) L)) (N 49 (N 48 (B 47) L) (N 52 (B 50) L))) (N 71 (N 64 (N 61 (B 57) L) (N 70 (B 68) L)) (N 79 (N 77 (B 75) L) (N 145 (B 84) L))))
private theorem sym_d3_1 : symSafe bst_d3_1 1 (0, 2) (0, 7) (0, 17) (1, -26) 40 none = true := rfl
private def bst_d3_2 : BST := (N 56 (N 47 (N 42 (N 41 (B 40) L) (N 46 (B 43) L)) (N 51 (N 50 (B 48) L) (B 52))) (N 67 (N 63 (N 61 (B 57) L) (N 66 (B 65) L)) (N 87 (N 78 (B 75) L) (B 122))))
private theorem sym_d3_2 : symSafe bst_d3_2 1 (0, 1) (0, 9) (0, 14) (1, -24) 40 none = true := rfl
private def wmap_d3 : WMap := (WN 43 5 11 13 14 (WN 42 5 9 11 17 (WB 41 1 8 13 19) WL) (WB 47 5 6 14 22))
private theorem wmap_d3_ok : wmap_d3.all (checkConcreteRow 1) = true := rfl
private theorem cover_d3 : bst_d3_0.all (fun S => !(bst_d3_1.mem S && bst_d3_2.mem S) || ((wmap_d3.find S).isSome)) = true := rfl
private theorem not_diam_d3 (S : ℕ) (hS : 39 < S) : ¬ diameterAtMost S 3 := by
  have hle : 40 ≤ S := by omega
  by_cases hm0 : bst_d3_0.mem S = false
  · exact @not_diam_of_sym bst_d3_0 1 3 4 14 40 sym_d3_0 (by decide) S hle hm0
  have ht0 : bst_d3_0.mem S = true := Bool.eq_true_of_not_eq_false hm0
  by_cases hm1 : bst_d3_1.mem S = false
  · exact @not_diam_of_sym bst_d3_1 1 2 7 17 40 sym_d3_1 (by decide) S hle hm1
  have ht1 : bst_d3_1.mem S = true := Bool.eq_true_of_not_eq_false hm1
  by_cases hm2 : bst_d3_2.mem S = false
  · exact @not_diam_of_sym bst_d3_2 1 1 9 14 40 sym_d3_2 (by decide) S hle hm2
  have ht2 : bst_d3_2.mem S = true := Bool.eq_true_of_not_eq_false hm2
  have hcov := BST.all_sound cover_d3 S ht0
  simp only [ht1, ht2, Bool.and_self, Bool.not_true, Bool.false_or] at hcov
  exact not_diam_of_wmap wmap_d3_ok S hcov

/-! ## Depth d = 5 (S ≥ 205) -/

private def bst_d5_0 : BST := (N 268 (N 233 (N 218 (N 212 (N 209 (N 206 (B 205) (B 208)) (N 211 (B 210) L)) (N 215 (N 214 (B 213) L) (N 217 (B 216) L))) (N 226 (N 222 (N 220 (B 219) L) (N 224 (B 223) L)) (N 229 (N 228 (B 227) L) (N 232 (B 231) L)))) (N 250 (N 240 (N 237 (N 236 (B 235) L) (N 239 (B 238) L)) (N 245 (N 242 (B 241) L) (N 248 (B 246) L))) (N 261 (N 255 (N 252 (B 251) L) (N 259 (B 258) L)) (N 264 (N 263 (B 262) L) (N 267 (B 265) L))))) (N 381 (N 305 (N 282 (N 276 (N 273 (B 272) (B 275)) (N 281 (B 278) L)) (N 291 (N 288 (B 285) L) (N 298 (B 294) L))) (N 346 (N 321 (N 317 (B 307) L) (N 327 (B 324) L)) (N 372 (N 369 (B 357) L) (N 377 (B 373) L)))) (N 440 (N 408 (N 395 (N 389 (B 385) L) (N 399 (B 398) L)) (N 427 (N 421 (B 412) L) (N 435 (B 429) L))) (N 468 (N 455 (N 453 (B 445) L) (N 466 (B 464) L)) (N 753 (N 491 (B 481) L) (N 900 (B 776) L))))))
private theorem sym_d5_0 : symSafe bst_d5_0 3 (0, 13) (0, 23) (0, 27) (1, -63) 205 none = true := rfl
private def bst_d5_1 : BST := (N 293 (N 243 (N 223 (N 214 (N 210 (N 208 (N 206 (B 205) L) (B 209)) (N 212 (B 211) (B 213))) (N 218 (N 216 (B 215) (B 217)) (N 221 (B 220) (B 222)))) (N 234 (N 229 (N 227 (N 226 (B 224) L) (B 228)) (N 231 (B 230) (B 233))) (N 239 (N 237 (B 235) (B 238)) (N 241 (B 240) (B 242))))) (N 266 (N 254 (N 249 (N 246 (N 245 (B 244) L) (B 248)) (N 252 (B 251) (B 253))) (N 261 (N 256 (B 255) (B 260)) (N 264 (B 263) (B 265)))) (N 277 (N 273 (N 269 (N 268 (B 267) L) (B 270)) (N 275 (B 274) (B 276))) (N 284 (N 280 (B 278) (B 281)) (N 289 (B 286) (B 290)))))) (N 368 (N 327 (N 312 (N 304 (N 300 (N 297 (B 295) L) (B 303)) (N 306 (B 305) (B 310))) (N 319 (N 314 (B 313) (B 317)) (N 323 (B 322) (B 326)))) (N 342 (N 336 (N 330 (N 329 (B 328) L) (B 333)) (N 340 (B 339) (B 341))) (N 361 (N 350 (B 348) (B 352)) (N 365 (B 364) (B 367))))) (N 450 (N 403 (N 383 (N 378 (N 375 (B 374) L) (B 381)) (N 394 (B 390) (B 397))) (N 423 (N 416 (B 405) (B 419)) (N 441 (B 437) (B 448)))) (N 627 (N 552 (N 476 (B 463) (B 489)) (N 604 (B 577) (B 621))) (N 665 (N 643 (B 630) (B 656)) (N 755 (B 733) (B 1251)))))))
private theorem sym_d5_1 : symSafe bst_d5_1 3 (0, 13) (0, 22) (0, 38) (1, -73) 205 none = true := rfl
private def bst_d5_2 : BST := (N 292 (N 247 (N 226 (N 214 (N 210 (N 207 (N 206 (B 205) L) (B 208)) (N 212 (B 211) (B 213))) (N 221 (N 219 (N 218 (B 217) L) (B 220)) (N 224 (B 222) (B 225)))) (N 235 (N 231 (N 229 (N 228 (B 227) L) (B 230)) (N 233 (B 232) (B 234))) (N 241 (N 238 (B 236) (B 240)) (N 243 (B 242) (B 246))))) (N 267 (N 257 (N 253 (N 250 (N 249 (B 248) L) (B 252)) (N 255 (B 254) (B 256))) (N 261 (N 259 (B 258) (B 260)) (N 263 (B 262) (B 264)))) (N 278 (N 273 (N 271 (N 269 (B 268) L) (B 272)) (N 275 (B 274) (B 277))) (N 282 (N 280 (B 279) (B 281)) (N 286 (B 285) (B 291)))))) (N 411 (N 329 (N 310 (N 305 (N 299 (N 298 (B 296) L) (B 303)) (N 307 (B 306) (B 308))) (N 321 (N 316 (B 313) (B 320)) (N 327 (B 322) (B 328)))) (N 358 (N 344 (N 336 (N 335 (B 334) L) (B 341)) (N 353 (B 348) (B 355))) (N 372 (N 366 (B 365) (B 370)) (N 396 (B 390) (B 403))))) (N 533 (N 495 (N 460 (N 429 (N 427 (B 413) L) (B 435)) (N 488 (B 467) (B 491))) (N 515 (N 503 (B 502) (B 509)) (N 519 (B 516) (B 525)))) (N 623 (N 577 (N 546 (N 540 (B 537) L) (B 547)) (N 599 (B 581) (B 609))) (N 661 (N 630 (B 624) (B 637)) (N 1036 (B 1005) (B 1222)))))))
private theorem sym_d5_2 : symSafe bst_d5_2 3 (0, 7) (0, 31) (0, 37) (1, -75) 205 none = true := rfl
private def bst_d5_3 : BST := (N 289 (N 238 (N 221 (N 212 (N 208 (N 206 (B 205) (B 207)) (N 210 (B 209) (B 211))) (N 216 (N 214 (B 213) (B 215)) (N 218 (B 217) (B 220)))) (N 230 (N 226 (N 223 (B 222) (B 225)) (N 228 (B 227) (B 229))) (N 235 (N 232 (B 231) (B 234)) (N 237 (B 236) L)))) (N 261 (N 250 (N 243 (N 240 (B 239) (B 242)) (N 248 (B 246) (B 249))) (N 256 (N 253 (B 251) (B 254)) (N 258 (B 257) (B 259)))) (N 274 (N 267 (N 264 (B 262) (B 265)) (N 272 (B 269) (B 273))) (N 281 (N 276 (B 275) (B 280)) (N 284 (B 283) L))))) (N 379 (N 326 (N 307 (N 297 (N 295 (B 294) (B 296)) (N 305 (B 304) (B 306))) (N 318 (N 315 (B 308) (B 316)) (N 320 (B 319) (B 325)))) (N 352 (N 341 (N 330 (B 327) (B 339)) (N 343 (B 342) (B 351))) (N 363 (N 360 (B 353) (B 362)) (N 376 (B 364) L)))) (N 453 (N 404 (N 390 (N 383 (B 382) (B 384)) (N 399 (B 393) (B 401))) (N 416 (N 407 (B 405) (B 412)) (N 430 (B 427) L))) (N 615 (N 557 (N 465 (B 461) (B 549)) (N 603 (B 593) (B 612))) (N 761 (N 637 (B 626) (B 649)) (N 1218 (B 784) L))))))
private theorem sym_d5_3 : symSafe bst_d5_3 3 (0, 11) (0, 23) (0, 37) (1, -71) 205 none = true := rfl
private def bst_d5_4 : BST := (N 296 (N 247 (N 225 (N 215 (N 210 (N 207 (N 206 (B 205) L) (B 208)) (N 213 (N 212 (B 211) L) (B 214))) (N 220 (N 218 (N 217 (B 216) L) (B 219)) (N 223 (N 222 (B 221) L) (B 224)))) (N 235 (N 230 (N 228 (N 227 (B 226) L) (B 229)) (N 233 (N 232 (B 231) L) (B 234))) (N 240 (N 238 (N 237 (B 236) L) (B 239)) (N 242 (B 241) (B 244))))) (N 268 (N 257 (N 252 (N 250 (N 249 (B 248) L) (B 251)) (N 255 (N 254 (B 253) L) (B 256))) (N 263 (N 261 (N 260 (B 258) L) (B 262)) (N 265 (B 264) (B 266)))) (N 283 (N 276 (N 274 (N 271 (B 269) L) (B 275)) (N 279 (N 278 (B 277) L) (B 282))) (N 289 (N 287 (N 286 (B 285) L) (B 288)) (N 292 (B 291) (B 293)))))) (N 380 (N 332 (N 316 (N 303 (N 301 (N 300 (B 299) L) (B 302)) (N 310 (N 306 (B 304) L) (B 313))) (N 327 (N 320 (N 318 (B 317) L) (B 321)) (N 330 (B 328) (B 331)))) (N 350 (N 340 (N 336 (N 335 (B 334) L) (B 338)) (N 348 (N 345 (B 344) L) (B 349))) (N 359 (N 355 (N 354 (B 352) L) (B 358)) (N 372 (B 370) (B 373))))) (N 484 (N 439 (N 399 (N 387 (N 386 (B 382) L) (B 388)) (N 424 (N 415 (B 411) L) (B 426))) (N 460 (N 446 (N 443 (B 442) L) (B 457)) (N 470 (B 468) (B 471)))) (N 622 (N 513 (N 498 (N 495 (B 485) L) (B 499)) (N 568 (N 551 (B 522) L) (B 607))) (N 676 (N 649 (N 638 (B 635) L) (B 663)) (N 916 (B 889) (B 1257)))))))
private theorem sym_d5_4 : symSafe bst_d5_4 3 (0, 14) (0, 27) (0, 38) (1, -79) 205 none = true := rfl
private def wmap_d5_0 : WMap := (WN 211 1 35 57 118 (WN 208 7 57 69 75 (WN 206 5 13 71 117 (WB 205 3 41 55 106) WL) (WB 210 9 34 67 100)) (WN 213 8 9 68 128 (WB 212 11 31 67 103) (WB 214 4 9 74 127)))
private theorem wmap_d5_0_ok : wmap_d5_0.all (checkConcreteRow 3) = true := rfl
private def wmap_d5_1 : WMap := (WN 226 5 13 71 137 (WN 220 1 37 58 124 (WN 218 5 13 77 123 (WB 217 3 16 76 122) WL) (WB 222 5 16 72 129)) (WN 228 13 31 71 113 (WB 227 8 9 68 142) (WB 229 11 14 79 125)))
private theorem wmap_d5_1_ok : wmap_d5_1.all (checkConcreteRow 3) = true := rfl
private def wmap_d5_2 : WMap := (WN 242 8 9 76 149 (WN 238 8 9 76 145 (WN 235 8 9 76 142 (WB 231 8 9 68 146) WL) (WB 240 7 12 76 145)) (WN 261 8 9 76 168 (WB 248 8 9 68 163) (WB 264 8 9 86 161)))
private theorem wmap_d5_2_ok : wmap_d5_2.all (checkConcreteRow 3) = true := rfl
private def wmap_d5_3 : WMap := (WN 327 8 9 68 242 (WB 275 8 9 68 190) WL)
private theorem wmap_d5_3_ok : wmap_d5_3.all (checkConcreteRow 3) = true := rfl
private theorem cover_d5 : bst_d5_0.all (fun S => !(bst_d5_1.mem S && bst_d5_2.mem S && bst_d5_3.mem S && bst_d5_4.mem S) || ((wmap_d5_0.find S).isSome || (wmap_d5_1.find S).isSome || (wmap_d5_2.find S).isSome || (wmap_d5_3.find S).isSome)) = true := rfl
private theorem not_diam_d5 (S : ℕ) (hS : 204 < S) : ¬ diameterAtMost S 5 := by
  have hle : 205 ≤ S := by omega
  by_cases hm0 : bst_d5_0.mem S = false
  · exact @not_diam_of_sym bst_d5_0 3 13 23 27 205 sym_d5_0 (by decide) S hle hm0
  have ht0 : bst_d5_0.mem S = true := Bool.eq_true_of_not_eq_false hm0
  by_cases hm1 : bst_d5_1.mem S = false
  · exact @not_diam_of_sym bst_d5_1 3 13 22 38 205 sym_d5_1 (by decide) S hle hm1
  have ht1 : bst_d5_1.mem S = true := Bool.eq_true_of_not_eq_false hm1
  by_cases hm2 : bst_d5_2.mem S = false
  · exact @not_diam_of_sym bst_d5_2 3 7 31 37 205 sym_d5_2 (by decide) S hle hm2
  have ht2 : bst_d5_2.mem S = true := Bool.eq_true_of_not_eq_false hm2
  by_cases hm3 : bst_d5_3.mem S = false
  · exact @not_diam_of_sym bst_d5_3 3 11 23 37 205 sym_d5_3 (by decide) S hle hm3
  have ht3 : bst_d5_3.mem S = true := Bool.eq_true_of_not_eq_false hm3
  by_cases hm4 : bst_d5_4.mem S = false
  · exact @not_diam_of_sym bst_d5_4 3 14 27 38 205 sym_d5_4 (by decide) S hle hm4
  have ht4 : bst_d5_4.mem S = true := Bool.eq_true_of_not_eq_false hm4
  have hcov := BST.all_sound cover_d5 S ht0
  simp only [ht1, ht2, ht3, ht4, Bool.and_self, Bool.not_true, Bool.false_or] at hcov
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with (((hc0 | hc1) | hc2) | hc3)
  · exact not_diam_of_wmap wmap_d5_0_ok S hc0
  · exact not_diam_of_wmap wmap_d5_1_ok S hc1
  · exact not_diam_of_wmap wmap_d5_2_ok S hc2
  · exact not_diam_of_wmap wmap_d5_3_ok S hc3

/-! ## Depth d = 6 (S ≥ 473) -/

private def bst_d6_0 : BST := (N 713 (N 569 (N 517 (N 496 (N 483 (N 478 (N 475 (N 474 (B 473) L) (N 477 (B 476) L)) (N 481 (N 480 (B 479) L) (B 482))) (N 490 (N 487 (N 485 (B 484) L) (N 489 (B 488) L)) (N 493 (N 492 (B 491) L) (B 494)))) (N 507 (N 502 (N 499 (N 498 (B 497) L) (N 501 (B 500) L)) (N 505 (N 504 (B 503) L) (B 506))) (N 512 (N 510 (N 509 (B 508) L) (B 511)) (N 515 (N 514 (B 513) L) (B 516))))) (N 544 (N 530 (N 525 (N 522 (N 520 (B 518) L) (N 524 (B 523) L)) (N 528 (N 527 (B 526) L) (B 529))) (N 537 (N 534 (N 532 (B 531) L) (N 536 (B 535) L)) (N 542 (N 539 (B 538) L) (B 543)))) (N 556 (N 551 (N 547 (N 546 (B 545) L) (N 550 (B 549) L)) (N 554 (N 553 (B 552) L) (B 555))) (N 563 (N 561 (N 560 (B 557) L) (B 562)) (N 566 (N 565 (B 564) L) (B 568)))))) (N 634 (N 597 (N 580 (N 575 (N 572 (N 571 (B 570) L) (N 574 (B 573) L)) (N 578 (N 577 (B 576) L) (B 579))) (N 589 (N 583 (N 582 (B 581) L) (N 588 (B 584) L)) (N 594 (N 592 (B 591) L) (B 596)))) (N 615 (N 607 (N 603 (N 602 (B 599) L) (N 606 (B 605) L)) (N 610 (N 609 (B 608) L) (B 614))) (N 627 (N 624 (N 623 (B 616) L) (B 626)) (N 632 (N 631 (B 630) L) (B 633))))) (N 672 (N 653 (N 641 (N 637 (N 636 (B 635) L) (N 640 (B 638) L)) (N 648 (N 643 (B 642) L) (B 651))) (N 660 (N 658 (N 657 (B 654) L) (B 659)) (N 668 (N 663 (B 662) L) (B 669)))) (N 690 (N 681 (N 678 (N 677 (B 675) L) (N 680 (B 679) L)) (N 686 (N 684 (B 682) L) (B 689))) (N 699 (N 694 (N 692 (B 691) L) (B 696)) (N 709 (N 707 (B 702) L) (B 710))))))) (N 888 (N 790 (N 751 (N 735 (N 722 (N 716 (N 715 (B 714) L) (N 721 (B 718) L)) (N 728 (N 727 (B 725) L) (B 732))) (N 744 (N 741 (N 738 (B 736) L) (N 743 (B 742) L)) (N 749 (N 748 (B 746) L) (B 750)))) (N 773 (N 761 (N 757 (N 756 (B 754) L) (N 759 (B 758) L)) (N 766 (N 763 (B 762) L) (B 770))) (N 783 (N 778 (N 777 (B 776) L) (B 779)) (N 788 (N 786 (B 784) L) (B 789))))) (N 843 (N 811 (N 803 (N 796 (N 794 (B 791) L) (N 798 (B 797) L)) (N 807 (N 805 (B 804) L) (B 810))) (N 829 (N 823 (N 819 (B 816) L) (N 825 (B 824) L)) (N 840 (N 837 (B 833) L) (B 842)))) (N 868 (N 858 (N 850 (N 849 (B 848) L) (N 854 (B 851) L)) (N 865 (N 864 (B 861) L) (B 867))) (N 880 (N 875 (N 870 (B 869) L) (B 879)) (N 886 (N 883 (B 882) L) (B 887)))))) (N 1019 (N 935 (N 909 (N 897 (N 894 (N 892 (B 890) L) (N 896 (B 895) L)) (N 902 (N 900 (B 898) L) (B 906))) (N 922 (N 914 (N 912 (B 910) L) (N 921 (B 917) L)) (N 930 (N 929 (B 928) L) (B 932)))) (N 967 (N 949 (N 941 (N 940 (B 936) L) (N 948 (B 944) L)) (N 962 (N 955 (B 953) L) (B 963))) (N 1002 (N 989 (N 982 (B 975) L) (B 994)) (N 1013 (N 1009 (B 1006) L) (B 1016))))) (N 1533 (N 1425 (N 1317 (N 1101 (N 1079 (B 1059) L) (N 1181 (B 1147) L)) (N 1393 (N 1364 (B 1363) L) (B 1401))) (N 1485 (N 1471 (N 1457 (B 1447) L) (B 1479)) (N 1513 (N 1506 (B 1499) L) (B 1525)))) (N 1743 (N 1631 (N 1579 (N 1559 (B 1552) L) (N 1605 (B 1580) L)) (N 1723 (N 1716 (B 1688) L) (B 1742))) (N 1815 (N 1796 (N 1769 (B 1762) L) (B 1800)) (N 3024 (N 2978 (B 1827) L) (B 3465))))))))
private theorem sym_d6_0_nz : checkNz bst_d6_0 0 27 473 none = true ∧ checkNz bst_d6_0 0 46 473 none = true ∧ checkNz bst_d6_0 0 53 473 none = true ∧ checkNz bst_d6_0 1 (-126) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_0_b01 : (match refineRange (Int.sub (0, 27).1 (0, 46).1) (Int.sub (0, 27).2 (0, 46).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linDouble (0, 27)) (linSub (0, 46) (0, 27)) (0, 53) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b10 : (match refineRange (Int.sub (0, 46).1 (0, 27).1) (Int.sub (0, 46).2 (0, 27).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linSub (0, 27) (0, 46)) (linDouble (0, 46)) (0, 53) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b02 : (match refineRange (Int.sub (0, 27).1 (0, 53).1) (Int.sub (0, 27).2 (0, 53).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linDouble (0, 27)) (0, 46) (linSub (0, 53) (0, 27)) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b20 : (match refineRange (Int.sub (0, 53).1 (0, 27).1) (Int.sub (0, 53).2 (0, 27).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linSub (0, 27) (0, 53)) (0, 46) (linDouble (0, 53)) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b03 : (match refineRange (Int.sub (0, 27).1 (1, -126).1) (Int.sub (0, 27).2 (1, -126).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linDouble (0, 27)) (0, 46) (0, 53) (linSub (1, -126) (0, 27)) l h) = true := rfl
private theorem sym_d6_0_b30 : (match refineRange (Int.sub (1, -126).1 (0, 27).1) (Int.sub (1, -126).2 (0, 27).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (linSub (0, 27) (1, -126)) (0, 46) (0, 53) (linDouble (1, -126)) l h) = true := rfl
private theorem sym_d6_0_b12 : (match refineRange (Int.sub (0, 46).1 (0, 53).1) (Int.sub (0, 46).2 (0, 53).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (linDouble (0, 46)) (linSub (0, 53) (0, 46)) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b21 : (match refineRange (Int.sub (0, 53).1 (0, 46).1) (Int.sub (0, 53).2 (0, 46).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (linSub (0, 46) (0, 53)) (linDouble (0, 53)) (1, -126) l h) = true := rfl
private theorem sym_d6_0_b13 : (match refineRange (Int.sub (0, 46).1 (1, -126).1) (Int.sub (0, 46).2 (1, -126).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (linDouble (0, 46)) (0, 53) (linSub (1, -126) (0, 46)) l h) = true := rfl
private theorem sym_d6_0_b31 : (match refineRange (Int.sub (1, -126).1 (0, 46).1) (Int.sub (1, -126).2 (0, 46).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (linSub (0, 46) (1, -126)) (0, 53) (linDouble (1, -126)) l h) = true := rfl
private theorem sym_d6_0_b23 : (match refineRange (Int.sub (0, 53).1 (1, -126).1) (Int.sub (0, 53).2 (1, -126).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (0, 46) (linDouble (0, 53)) (linSub (1, -126) (0, 53)) l h) = true := rfl
private theorem sym_d6_0_b32 : (match refineRange (Int.sub (1, -126).1 (0, 53).1) (Int.sub (1, -126).2 (0, 53).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_0 3 (0, 27) (0, 46) (linSub (0, 53) (1, -126)) (linDouble (1, -126)) l h) = true := rfl
private theorem sym_d6_0 : symSafe bst_d6_0 4 (0, 27) (0, 46) (0, 53) (1, -126) 473 none = true :=
  symSafe_succ_intro sym_d6_0_nz.1 sym_d6_0_nz.2.1 sym_d6_0_nz.2.2.1 sym_d6_0_nz.2.2.2
    sym_d6_0_b01 sym_d6_0_b10 sym_d6_0_b02 sym_d6_0_b20 sym_d6_0_b03 sym_d6_0_b30 sym_d6_0_b12 sym_d6_0_b21 sym_d6_0_b13 sym_d6_0_b31 sym_d6_0_b23 sym_d6_0_b32
private def bst_d6_1 : BST := (N 766 (N 595 (N 527 (N 498 (N 484 (N 478 (N 475 (N 474 (B 473) L) (N 477 (B 476) L)) (N 481 (N 480 (B 479) L) (N 483 (B 482) L))) (N 491 (N 487 (N 486 (B 485) L) (N 490 (B 488) L)) (N 494 (N 493 (B 492) L) (N 496 (B 495) L)))) (N 512 (N 504 (N 501 (N 500 (B 499) L) (N 503 (B 502) L)) (N 508 (N 506 (B 505) L) (N 511 (B 509) L))) (N 520 (N 516 (N 514 (B 513) L) (N 519 (B 517) L)) (N 524 (N 522 (B 521) L) (N 526 (B 525) L))))) (N 558 (N 543 (N 535 (N 532 (N 530 (B 529) L) (N 534 (B 533) L)) (N 539 (N 538 (B 537) L) (N 542 (B 540) L))) (N 550 (N 546 (N 545 (B 544) L) (N 548 (B 547) L)) (N 553 (N 552 (B 551) L) (N 555 (B 554) L)))) (N 578 (N 568 (N 563 (N 561 (B 559) L) (N 565 (B 564) L)) (N 573 (N 572 (B 570) L) (N 577 (B 576) L))) (N 589 (N 581 (N 580 (B 579) L) (N 586 (B 585) L)) (N 593 (N 592 (B 591) L) (B 594)))))) (N 685 (N 641 (N 620 (N 606 (N 602 (N 600 (B 598) L) (N 605 (B 604) L)) (N 614 (N 610 (B 608) L) (N 617 (B 615) L))) (N 630 (N 626 (N 624 (B 623) L) (N 628 (B 627) L)) (N 634 (N 633 (B 632) L) (N 637 (B 635) L)))) (N 665 (N 655 (N 647 (N 646 (B 643) L) (N 652 (B 651) L)) (N 658 (N 657 (B 656) L) (N 664 (B 662) L))) (N 676 (N 671 (N 669 (B 668) L) (N 673 (B 672) L)) (N 682 (N 678 (B 677) L) (N 684 (B 683) L))))) (N 728 (N 708 (N 696 (N 690 (N 689 (B 686) L) (N 693 (B 691) L)) (N 702 (N 698 (B 697) L) (N 707 (B 704) L))) (N 717 (N 712 (N 711 (B 710) L) (N 715 (B 714) L)) (N 723 (N 720 (B 719) L) (N 725 (B 724) L)))) (N 750 (N 740 (N 733 (N 732 (B 730) L) (N 738 (B 737) L)) (N 745 (N 744 (B 741) L) (N 749 (B 746) L))) (N 759 (N 754 (N 753 (B 752) L) (N 756 (B 755) L)) (N 762 (N 761 (B 760) L) (B 765))))))) (N 936 (N 844 (N 809 (N 788 (N 776 (N 772 (N 769 (B 767) L) (N 775 (B 774) L)) (N 781 (N 780 (B 777) L) (N 786 (B 782) L))) (N 802 (N 795 (N 793 (B 792) L) (N 801 (B 798) L)) (N 806 (N 804 (B 803) L) (N 808 (B 807) L)))) (N 828 (N 818 (N 812 (N 811 (B 810) L) (N 816 (B 814) L)) (N 823 (N 821 (B 819) L) (N 826 (B 824) L))) (N 836 (N 832 (N 830 (B 829) L) (N 834 (B 833) L)) (N 840 (N 838 (B 837) L) (N 842 (B 841) L))))) (N 876 (N 860 (N 852 (N 849 (N 846 (B 845) L) (N 851 (B 850) L)) (N 855 (N 854 (B 853) L) (N 858 (B 856) L))) (N 866 (N 863 (N 862 (B 861) L) (N 865 (B 864) L)) (N 872 (N 871 (B 870) L) (N 875 (B 874) L)))) (N 904 (N 891 (N 882 (N 879 (B 878) L) (N 887 (B 884) L)) (N 897 (N 893 (B 892) L) (N 902 (B 900) L))) (N 918 (N 910 (N 908 (B 905) L) (N 917 (B 913) L)) (N 930 (N 923 (B 921) L) (B 934)))))) (N 1565 (N 1367 (N 1111 (N 984 (N 949 (N 943 (B 942) L) (N 963 (B 956) L)) (N 1012 (N 1007 (B 1005) L) (N 1097 (B 1073) L))) (N 1305 (N 1241 (N 1172 (B 1137) L) (N 1292 (B 1276) L)) (N 1328 (N 1327 (B 1325) L) (N 1354 (B 1340) L)))) (N 1487 (N 1424 (N 1397 (N 1380 (B 1376) L) (N 1418 (B 1409) L)) (N 1460 (N 1444 (B 1439) L) (N 1466 (B 1461) L))) (N 1522 (N 1500 (N 1496 (B 1493) L) (N 1513 (B 1508) L)) (N 1548 (N 1535 (B 1528) L) (B 1562))))) (N 1689 (N 1632 (N 1606 (N 1580 (N 1577 (B 1570) L) (N 1604 (B 1591) L)) (N 1619 (N 1617 (B 1612) L) (N 1626 (B 1622) L))) (N 1661 (N 1648 (N 1643 (B 1640) L) (N 1658 (B 1656) L)) (N 1674 (N 1669 (B 1664) L) (N 1682 (B 1675) L)))) (N 3135 (N 1721 (N 1703 (N 1695 (B 1690) L) (N 1716 (B 1708) L)) (N 2679 (N 1745 (B 1724) L) (N 3015 (B 2927) L))) (N 3317 (N 3267 (N 3239 (B 3183) L) (N 3309 (B 3291) L)) (N 3351 (N 3343 (B 3330) L) (B 6626))))))))
private theorem sym_d6_1_nz : checkNz bst_d6_1 0 13 473 none = true ∧ checkNz bst_d6_1 0 21 473 none = true ∧ checkNz bst_d6_1 0 103 473 none = true ∧ checkNz bst_d6_1 1 (-137) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_1_b01 : (match refineRange (Int.sub (0, 13).1 (0, 21).1) (Int.sub (0, 13).2 (0, 21).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linDouble (0, 13)) (linSub (0, 21) (0, 13)) (0, 103) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b10 : (match refineRange (Int.sub (0, 21).1 (0, 13).1) (Int.sub (0, 21).2 (0, 13).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linSub (0, 13) (0, 21)) (linDouble (0, 21)) (0, 103) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b02 : (match refineRange (Int.sub (0, 13).1 (0, 103).1) (Int.sub (0, 13).2 (0, 103).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linDouble (0, 13)) (0, 21) (linSub (0, 103) (0, 13)) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b20 : (match refineRange (Int.sub (0, 103).1 (0, 13).1) (Int.sub (0, 103).2 (0, 13).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linSub (0, 13) (0, 103)) (0, 21) (linDouble (0, 103)) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b03 : (match refineRange (Int.sub (0, 13).1 (1, -137).1) (Int.sub (0, 13).2 (1, -137).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linDouble (0, 13)) (0, 21) (0, 103) (linSub (1, -137) (0, 13)) l h) = true := rfl
private theorem sym_d6_1_b30 : (match refineRange (Int.sub (1, -137).1 (0, 13).1) (Int.sub (1, -137).2 (0, 13).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (linSub (0, 13) (1, -137)) (0, 21) (0, 103) (linDouble (1, -137)) l h) = true := rfl
private theorem sym_d6_1_b12 : (match refineRange (Int.sub (0, 21).1 (0, 103).1) (Int.sub (0, 21).2 (0, 103).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (linDouble (0, 21)) (linSub (0, 103) (0, 21)) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b21 : (match refineRange (Int.sub (0, 103).1 (0, 21).1) (Int.sub (0, 103).2 (0, 21).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (linSub (0, 21) (0, 103)) (linDouble (0, 103)) (1, -137) l h) = true := rfl
private theorem sym_d6_1_b13 : (match refineRange (Int.sub (0, 21).1 (1, -137).1) (Int.sub (0, 21).2 (1, -137).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (linDouble (0, 21)) (0, 103) (linSub (1, -137) (0, 21)) l h) = true := rfl
private theorem sym_d6_1_b31 : (match refineRange (Int.sub (1, -137).1 (0, 21).1) (Int.sub (1, -137).2 (0, 21).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (linSub (0, 21) (1, -137)) (0, 103) (linDouble (1, -137)) l h) = true := rfl
private theorem sym_d6_1_b23 : (match refineRange (Int.sub (0, 103).1 (1, -137).1) (Int.sub (0, 103).2 (1, -137).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (0, 21) (linDouble (0, 103)) (linSub (1, -137) (0, 103)) l h) = true := rfl
private theorem sym_d6_1_b32 : (match refineRange (Int.sub (1, -137).1 (0, 103).1) (Int.sub (1, -137).2 (0, 103).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_1 3 (0, 13) (0, 21) (linSub (0, 103) (1, -137)) (linDouble (1, -137)) l h) = true := rfl
private theorem sym_d6_1 : symSafe bst_d6_1 4 (0, 13) (0, 21) (0, 103) (1, -137) 473 none = true :=
  symSafe_succ_intro sym_d6_1_nz.1 sym_d6_1_nz.2.1 sym_d6_1_nz.2.2.1 sym_d6_1_nz.2.2.2
    sym_d6_1_b01 sym_d6_1_b10 sym_d6_1_b02 sym_d6_1_b20 sym_d6_1_b03 sym_d6_1_b30 sym_d6_1_b12 sym_d6_1_b21 sym_d6_1_b13 sym_d6_1_b31 sym_d6_1_b23 sym_d6_1_b32
private def bst_d6_2 : BST := (N 821 (N 608 (N 542 (N 508 (N 491 (N 482 (N 477 (N 475 (N 474 (B 473) L) (B 476)) (N 480 (B 478) (B 481))) (N 486 (N 484 (B 483) (B 485)) (N 489 (B 488) (B 490)))) (N 500 (N 496 (N 493 (B 492) (B 494)) (N 498 (B 497) (B 499))) (N 504 (N 502 (B 501) (B 503)) (N 506 (B 505) (B 507))))) (N 526 (N 517 (N 513 (N 511 (B 510) (B 512)) (N 515 (B 514) (B 516))) (N 522 (N 520 (B 518) (B 521)) (N 524 (B 523) (B 525)))) (N 534 (N 530 (N 528 (B 527) (B 529)) (N 532 (B 531) (B 533))) (N 538 (N 536 (B 535) (B 537)) (N 540 (B 539) (B 541)))))) (N 576 (N 560 (N 551 (N 546 (N 544 (B 543) (B 545)) (N 549 (B 548) (B 550))) (N 556 (N 553 (B 552) (B 554)) (N 558 (B 557) (B 559)))) (N 568 (N 564 (N 562 (B 561) (B 563)) (N 566 (B 565) (B 567))) (N 572 (N 570 (B 569) (B 571)) (N 574 (B 573) (B 575))))) (N 592 (N 584 (N 580 (N 578 (B 577) (B 579)) (N 582 (B 581) (B 583))) (N 588 (N 586 (B 585) (B 587)) (N 590 (B 589) (B 591)))) (N 600 (N 596 (N 594 (B 593) (B 595)) (N 598 (B 597) (B 599))) (N 604 (N 602 (B 601) (B 603)) (N 606 (B 605) (B 607))))))) (N 675 (N 641 (N 624 (N 616 (N 612 (N 610 (B 609) (B 611)) (N 614 (B 613) (B 615))) (N 620 (N 618 (B 617) (B 619)) (N 622 (B 621) (B 623)))) (N 632 (N 628 (N 626 (B 625) (B 627)) (N 630 (B 629) (B 631))) (N 636 (N 634 (B 633) (B 635)) (N 638 (B 637) (B 640))))) (N 657 (N 649 (N 645 (N 643 (B 642) (B 644)) (N 647 (B 646) (B 648))) (N 653 (N 651 (B 650) (B 652)) (N 655 (B 654) (B 656)))) (N 666 (N 661 (N 659 (B 658) (B 660)) (N 664 (B 662) (B 665))) (N 671 (N 668 (B 667) (B 669)) (N 673 (B 672) (B 674)))))) (N 727 (N 694 (N 684 (N 680 (N 677 (B 676) (B 678)) (N 682 (B 681) (B 683))) (N 690 (N 686 (B 685) (B 689)) (N 692 (B 691) (B 693)))) (N 708 (N 702 (N 697 (B 695) (B 700)) (N 705 (B 704) (B 706))) (N 713 (N 711 (B 710) (B 712)) (N 721 (B 719) (B 724))))) (N 785 (N 746 (N 737 (N 729 (B 728) (B 736)) (N 744 (B 738) (B 745))) (N 770 (N 753 (B 752) (B 763)) (N 780 (B 774) (B 784)))) (N 804 (N 796 (N 787 (B 786) (B 794)) (N 801 (B 797) (B 803))) (N 814 (N 809 (B 806) (B 813)) (N 818 (B 817) (B 820)))))))) (N 1197 (N 1094 (N 1012 (N 929 (N 855 (N 838 (N 831 (N 828 (B 823) L) (B 834)) (N 848 (B 844) (B 852))) (N 881 (N 872 (B 860) (B 873)) (N 920 (B 908) (B 922)))) (N 986 (N 962 (N 942 (B 932) (B 945)) (N 978 (B 964) (B 980))) (N 996 (N 990 (B 988) (B 993)) (N 1001 (B 1000) (B 1009))))) (N 1061 (N 1042 (N 1024 (N 1020 (B 1018) (B 1022)) (N 1034 (B 1032) (B 1041))) (N 1054 (N 1048 (B 1044) (B 1050)) (N 1057 (B 1056) (B 1058)))) (N 1080 (N 1068 (N 1065 (B 1064) (B 1066)) (N 1073 (B 1070) (B 1074))) (N 1088 (N 1083 (B 1082) (B 1086)) (N 1090 (B 1089) (B 1092)))))) (N 1151 (N 1122 (N 1108 (N 1102 (N 1098 (B 1097) (B 1100)) (N 1106 (B 1105) (B 1107))) (N 1118 (N 1114 (B 1110) (B 1116)) (N 1120 (B 1119) (B 1121)))) (N 1136 (N 1129 (N 1125 (B 1124) (B 1128)) (N 1132 (B 1130) (B 1134))) (N 1145 (N 1141 (B 1137) (B 1142)) (N 1148 (B 1146) (B 1150))))) (N 1174 (N 1161 (N 1155 (N 1153 (B 1152) (B 1154)) (N 1159 (B 1158) (B 1160))) (N 1167 (N 1164 (B 1162) (B 1166)) (N 1169 (B 1168) (B 1170)))) (N 1185 (N 1178 (N 1176 (B 1175) (B 1177)) (N 1183 (B 1182) (B 1184))) (N 1191 (N 1187 (B 1186) (B 1188)) (N 1193 (B 1192) (B 1196))))))) (N 2172 (N 1243 (N 1216 (N 1207 (N 1202 (N 1200 (B 1198) (B 1201)) (N 1205 (B 1204) (B 1206))) (N 1211 (N 1209 (B 1208) (B 1210)) (N 1213 (B 1212) (B 1214)))) (N 1227 (N 1221 (N 1218 (B 1217) (B 1219)) (N 1225 (B 1222) (B 1226))) (N 1235 (N 1233 (B 1230) (B 1234)) (N 1241 (B 1236) (B 1242))))) (N 1598 (N 1265 (N 1251 (N 1249 (B 1244) (B 1250)) (N 1257 (B 1252) (B 1260))) (N 1311 (N 1277 (B 1268) (B 1294)) (N 1530 (B 1328) (B 1569)))) (N 2104 (N 2018 (N 1628 (B 1601) (B 1900)) (N 2036 (B 2033) (B 2082))) (N 2146 (N 2130 (B 2114) (B 2138)) (N 2154 (B 2153) (B 2161)))))) (N 2368 (N 2290 (N 2258 (N 2240 (N 2222 (B 2218) (B 2225)) (N 2256 (B 2250) (B 2257))) (N 2281 (N 2273 (B 2266) (B 2274)) (N 2286 (B 2282) (B 2289)))) (N 2342 (N 2321 (N 2318 (B 2308) (B 2320)) (N 2334 (B 2330) (B 2337))) (N 2353 (N 2350 (B 2345) (B 2352)) (N 2359 (B 2354) (B 2366))))) (N 2427 (N 2393 (N 2384 (N 2376 (B 2369) (B 2377)) (N 2386 (B 2385) (B 2389))) (N 2409 (N 2401 (B 2397) (B 2402)) (N 2417 (B 2410) (B 2418)))) (N 4710 (N 4513 (N 4234 (B 2444) (B 4506)) (N 4642 (B 4641) (B 4705))) (N 4761 (N 4744 (B 4737) (B 4753)) (N 4778 (B 4769) (B 9497)))))))))
private theorem sym_d6_2_nz : checkNz bst_d6_2 0 8 473 none = true ∧ checkNz bst_d6_2 0 17 473 none = true ∧ checkNz bst_d6_2 0 148 473 none = true ∧ checkNz bst_d6_2 1 (-173) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_2_b01 : (match refineRange (Int.sub (0, 8).1 (0, 17).1) (Int.sub (0, 8).2 (0, 17).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linDouble (0, 8)) (linSub (0, 17) (0, 8)) (0, 148) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b10 : (match refineRange (Int.sub (0, 17).1 (0, 8).1) (Int.sub (0, 17).2 (0, 8).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linSub (0, 8) (0, 17)) (linDouble (0, 17)) (0, 148) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b02 : (match refineRange (Int.sub (0, 8).1 (0, 148).1) (Int.sub (0, 8).2 (0, 148).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linDouble (0, 8)) (0, 17) (linSub (0, 148) (0, 8)) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b20 : (match refineRange (Int.sub (0, 148).1 (0, 8).1) (Int.sub (0, 148).2 (0, 8).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linSub (0, 8) (0, 148)) (0, 17) (linDouble (0, 148)) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b03 : (match refineRange (Int.sub (0, 8).1 (1, -173).1) (Int.sub (0, 8).2 (1, -173).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linDouble (0, 8)) (0, 17) (0, 148) (linSub (1, -173) (0, 8)) l h) = true := rfl
private theorem sym_d6_2_b30 : (match refineRange (Int.sub (1, -173).1 (0, 8).1) (Int.sub (1, -173).2 (0, 8).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (linSub (0, 8) (1, -173)) (0, 17) (0, 148) (linDouble (1, -173)) l h) = true := rfl
private theorem sym_d6_2_b12 : (match refineRange (Int.sub (0, 17).1 (0, 148).1) (Int.sub (0, 17).2 (0, 148).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (linDouble (0, 17)) (linSub (0, 148) (0, 17)) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b21 : (match refineRange (Int.sub (0, 148).1 (0, 17).1) (Int.sub (0, 148).2 (0, 17).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (linSub (0, 17) (0, 148)) (linDouble (0, 148)) (1, -173) l h) = true := rfl
private theorem sym_d6_2_b13 : (match refineRange (Int.sub (0, 17).1 (1, -173).1) (Int.sub (0, 17).2 (1, -173).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (linDouble (0, 17)) (0, 148) (linSub (1, -173) (0, 17)) l h) = true := rfl
private theorem sym_d6_2_b31 : (match refineRange (Int.sub (1, -173).1 (0, 17).1) (Int.sub (1, -173).2 (0, 17).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (linSub (0, 17) (1, -173)) (0, 148) (linDouble (1, -173)) l h) = true := rfl
private theorem sym_d6_2_b23 : (match refineRange (Int.sub (0, 148).1 (1, -173).1) (Int.sub (0, 148).2 (1, -173).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (0, 17) (linDouble (0, 148)) (linSub (1, -173) (0, 148)) l h) = true := rfl
private theorem sym_d6_2_b32 : (match refineRange (Int.sub (1, -173).1 (0, 148).1) (Int.sub (1, -173).2 (0, 148).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_2 3 (0, 8) (0, 17) (linSub (0, 148) (1, -173)) (linDouble (1, -173)) l h) = true := rfl
private theorem sym_d6_2 : symSafe bst_d6_2 4 (0, 8) (0, 17) (0, 148) (1, -173) 473 none = true :=
  symSafe_succ_intro sym_d6_2_nz.1 sym_d6_2_nz.2.1 sym_d6_2_nz.2.2.1 sym_d6_2_nz.2.2.2
    sym_d6_2_b01 sym_d6_2_b10 sym_d6_2_b02 sym_d6_2_b20 sym_d6_2_b03 sym_d6_2_b30 sym_d6_2_b12 sym_d6_2_b21 sym_d6_2_b13 sym_d6_2_b31 sym_d6_2_b23 sym_d6_2_b32
private def bst_d6_3 : BST := (N 800 (N 609 (N 542 (N 508 (N 491 (N 482 (N 478 (N 476 (N 474 (B 473) L) (B 477)) (N 480 (B 479) (B 481))) (N 486 (N 484 (B 483) (B 485)) (N 488 (B 487) (B 490)))) (N 499 (N 495 (N 493 (B 492) (B 494)) (N 497 (B 496) (B 498))) (N 504 (N 501 (B 500) (B 502)) (N 506 (B 505) (B 507))))) (N 524 (N 516 (N 512 (N 510 (B 509) (B 511)) (N 514 (B 513) (B 515))) (N 520 (N 518 (B 517) (B 519)) (N 522 (B 521) (B 523)))) (N 534 (N 529 (N 527 (B 525) (B 528)) (N 532 (B 530) (B 533))) (N 538 (N 536 (B 535) (B 537)) (N 540 (B 539) (B 541)))))) (N 577 (N 559 (N 550 (N 546 (N 544 (B 543) (B 545)) (N 548 (B 547) (B 549))) (N 555 (N 552 (B 551) (B 554)) (N 557 (B 556) (B 558)))) (N 568 (N 563 (N 561 (B 560) (B 562)) (N 565 (B 564) (B 566))) (N 572 (N 570 (B 569) (B 571)) (N 574 (B 573) (B 576))))) (N 593 (N 585 (N 581 (N 579 (B 578) (B 580)) (N 583 (B 582) (B 584))) (N 589 (N 587 (B 586) (B 588)) (N 591 (B 590) (B 592)))) (N 601 (N 597 (N 595 (B 594) (B 596)) (N 599 (B 598) (B 600))) (N 605 (N 603 (B 602) (B 604)) (N 607 (B 606) (B 608))))))) (N 698 (N 652 (N 628 (N 619 (N 615 (N 612 (N 611 (B 610) L) (B 614)) (N 617 (B 616) (B 618))) (N 624 (N 622 (B 620) (B 623)) (N 626 (B 625) (B 627)))) (N 638 (N 632 (N 630 (B 629) (B 631)) (N 634 (B 633) (B 636))) (N 646 (N 640 (B 639) (B 645)) (N 648 (B 647) (B 650))))) (N 674 (N 661 (N 657 (N 654 (B 653) (B 656)) (N 659 (B 658) (B 660))) (N 668 (N 666 (B 664) (B 667)) (N 672 (B 670) (B 673)))) (N 684 (N 679 (N 677 (B 675) (B 678)) (N 681 (B 680) (B 683))) (N 691 (N 687 (B 686) (B 688)) (N 695 (B 692) (B 697)))))) (N 744 (N 721 (N 709 (N 705 (N 701 (B 700) (B 702)) (N 707 (B 706) (B 708))) (N 715 (N 713 (B 712) (B 714)) (N 719 (B 716) (B 720)))) (N 732 (N 727 (N 723 (B 722) (B 726)) (N 729 (B 728) (B 730))) (N 737 (N 735 (B 733) (B 736)) (N 742 (B 740) (B 743))))) (N 771 (N 757 (N 750 (N 748 (B 746) (B 749)) (N 755 (B 751) (B 756))) (N 764 (N 761 (B 758) (B 762)) (N 766 (B 765) (B 770)))) (N 787 (N 779 (N 774 (B 772) (B 778)) (N 785 (B 781) (B 786))) (N 793 (N 789 (B 788) (B 790)) (N 796 (B 795) (B 799)))))))) (N 1112 (N 938 (N 860 (N 823 (N 811 (N 806 (N 803 (N 802 (B 801) L) (B 804)) (N 809 (B 807) (B 810))) (N 816 (N 814 (B 813) (B 815)) (N 818 (B 817) (B 821)))) (N 846 (N 832 (N 827 (B 825) (B 828)) (N 839 (B 835) (B 845))) (N 853 (N 850 (B 849) (B 852)) (N 856 (B 854) (B 857))))) (N 901 (N 891 (N 876 (N 871 (B 867) (B 874)) (N 878 (B 877) (B 880))) (N 897 (N 894 (B 892) (B 895)) (N 899 (B 898) (B 900)))) (N 916 (N 908 (N 905 (B 903) (B 906)) (N 912 (B 911) (B 913))) (N 924 (N 920 (B 918) (B 922)) (N 926 (B 925) (B 927)))))) (N 1032 (N 990 (N 965 (N 954 (N 941 (B 940) (B 947)) (N 960 (B 958) (B 961))) (N 986 (N 974 (B 966) (B 980)) (N 988 (B 987) (B 989)))) (N 1010 (N 996 (N 993 (B 991) (B 994)) (N 1003 (B 1001) (B 1008))) (N 1022 (N 1017 (B 1014) (B 1021)) (N 1029 (B 1028) (B 1030))))) (N 1074 (N 1056 (N 1042 (N 1036 (B 1035) (B 1038)) (N 1052 (B 1049) (B 1054))) (N 1063 (N 1058 (B 1057) (B 1059)) (N 1070 (B 1066) (B 1072)))) (N 1090 (N 1080 (N 1078 (B 1077) (B 1079)) (N 1086 (B 1081) (B 1087))) (N 1101 (N 1094 (B 1092) (B 1100)) (N 1105 (B 1102) (B 1108))))))) (N 1449 (N 1248 (N 1163 (N 1130 (N 1121 (N 1116 (B 1115) (B 1119)) (N 1123 (B 1122) (B 1126))) (N 1147 (N 1141 (B 1133) (B 1145)) (N 1154 (B 1152) (B 1161)))) (N 1188 (N 1169 (N 1167 (B 1166) (B 1168)) (N 1182 (B 1175) (B 1183))) (N 1197 (N 1190 (B 1189) (B 1192)) (N 1234 (B 1208) (B 1236))))) (N 1351 (N 1295 (N 1264 (N 1255 (B 1250) (B 1257)) (N 1288 (B 1276) (B 1290))) (N 1318 (N 1301 (B 1297) (B 1304)) (N 1341 (B 1326) (B 1346)))) (N 1407 (N 1379 (N 1368 (B 1364) (B 1378)) (N 1393 (B 1382) (B 1400))) (N 1431 (N 1424 (B 1410) (B 1427)) (N 1435 (B 1432) (B 1438)))))) (N 2068 (N 1521 (N 1483 (N 1463 (N 1456 (B 1455) (B 1460)) (N 1476 (B 1469) (B 1477))) (N 1505 (N 1491 (B 1484) (B 1498)) (N 1516 (B 1512) (B 1519)))) (N 1699 (N 1572 (N 1558 (B 1544) (B 1565)) (N 1617 (B 1610) (B 1632))) (N 1963 (N 1843 (B 1806) (B 1917)) (N 2019 (B 1973) (B 2023))))) (N 2329 (N 2180 (N 2151 (N 2124 (B 2107) (B 2135)) (N 2166 (B 2152) (B 2173))) (N 2233 (N 2195 (B 2191) (B 2219)) (N 2247 (B 2240) (B 2262)))) (N 2901 (N 2817 (N 2705 (B 2453) (B 2721)) (N 2873 (B 2855) (B 2900))) (N 2989 (N 2922 (B 2915) (B 2929)) (N 4384 (B 4317) (B 5770)))))))))
private theorem sym_d6_3_nz : checkNz bst_d6_3 0 7 473 none = true ∧ checkNz bst_d6_3 0 67 473 none = true ∧ checkNz bst_d6_3 0 89 473 none = true ∧ checkNz bst_d6_3 1 (-163) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_3_b01 : (match refineRange (Int.sub (0, 7).1 (0, 67).1) (Int.sub (0, 7).2 (0, 67).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linDouble (0, 7)) (linSub (0, 67) (0, 7)) (0, 89) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b10 : (match refineRange (Int.sub (0, 67).1 (0, 7).1) (Int.sub (0, 67).2 (0, 7).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linSub (0, 7) (0, 67)) (linDouble (0, 67)) (0, 89) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b02 : (match refineRange (Int.sub (0, 7).1 (0, 89).1) (Int.sub (0, 7).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linDouble (0, 7)) (0, 67) (linSub (0, 89) (0, 7)) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b20 : (match refineRange (Int.sub (0, 89).1 (0, 7).1) (Int.sub (0, 89).2 (0, 7).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linSub (0, 7) (0, 89)) (0, 67) (linDouble (0, 89)) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b03 : (match refineRange (Int.sub (0, 7).1 (1, -163).1) (Int.sub (0, 7).2 (1, -163).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linDouble (0, 7)) (0, 67) (0, 89) (linSub (1, -163) (0, 7)) l h) = true := rfl
private theorem sym_d6_3_b30 : (match refineRange (Int.sub (1, -163).1 (0, 7).1) (Int.sub (1, -163).2 (0, 7).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (linSub (0, 7) (1, -163)) (0, 67) (0, 89) (linDouble (1, -163)) l h) = true := rfl
private theorem sym_d6_3_b12 : (match refineRange (Int.sub (0, 67).1 (0, 89).1) (Int.sub (0, 67).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (linDouble (0, 67)) (linSub (0, 89) (0, 67)) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b21 : (match refineRange (Int.sub (0, 89).1 (0, 67).1) (Int.sub (0, 89).2 (0, 67).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (linSub (0, 67) (0, 89)) (linDouble (0, 89)) (1, -163) l h) = true := rfl
private theorem sym_d6_3_b13 : (match refineRange (Int.sub (0, 67).1 (1, -163).1) (Int.sub (0, 67).2 (1, -163).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (linDouble (0, 67)) (0, 89) (linSub (1, -163) (0, 67)) l h) = true := rfl
private theorem sym_d6_3_b31 : (match refineRange (Int.sub (1, -163).1 (0, 67).1) (Int.sub (1, -163).2 (0, 67).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (linSub (0, 67) (1, -163)) (0, 89) (linDouble (1, -163)) l h) = true := rfl
private theorem sym_d6_3_b23 : (match refineRange (Int.sub (0, 89).1 (1, -163).1) (Int.sub (0, 89).2 (1, -163).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (0, 67) (linDouble (0, 89)) (linSub (1, -163) (0, 89)) l h) = true := rfl
private theorem sym_d6_3_b32 : (match refineRange (Int.sub (1, -163).1 (0, 89).1) (Int.sub (1, -163).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_3 3 (0, 7) (0, 67) (linSub (0, 89) (1, -163)) (linDouble (1, -163)) l h) = true := rfl
private theorem sym_d6_3 : symSafe bst_d6_3 4 (0, 7) (0, 67) (0, 89) (1, -163) 473 none = true :=
  symSafe_succ_intro sym_d6_3_nz.1 sym_d6_3_nz.2.1 sym_d6_3_nz.2.2.1 sym_d6_3_nz.2.2.2
    sym_d6_3_b01 sym_d6_3_b10 sym_d6_3_b02 sym_d6_3_b20 sym_d6_3_b03 sym_d6_3_b30 sym_d6_3_b12 sym_d6_3_b21 sym_d6_3_b13 sym_d6_3_b31 sym_d6_3_b23 sym_d6_3_b32
private def bst_d6_4 : BST := (N 806 (N 636 (N 559 (N 514 (N 493 (N 482 (N 477 (N 475 (N 474 (B 473) L) (B 476)) (N 480 (N 479 (B 478) L) (B 481))) (N 488 (N 485 (N 484 (B 483) L) (B 486)) (N 490 (B 489) (B 492)))) (N 504 (N 499 (N 496 (N 495 (B 494) L) (B 498)) (N 502 (N 501 (B 500) L) (B 503))) (N 510 (N 508 (N 506 (B 505) L) (B 509)) (N 512 (B 511) (B 513))))) (N 540 (N 526 (N 519 (N 517 (N 516 (B 515) L) (B 518)) (N 522 (N 521 (B 520) L) (B 524))) (N 536 (N 532 (N 528 (B 527) L) (B 535)) (N 538 (B 537) (B 539)))) (N 550 (N 546 (N 543 (N 542 (B 541) L) (B 544)) (N 548 (B 547) (B 549))) (N 555 (N 553 (N 552 (B 551) L) (B 554)) (N 557 (B 556) (B 558)))))) (N 597 (N 578 (N 569 (N 564 (N 562 (N 561 (B 560) L) (B 563)) (N 567 (N 566 (B 565) L) (B 568))) (N 574 (N 572 (N 571 (B 570) L) (B 573)) (N 576 (B 575) (B 577)))) (N 587 (N 583 (N 581 (N 580 (B 579) L) (B 582)) (N 585 (B 584) (B 586))) (N 593 (N 591 (N 590 (B 588) L) (B 592)) (N 595 (B 594) (B 596))))) (N 617 (N 608 (N 603 (N 600 (N 599 (B 598) L) (B 602)) (N 606 (N 605 (B 604) L) (B 607))) (N 613 (N 611 (N 610 (B 609) L) (B 612)) (N 615 (B 614) (B 616)))) (N 626 (N 622 (N 620 (N 619 (B 618) L) (B 621)) (N 624 (B 623) (B 625))) (N 632 (N 630 (N 628 (B 627) L) (B 631)) (N 634 (B 633) (B 635))))))) (N 719 (N 675 (N 655 (N 646 (N 641 (N 639 (N 638 (B 637) L) (B 640)) (N 644 (N 643 (B 642) L) (B 645))) (N 651 (N 649 (N 648 (B 647) L) (B 650)) (N 653 (B 652) (B 654)))) (N 664 (N 660 (N 658 (N 657 (B 656) L) (B 659)) (N 662 (B 661) (B 663))) (N 670 (N 668 (N 667 (B 665) L) (B 669)) (N 673 (B 672) (B 674))))) (N 697 (N 686 (N 681 (N 678 (N 677 (B 676) L) (B 680)) (N 684 (N 683 (B 682) L) (B 685))) (N 693 (N 690 (N 689 (B 688) L) (B 692)) (N 695 (B 694) (B 696)))) (N 710 (N 705 (N 701 (N 700 (B 698) L) (B 704)) (N 708 (B 706) (B 709))) (N 715 (N 713 (N 712 (B 711) L) (B 714)) (N 717 (B 716) (B 718)))))) (N 758 (N 738 (N 729 (N 724 (N 722 (N 721 (B 720) L) (B 723)) (N 727 (N 726 (B 725) L) (B 728))) (N 734 (N 732 (N 731 (B 730) L) (B 733)) (N 736 (B 735) (B 737)))) (N 748 (N 743 (N 741 (N 740 (B 739) L) (B 742)) (N 746 (B 745) (B 747))) (N 754 (N 751 (N 750 (B 749) L) (B 753)) (N 756 (B 755) (B 757))))) (N 782 (N 770 (N 764 (N 762 (N 761 (B 759) L) (B 763)) (N 767 (N 766 (B 765) L) (B 768))) (N 776 (N 774 (N 772 (B 771) L) (B 775)) (N 779 (B 778) (B 781)))) (N 793 (N 788 (N 786 (N 785 (B 783) L) (B 787)) (N 791 (B 790) (B 792))) (N 800 (N 796 (N 795 (B 794) L) (B 798)) (N 804 (B 802) (B 805)))))))) (N 1250 (N 954 (N 872 (N 836 (N 822 (N 814 (N 810 (N 808 (B 807) L) (B 812)) (N 820 (N 818 (B 816) L) (B 821))) (N 831 (N 829 (N 828 (B 824) L) (B 830)) (N 833 (B 832) (B 835)))) (N 852 (N 846 (N 842 (N 838 (B 837) L) (B 844)) (N 850 (N 848 (B 847) L) (B 851))) (N 864 (N 858 (N 856 (B 854) L) (B 860)) (N 868 (B 867) (B 870))))) (N 916 (N 895 (N 883 (N 880 (N 876 (B 874) L) (B 882)) (N 891 (N 887 (B 884) L) (B 894))) (N 906 (N 900 (N 899 (B 896) L) (B 902)) (N 911 (B 910) (B 915)))) (N 935 (N 927 (N 924 (N 922 (B 917) L) (B 925)) (N 929 (B 928) (B 932))) (N 943 (N 939 (N 938 (B 936) L) (B 942)) (N 948 (B 946) (B 950)))))) (N 1164 (N 1062 (N 1016 (N 980 (N 964 (N 960 (B 956) L) (B 972)) (N 1000 (N 988 (B 984) L) (B 1014))) (N 1030 (N 1028 (N 1026 (B 1024) L) (B 1029)) (N 1046 (B 1032) (B 1052)))) (N 1116 (N 1086 (N 1074 (N 1073 (B 1070) L) (B 1078)) (N 1102 (B 1095) (B 1106))) (N 1158 (N 1151 (N 1150 (B 1120) L) (B 1155)) (N 1162 (B 1161) (B 1163))))) (N 1221 (N 1199 (N 1184 (N 1182 (N 1179 (B 1174) L) (B 1183)) (N 1190 (N 1187 (B 1186) L) (B 1192))) (N 1212 (N 1208 (N 1207 (B 1202) L) (B 1211)) (N 1215 (B 1214) (B 1218)))) (N 1239 (N 1227 (N 1225 (N 1224 (B 1222) L) (B 1226)) (N 1234 (B 1230) (B 1235))) (N 1244 (N 1242 (N 1241 (B 1240) L) (B 1243)) (N 1248 (B 1246) (B 1249))))))) (N 1478 (N 1337 (N 1274 (N 1262 (N 1256 (N 1254 (N 1252 (B 1251) L) (B 1255)) (N 1260 (N 1259 (B 1257) L) (B 1261))) (N 1270 (N 1267 (N 1265 (B 1263) L) (B 1268)) (N 1272 (B 1271) (B 1273)))) (N 1296 (N 1284 (N 1278 (N 1276 (B 1275) L) (B 1281)) (N 1289 (B 1285) (B 1294))) (N 1324 (N 1317 (N 1313 (B 1305) L) (B 1321)) (N 1329 (B 1326) (B 1333))))) (N 1416 (N 1353 (N 1345 (N 1341 (N 1340 (B 1339) L) (B 1343)) (N 1350 (N 1349 (B 1348) L) (B 1352))) (N 1386 (N 1370 (N 1368 (B 1356) L) (B 1374)) (N 1400 (B 1390) (B 1402)))) (N 1438 (N 1428 (N 1424 (N 1422 (B 1418) L) (B 1426)) (N 1432 (B 1430) (B 1434))) (N 1454 (N 1450 (N 1446 (B 1439) L) (B 1452)) (N 1470 (B 1467) (B 1473)))))) (N 2322 (N 1530 (N 1502 (N 1491 (N 1483 (N 1482 (B 1480) L) (B 1486)) (N 1498 (N 1495 (B 1494) L) (B 1499))) (N 1514 (N 1508 (N 1506 (B 1504) L) (B 1510)) (N 1519 (B 1518) (B 1524)))) (N 1608 (N 1572 (N 1556 (N 1545 (B 1532) L) (B 1562)) (N 1584 (B 1580) (B 1588))) (N 1740 (N 1662 (N 1660 (B 1651) L) (B 1679)) (N 1760 (B 1757) (B 1966))))) (N 2589 (N 2500 (N 2451 (N 2391 (N 2384 (B 2346) L) (B 2434)) (N 2483 (N 2478 (B 2465) L) (B 2499))) (N 2529 (N 2515 (N 2511 (B 2507) L) (B 2522)) (N 2577 (B 2561) (B 2585)))) (N 2918 (N 2806 (N 2678 (N 2600 (B 2593) L) (B 2696)) (N 2870 (B 2852) (B 2902))) (N 3008 (N 2930 (N 2926 (B 2919) L) (B 2934)) (N 5085 (B 5007) (B 5778)))))))))
private theorem sym_d6_4_nz : checkNz bst_d6_4 0 4 473 none = true ∧ checkNz bst_d6_4 0 78 473 none = true ∧ checkNz bst_d6_4 0 89 473 none = true ∧ checkNz bst_d6_4 1 (-171) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_4_b01 : (match refineRange (Int.sub (0, 4).1 (0, 78).1) (Int.sub (0, 4).2 (0, 78).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linDouble (0, 4)) (linSub (0, 78) (0, 4)) (0, 89) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b10 : (match refineRange (Int.sub (0, 78).1 (0, 4).1) (Int.sub (0, 78).2 (0, 4).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linSub (0, 4) (0, 78)) (linDouble (0, 78)) (0, 89) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b02 : (match refineRange (Int.sub (0, 4).1 (0, 89).1) (Int.sub (0, 4).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linDouble (0, 4)) (0, 78) (linSub (0, 89) (0, 4)) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b20 : (match refineRange (Int.sub (0, 89).1 (0, 4).1) (Int.sub (0, 89).2 (0, 4).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linSub (0, 4) (0, 89)) (0, 78) (linDouble (0, 89)) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b03 : (match refineRange (Int.sub (0, 4).1 (1, -171).1) (Int.sub (0, 4).2 (1, -171).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linDouble (0, 4)) (0, 78) (0, 89) (linSub (1, -171) (0, 4)) l h) = true := rfl
private theorem sym_d6_4_b30 : (match refineRange (Int.sub (1, -171).1 (0, 4).1) (Int.sub (1, -171).2 (0, 4).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (linSub (0, 4) (1, -171)) (0, 78) (0, 89) (linDouble (1, -171)) l h) = true := rfl
private theorem sym_d6_4_b12 : (match refineRange (Int.sub (0, 78).1 (0, 89).1) (Int.sub (0, 78).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (linDouble (0, 78)) (linSub (0, 89) (0, 78)) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b21 : (match refineRange (Int.sub (0, 89).1 (0, 78).1) (Int.sub (0, 89).2 (0, 78).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (linSub (0, 78) (0, 89)) (linDouble (0, 89)) (1, -171) l h) = true := rfl
private theorem sym_d6_4_b13 : (match refineRange (Int.sub (0, 78).1 (1, -171).1) (Int.sub (0, 78).2 (1, -171).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (linDouble (0, 78)) (0, 89) (linSub (1, -171) (0, 78)) l h) = true := rfl
private theorem sym_d6_4_b31 : (match refineRange (Int.sub (1, -171).1 (0, 78).1) (Int.sub (1, -171).2 (0, 78).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (linSub (0, 78) (1, -171)) (0, 89) (linDouble (1, -171)) l h) = true := rfl
private theorem sym_d6_4_b23 : (match refineRange (Int.sub (0, 89).1 (1, -171).1) (Int.sub (0, 89).2 (1, -171).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (0, 78) (linDouble (0, 89)) (linSub (1, -171) (0, 89)) l h) = true := rfl
private theorem sym_d6_4_b32 : (match refineRange (Int.sub (1, -171).1 (0, 89).1) (Int.sub (1, -171).2 (0, 89).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_4 3 (0, 4) (0, 78) (linSub (0, 89) (1, -171)) (linDouble (1, -171)) l h) = true := rfl
private theorem sym_d6_4 : symSafe bst_d6_4 4 (0, 4) (0, 78) (0, 89) (1, -171) 473 none = true :=
  symSafe_succ_intro sym_d6_4_nz.1 sym_d6_4_nz.2.1 sym_d6_4_nz.2.2.1 sym_d6_4_nz.2.2.2
    sym_d6_4_b01 sym_d6_4_b10 sym_d6_4_b02 sym_d6_4_b20 sym_d6_4_b03 sym_d6_4_b30 sym_d6_4_b12 sym_d6_4_b21 sym_d6_4_b13 sym_d6_4_b31 sym_d6_4_b23 sym_d6_4_b32
private def bst_d6_5 : BST := (N 715 (N 584 (N 527 (N 499 (N 486 (N 479 (N 476 (N 474 (B 473) (B 475)) (N 478 (B 477) L)) (N 483 (N 481 (B 480) (B 482)) (N 485 (B 484) L))) (N 493 (N 490 (N 488 (B 487) (B 489)) (N 492 (B 491) L)) (N 496 (N 495 (B 494) L) (N 498 (B 497) L)))) (N 513 (N 506 (N 503 (N 501 (B 500) (B 502)) (N 505 (B 504) L)) (N 510 (N 508 (B 507) (B 509)) (N 512 (B 511) L))) (N 520 (N 517 (N 515 (B 514) (B 516)) (N 519 (B 518) L)) (N 523 (N 522 (B 521) L) (N 526 (B 525) L))))) (N 555 (N 542 (N 534 (N 531 (N 529 (B 528) (B 530)) (N 533 (B 532) L)) (N 539 (N 537 (B 536) (B 538)) (N 541 (B 540) L))) (N 549 (N 546 (N 544 (B 543) (B 545)) (N 548 (B 547) L)) (N 552 (N 551 (B 550) L) (N 554 (B 553) L)))) (N 571 (N 564 (N 559 (N 557 (B 556) (B 558)) (N 563 (B 562) L)) (N 568 (N 566 (B 565) (B 567)) (N 570 (B 569) L))) (N 578 (N 575 (N 573 (B 572) (B 574)) (N 577 (B 576) L)) (N 581 (N 580 (B 579) L) (N 583 (B 582) L)))))) (N 648 (N 615 (N 601 (N 591 (N 588 (N 586 (B 585) (B 587)) (N 590 (B 589) L)) (N 597 (N 595 (B 592) (B 596)) (N 600 (B 599) L))) (N 608 (N 605 (N 603 (B 602) (B 604)) (N 607 (B 606) L)) (N 611 (N 610 (B 609) L) (N 613 (B 612) L)))) (N 631 (N 623 (N 619 (N 617 (B 616) (B 618)) (N 621 (B 620) L)) (N 628 (N 625 (B 624) (B 626)) (N 630 (B 629) L))) (N 640 (N 636 (N 634 (B 632) (B 635)) (N 639 (B 638) L)) (N 645 (N 644 (B 641) L) (N 647 (B 646) L))))) (N 681 (N 665 (N 657 (N 654 (N 652 (B 650) (B 653)) (N 656 (B 655) L)) (N 661 (N 659 (B 658) (B 660)) (N 663 (B 662) L))) (N 673 (N 669 (N 667 (B 666) (B 668)) (N 672 (B 671) L)) (N 677 (N 676 (B 674) L) (N 680 (B 678) L)))) (N 696 (N 689 (N 685 (N 683 (B 682) (B 684)) (N 688 (B 686) L)) (N 692 (N 691 (B 690) L) (N 694 (B 693) L))) (N 705 (N 702 (N 700 (B 698) (B 701)) (N 704 (B 703) L)) (N 710 (N 709 (B 706) L) (N 714 (B 713) L))))))) (N 1045 (N 812 (N 755 (N 733 (N 724 (N 721 (N 718 (B 716) (B 719)) (N 723 (B 722) L)) (N 729 (N 727 (B 726) (B 728)) (N 731 (B 730) L))) (N 743 (N 739 (N 735 (B 734) (B 737)) (N 742 (B 740) L)) (N 750 (N 749 (B 746) L) (N 754 (B 751) L)))) (N 776 (N 767 (N 760 (N 757 (B 756) (B 759)) (N 766 (B 764) L)) (N 772 (N 769 (B 768) (B 770)) (N 775 (B 773) L))) (N 801 (N 783 (N 780 (B 779) (B 782)) (N 793 (B 787) L)) (N 805 (N 803 (B 802) L) (N 811 (B 809) L))))) (N 887 (N 848 (N 830 (N 817 (N 815 (B 813) (B 816)) (N 821 (B 820) L)) (N 844 (N 838 (B 834) (B 839)) (N 847 (B 846) L))) (N 867 (N 854 (N 851 (B 850) (B 853)) (N 862 (B 859) L)) (N 880 (N 876 (B 872) L) (N 882 (B 881) L)))) (N 976 (N 925 (N 905 (N 902 (B 900) (B 904)) (N 924 (B 913) L)) (N 941 (N 935 (B 933) L) (N 965 (B 961) L))) (N 1017 (N 995 (N 991 (B 982) (B 992)) (N 1015 (B 1001) L)) (N 1037 (N 1034 (B 1028) L) (N 1044 (B 1042) L)))))) (N 1259 (N 1139 (N 1102 (N 1069 (N 1065 (N 1060 (B 1059) (B 1061)) (N 1067 (B 1066) L)) (N 1079 (N 1075 (B 1073) (B 1077)) (N 1093 (B 1086) L))) (N 1123 (N 1110 (N 1106 (B 1103) (B 1108)) (N 1119 (B 1111) L)) (N 1133 (N 1127 (B 1124) L) (N 1136 (B 1135) L)))) (N 1198 (N 1172 (N 1152 (N 1143 (B 1140) (B 1149)) (N 1169 (B 1160) L)) (N 1189 (N 1185 (B 1176) (B 1187)) (N 1197 (B 1190) L))) (N 1226 (N 1218 (N 1209 (B 1207) (B 1217)) (N 1223 (B 1222) L)) (N 1251 (N 1235 (B 1227) L) (N 1256 (B 1255) L))))) (N 1408 (N 1323 (N 1292 (N 1268 (N 1263 (B 1260) (B 1264)) (N 1274 (B 1272) L)) (N 1306 (N 1297 (B 1296) (B 1301)) (N 1322 (B 1321) L))) (N 1366 (N 1338 (N 1330 (B 1329) (B 1334)) (N 1354 (B 1345) L)) (N 1375 (N 1371 (B 1367) L) (N 1404 (B 1400) L)))) (N 2339 (N 2043 (N 1451 (N 1433 (B 1409) (B 1445)) (N 1575 (B 1529) L)) (N 2162 (N 2129 (B 2103) L) (N 2228 (B 2195) L))) (N 2561 (N 2480 (N 2406 (B 2367) (B 2443)) (N 2499 (B 2487) L)) (N 2631 (N 2598 (B 2565) L) (N 5126 (B 2635) L))))))))
private theorem sym_d6_5_nz : checkNz bst_d6_5 0 33 473 none = true ∧ checkNz bst_d6_5 0 37 473 none = true ∧ checkNz bst_d6_5 0 79 473 none = true ∧ checkNz bst_d6_5 1 (-149) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_5_b01 : (match refineRange (Int.sub (0, 33).1 (0, 37).1) (Int.sub (0, 33).2 (0, 37).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linDouble (0, 33)) (linSub (0, 37) (0, 33)) (0, 79) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b10 : (match refineRange (Int.sub (0, 37).1 (0, 33).1) (Int.sub (0, 37).2 (0, 33).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linSub (0, 33) (0, 37)) (linDouble (0, 37)) (0, 79) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b02 : (match refineRange (Int.sub (0, 33).1 (0, 79).1) (Int.sub (0, 33).2 (0, 79).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linDouble (0, 33)) (0, 37) (linSub (0, 79) (0, 33)) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b20 : (match refineRange (Int.sub (0, 79).1 (0, 33).1) (Int.sub (0, 79).2 (0, 33).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linSub (0, 33) (0, 79)) (0, 37) (linDouble (0, 79)) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b03 : (match refineRange (Int.sub (0, 33).1 (1, -149).1) (Int.sub (0, 33).2 (1, -149).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linDouble (0, 33)) (0, 37) (0, 79) (linSub (1, -149) (0, 33)) l h) = true := rfl
private theorem sym_d6_5_b30 : (match refineRange (Int.sub (1, -149).1 (0, 33).1) (Int.sub (1, -149).2 (0, 33).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (linSub (0, 33) (1, -149)) (0, 37) (0, 79) (linDouble (1, -149)) l h) = true := rfl
private theorem sym_d6_5_b12 : (match refineRange (Int.sub (0, 37).1 (0, 79).1) (Int.sub (0, 37).2 (0, 79).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (linDouble (0, 37)) (linSub (0, 79) (0, 37)) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b21 : (match refineRange (Int.sub (0, 79).1 (0, 37).1) (Int.sub (0, 79).2 (0, 37).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (linSub (0, 37) (0, 79)) (linDouble (0, 79)) (1, -149) l h) = true := rfl
private theorem sym_d6_5_b13 : (match refineRange (Int.sub (0, 37).1 (1, -149).1) (Int.sub (0, 37).2 (1, -149).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (linDouble (0, 37)) (0, 79) (linSub (1, -149) (0, 37)) l h) = true := rfl
private theorem sym_d6_5_b31 : (match refineRange (Int.sub (1, -149).1 (0, 37).1) (Int.sub (1, -149).2 (0, 37).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (linSub (0, 37) (1, -149)) (0, 79) (linDouble (1, -149)) l h) = true := rfl
private theorem sym_d6_5_b23 : (match refineRange (Int.sub (0, 79).1 (1, -149).1) (Int.sub (0, 79).2 (1, -149).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (0, 37) (linDouble (0, 79)) (linSub (1, -149) (0, 79)) l h) = true := rfl
private theorem sym_d6_5_b32 : (match refineRange (Int.sub (1, -149).1 (0, 79).1) (Int.sub (1, -149).2 (0, 79).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_5 3 (0, 33) (0, 37) (linSub (0, 79) (1, -149)) (linDouble (1, -149)) l h) = true := rfl
private theorem sym_d6_5 : symSafe bst_d6_5 4 (0, 33) (0, 37) (0, 79) (1, -149) 473 none = true :=
  symSafe_succ_intro sym_d6_5_nz.1 sym_d6_5_nz.2.1 sym_d6_5_nz.2.2.1 sym_d6_5_nz.2.2.2
    sym_d6_5_b01 sym_d6_5_b10 sym_d6_5_b02 sym_d6_5_b20 sym_d6_5_b03 sym_d6_5_b30 sym_d6_5_b12 sym_d6_5_b21 sym_d6_5_b13 sym_d6_5_b31 sym_d6_5_b23 sym_d6_5_b32
private def bst_d6_6 : BST := (N 791 (N 611 (N 538 (N 505 (N 489 (N 481 (N 477 (N 475 (N 474 (B 473) L) (B 476)) (N 479 (B 478) (B 480))) (N 485 (N 483 (B 482) (B 484)) (N 487 (B 486) (B 488)))) (N 497 (N 493 (N 491 (B 490) (B 492)) (N 495 (B 494) (B 496))) (N 501 (N 499 (B 498) (B 500)) (N 503 (B 502) (B 504))))) (N 522 (N 513 (N 509 (N 507 (B 506) (B 508)) (N 511 (B 510) (B 512))) (N 517 (N 515 (B 514) (B 516)) (N 519 (B 518) (B 521)))) (N 530 (N 526 (N 524 (B 523) (B 525)) (N 528 (B 527) (B 529))) (N 534 (N 532 (B 531) (B 533)) (N 536 (B 535) (B 537)))))) (N 573 (N 557 (N 548 (N 544 (N 542 (N 541 (B 540) L) (B 543)) (N 546 (B 545) (B 547))) (N 553 (N 551 (B 550) (B 552)) (N 555 (B 554) (B 556)))) (N 565 (N 561 (N 559 (B 558) (B 560)) (N 563 (B 562) (B 564))) (N 569 (N 567 (B 566) (B 568)) (N 571 (B 570) (B 572))))) (N 591 (N 582 (N 577 (N 575 (B 574) (B 576)) (N 580 (B 578) (B 581))) (N 586 (N 584 (B 583) (B 585)) (N 588 (B 587) (B 589)))) (N 601 (N 595 (N 593 (B 592) (B 594)) (N 597 (B 596) (B 600))) (N 605 (N 603 (B 602) (B 604)) (N 609 (B 608) (B 610))))))) (N 700 (N 652 (N 632 (N 622 (N 618 (N 614 (N 613 (B 612) L) (B 615)) (N 620 (B 619) (B 621))) (N 626 (N 624 (B 623) (B 625)) (N 630 (B 627) (B 631)))) (N 642 (N 637 (N 634 (B 633) (B 635)) (N 640 (B 639) (B 641))) (N 648 (N 645 (B 644) (B 647)) (N 650 (B 649) (B 651))))) (N 675 (N 662 (N 657 (N 654 (B 653) (B 655)) (N 660 (B 659) (B 661))) (N 669 (N 665 (B 664) (B 667)) (N 672 (B 670) (B 674)))) (N 688 (N 680 (N 678 (B 676) (B 679)) (N 685 (B 682) (B 687))) (N 692 (N 690 (B 689) (B 691)) (N 697 (B 695) (B 698)))))) (N 747 (N 724 (N 714 (N 708 (N 705 (B 704) (B 706)) (N 711 (B 710) (B 712))) (N 718 (N 716 (B 715) (B 717)) (N 721 (B 720) (B 722)))) (N 737 (N 728 (N 726 (B 725) (B 727)) (N 731 (B 730) (B 735))) (N 742 (N 739 (B 738) (B 740)) (N 745 (B 744) (B 746))))) (N 772 (N 760 (N 754 (N 750 (B 748) (B 752)) (N 756 (B 755) (B 757))) (N 765 (N 762 (B 761) (B 764)) (N 768 (B 767) (B 770)))) (N 781 (N 777 (N 775 (B 774) (B 776)) (N 779 (B 778) (B 780))) (N 786 (N 784 (B 782) (B 785)) (N 788 (B 787) (B 790)))))))) (N 1010 (N 888 (N 836 (N 812 (N 801 (N 797 (N 795 (N 794 (B 792) L) (B 796)) (N 799 (B 798) (B 800))) (N 807 (N 804 (B 802) (B 806)) (N 809 (B 808) (B 810)))) (N 823 (N 819 (N 817 (B 816) (B 818)) (N 821 (B 820) (B 822))) (N 829 (N 827 (B 826) (B 828)) (N 831 (B 830) (B 832))))) (N 859 (N 849 (N 841 (N 838 (B 837) (B 840)) (N 847 (B 846) (B 848))) (N 853 (N 851 (B 850) (B 852)) (N 857 (B 856) (B 858)))) (N 871 (N 867 (N 863 (B 861) (B 866)) (N 869 (B 868) (B 870))) (N 880 (N 877 (B 875) (B 878)) (N 886 (B 881) (B 887)))))) (N 935 (N 908 (N 897 (N 893 (N 891 (B 890) (B 892)) (N 895 (B 894) (B 896))) (N 902 (N 900 (B 898) (B 901)) (N 906 (B 905) (B 907)))) (N 920 (N 913 (N 910 (B 909) (B 912)) (N 917 (B 914) (B 918))) (N 927 (N 924 (B 922) (B 926)) (N 932 (B 930) (B 933))))) (N 965 (N 950 (N 942 (N 937 (B 936) (B 938)) (N 947 (B 946) (B 948))) (N 957 (N 953 (B 951) (B 956)) (N 961 (B 958) (B 963)))) (N 985 (N 975 (N 967 (B 966) (B 973)) (N 977 (B 976) (B 984))) (N 996 (N 990 (B 986) (B 995)) (N 1005 (B 1004) (B 1006))))))) (N 1596 (N 1314 (N 1118 (N 1054 (N 1024 (N 1020 (N 1016 (B 1015) L) (B 1022)) (N 1038 (B 1030) (B 1044))) (N 1093 (N 1064 (B 1061) (B 1071)) (N 1108 (B 1103) (B 1112)))) (N 1201 (N 1169 (N 1144 (B 1120) (B 1152)) (N 1173 (B 1170) (B 1193))) (N 1250 (N 1218 (B 1206) (B 1236)) (N 1296 (B 1262) (B 1305))))) (N 1485 (N 1412 (N 1366 (N 1342 (B 1335) (B 1347)) (N 1382 (B 1374) (B 1402))) (N 1458 (N 1446 (B 1422) (B 1455)) (N 1465 (B 1464) (B 1482)))) (N 1558 (N 1534 (N 1516 (B 1510) (B 1530)) (N 1545 (B 1538) (B 1556))) (N 1578 (N 1565 (B 1562) (B 1576)) (N 1586 (B 1585) (B 1594)))))) (N 1750 (N 1674 (N 1635 (N 1614 (N 1605 (B 1598) (B 1608)) (N 1618 (B 1615) (B 1625))) (N 1645 (N 1638 (B 1636) (B 1643)) (N 1657 (B 1654) (B 1665)))) (N 1705 (N 1692 (N 1684 (B 1676) (B 1685)) (N 1695 (B 1694) (B 1696))) (N 1734 (N 1716 (B 1706) (B 1725)) (N 1741 (B 1735) (B 1745))))) (N 2716 (N 1794 (N 1774 (N 1760 (B 1755) (B 1765)) (N 1785 (B 1775) (B 1790))) (N 1853 (N 1804 (B 1796) (B 1814)) (N 1902 (B 1875) (B 1932)))) (N 3381 (N 3203 (N 3141 (B 3108) (B 3154)) (N 3301 (B 3252) (B 3304))) (N 3451 (N 3421 (B 3402) (B 3441)) (N 3500 (B 3461) (B 6843)))))))))
private theorem sym_d6_6_nz : checkNz bst_d6_6 0 10 473 none = true ∧ checkNz bst_d6_6 0 49 473 none = true ∧ checkNz bst_d6_6 0 106 473 none = true ∧ checkNz bst_d6_6 1 (-165) 473 none = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem sym_d6_6_b01 : (match refineRange (Int.sub (0, 10).1 (0, 49).1) (Int.sub (0, 10).2 (0, 49).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linDouble (0, 10)) (linSub (0, 49) (0, 10)) (0, 106) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b10 : (match refineRange (Int.sub (0, 49).1 (0, 10).1) (Int.sub (0, 49).2 (0, 10).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linSub (0, 10) (0, 49)) (linDouble (0, 49)) (0, 106) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b02 : (match refineRange (Int.sub (0, 10).1 (0, 106).1) (Int.sub (0, 10).2 (0, 106).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linDouble (0, 10)) (0, 49) (linSub (0, 106) (0, 10)) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b20 : (match refineRange (Int.sub (0, 106).1 (0, 10).1) (Int.sub (0, 106).2 (0, 10).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linSub (0, 10) (0, 106)) (0, 49) (linDouble (0, 106)) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b03 : (match refineRange (Int.sub (0, 10).1 (1, -165).1) (Int.sub (0, 10).2 (1, -165).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linDouble (0, 10)) (0, 49) (0, 106) (linSub (1, -165) (0, 10)) l h) = true := rfl
private theorem sym_d6_6_b30 : (match refineRange (Int.sub (1, -165).1 (0, 10).1) (Int.sub (1, -165).2 (0, 10).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (linSub (0, 10) (1, -165)) (0, 49) (0, 106) (linDouble (1, -165)) l h) = true := rfl
private theorem sym_d6_6_b12 : (match refineRange (Int.sub (0, 49).1 (0, 106).1) (Int.sub (0, 49).2 (0, 106).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (linDouble (0, 49)) (linSub (0, 106) (0, 49)) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b21 : (match refineRange (Int.sub (0, 106).1 (0, 49).1) (Int.sub (0, 106).2 (0, 49).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (linSub (0, 49) (0, 106)) (linDouble (0, 106)) (1, -165) l h) = true := rfl
private theorem sym_d6_6_b13 : (match refineRange (Int.sub (0, 49).1 (1, -165).1) (Int.sub (0, 49).2 (1, -165).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (linDouble (0, 49)) (0, 106) (linSub (1, -165) (0, 49)) l h) = true := rfl
private theorem sym_d6_6_b31 : (match refineRange (Int.sub (1, -165).1 (0, 49).1) (Int.sub (1, -165).2 (0, 49).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (linSub (0, 49) (1, -165)) (0, 106) (linDouble (1, -165)) l h) = true := rfl
private theorem sym_d6_6_b23 : (match refineRange (Int.sub (0, 106).1 (1, -165).1) (Int.sub (0, 106).2 (1, -165).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (0, 49) (linDouble (0, 106)) (linSub (1, -165) (0, 106)) l h) = true := rfl
private theorem sym_d6_6_b32 : (match refineRange (Int.sub (1, -165).1 (0, 106).1) (Int.sub (1, -165).2 (0, 106).2) 473 none with | none => true | some (l, h) => symSafe bst_d6_6 3 (0, 10) (0, 49) (linSub (0, 106) (1, -165)) (linDouble (1, -165)) l h) = true := rfl
private theorem sym_d6_6 : symSafe bst_d6_6 4 (0, 10) (0, 49) (0, 106) (1, -165) 473 none = true :=
  symSafe_succ_intro sym_d6_6_nz.1 sym_d6_6_nz.2.1 sym_d6_6_nz.2.2.1 sym_d6_6_nz.2.2.2
    sym_d6_6_b01 sym_d6_6_b10 sym_d6_6_b02 sym_d6_6_b20 sym_d6_6_b03 sym_d6_6_b30 sym_d6_6_b12 sym_d6_6_b21 sym_d6_6_b13 sym_d6_6_b31 sym_d6_6_b23 sym_d6_6_b32
private def wmap_d6_0 : WMap := (WN 478 4 19 151 304 (WN 476 11 139 145 181 (WN 474 4 19 151 300 (WB 473 8 11 164 290) WL) (WB 477 8 34 147 288)) (WN 481 8 11 164 298 (WB 480 2 35 160 283) (WB 482 2 33 160 287)))
private theorem wmap_d6_0_ok : wmap_d6_0.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_1 : WMap := (WN 490 9 49 115 317 (WN 485 8 19 178 280 (WN 484 4 17 181 282 (WB 483 8 11 194 270) WL) (WB 488 2 35 160 291)) (WN 493 8 11 194 280 (WB 492 2 73 155 262) (WB 494 1 65 164 264)))
private theorem wmap_d6_1_ok : wmap_d6_1.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_2 : WMap := (WN 501 8 11 172 310 (WN 499 12 38 153 296 (WN 498 9 17 166 306 (WB 496 4 17 181 294) WL) (WB 500 10 71 94 325)) (WN 504 3 142 167 192 (WB 502 8 13 170 311) (WB 505 8 11 172 314)))
private theorem wmap_d6_2_ok : wmap_d6_2.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_3 : WMap := (WN 513 13 29 167 304 (WN 511 11 19 164 317 (WN 508 2 67 170 269 (WB 506 8 11 188 299) WL) (WB 512 9 17 166 320)) (WN 516 8 11 172 325 (WB 514 8 11 164 331) (WB 517 8 11 164 334)))
private theorem wmap_d6_3_ok : wmap_d6_3.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_4 : WMap := (WN 538 11 19 164 344 (WN 532 2 39 138 353 (WN 527 8 13 204 302 (WB 522 8 11 172 331) WL) (WB 537 8 11 172 346)) (WN 543 13 18 194 318 (WB 542 8 11 188 335) (WB 544 8 11 185 340)))
private theorem wmap_d6_4_ok : wmap_d6_4.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_5 : WMap := (WN 554 8 11 188 347 (WN 551 8 13 188 342 (WN 550 8 11 185 346 (WB 546 8 11 172 355) WL) (WB 552 8 11 172 361)) (WN 564 8 11 164 381 (WB 563 8 11 185 359) (WB 565 8 11 188 358)))
private theorem wmap_d6_5_ok : wmap_d6_5.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_6 : WMap := (WN 576 8 11 194 363 (WN 572 8 11 186 367 (WN 570 8 11 185 366 (WB 568 8 11 185 364) WL) (WB 573 8 11 188 366)) (WN 578 8 11 172 387 (WB 577 8 11 172 386) (WB 580 8 11 186 375)))
private theorem wmap_d6_6_ok : wmap_d6_6.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_7 : WMap := (WN 605 8 11 164 422 (WN 592 8 11 194 379 (WN 591 8 13 183 387 (WB 581 8 11 172 390) WL) (WB 602 8 11 186 397)) (WN 610 8 11 172 419 (WB 608 8 11 186 403) (WB 615 12 17 188 398)))
private theorem wmap_d6_7_ok : wmap_d6_7.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_8 : WMap := (WN 632 8 11 186 427 (WN 626 8 11 214 393 (WN 624 8 11 214 391 (WB 623 12 17 236 358) WL) (WB 630 8 11 214 397)) (WN 657 8 11 188 450 (WB 634 8 11 186 429) (WB 672 8 11 185 468)))
private theorem wmap_d6_8_ok : wmap_d6_8.all (checkConcreteRow 4) = true := rfl
private def wmap_d6_9 : WMap := (WN 728 12 17 236 463 (WB 678 12 17 213 436) (WB 746 8 11 164 563))
private theorem wmap_d6_9_ok : wmap_d6_9.all (checkConcreteRow 4) = true := rfl
private theorem cover_d6 : bst_d6_0.all (fun S => !(bst_d6_1.mem S && bst_d6_2.mem S && bst_d6_3.mem S && bst_d6_4.mem S && bst_d6_5.mem S && bst_d6_6.mem S) || ((wmap_d6_0.find S).isSome || (wmap_d6_1.find S).isSome || (wmap_d6_2.find S).isSome || (wmap_d6_3.find S).isSome || (wmap_d6_4.find S).isSome || (wmap_d6_5.find S).isSome || (wmap_d6_6.find S).isSome || (wmap_d6_7.find S).isSome || (wmap_d6_8.find S).isSome || (wmap_d6_9.find S).isSome)) = true := rfl
private theorem not_diam_d6 (S : ℕ) (hS : 472 < S) : ¬ diameterAtMost S 6 := by
  have hle : 473 ≤ S := by omega
  by_cases hm0 : bst_d6_0.mem S = false
  · exact @not_diam_of_sym bst_d6_0 4 27 46 53 473 sym_d6_0 (by decide) S hle hm0
  have ht0 : bst_d6_0.mem S = true := Bool.eq_true_of_not_eq_false hm0
  by_cases hm1 : bst_d6_1.mem S = false
  · exact @not_diam_of_sym bst_d6_1 4 13 21 103 473 sym_d6_1 (by decide) S hle hm1
  have ht1 : bst_d6_1.mem S = true := Bool.eq_true_of_not_eq_false hm1
  by_cases hm2 : bst_d6_2.mem S = false
  · exact @not_diam_of_sym bst_d6_2 4 8 17 148 473 sym_d6_2 (by decide) S hle hm2
  have ht2 : bst_d6_2.mem S = true := Bool.eq_true_of_not_eq_false hm2
  by_cases hm3 : bst_d6_3.mem S = false
  · exact @not_diam_of_sym bst_d6_3 4 7 67 89 473 sym_d6_3 (by decide) S hle hm3
  have ht3 : bst_d6_3.mem S = true := Bool.eq_true_of_not_eq_false hm3
  by_cases hm4 : bst_d6_4.mem S = false
  · exact @not_diam_of_sym bst_d6_4 4 4 78 89 473 sym_d6_4 (by decide) S hle hm4
  have ht4 : bst_d6_4.mem S = true := Bool.eq_true_of_not_eq_false hm4
  by_cases hm5 : bst_d6_5.mem S = false
  · exact @not_diam_of_sym bst_d6_5 4 33 37 79 473 sym_d6_5 (by decide) S hle hm5
  have ht5 : bst_d6_5.mem S = true := Bool.eq_true_of_not_eq_false hm5
  by_cases hm6 : bst_d6_6.mem S = false
  · exact @not_diam_of_sym bst_d6_6 4 10 49 106 473 sym_d6_6 (by decide) S hle hm6
  have ht6 : bst_d6_6.mem S = true := Bool.eq_true_of_not_eq_false hm6
  have hcov := BST.all_sound cover_d6 S ht0
  simp only [ht1, ht2, ht3, ht4, ht5, ht6, Bool.and_self, Bool.not_true, Bool.false_or] at hcov
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with (((((((((hc0 | hc1) | hc2) | hc3) | hc4) | hc5) | hc6) | hc7) | hc8) | hc9)
  · exact not_diam_of_wmap wmap_d6_0_ok S hc0
  · exact not_diam_of_wmap wmap_d6_1_ok S hc1
  · exact not_diam_of_wmap wmap_d6_2_ok S hc2
  · exact not_diam_of_wmap wmap_d6_3_ok S hc3
  · exact not_diam_of_wmap wmap_d6_4_ok S hc4
  · exact not_diam_of_wmap wmap_d6_5_ok S hc5
  · exact not_diam_of_wmap wmap_d6_6_ok S hc6
  · exact not_diam_of_wmap wmap_d6_7_ok S hc7
  · exact not_diam_of_wmap wmap_d6_8_ok S hc8
  · exact not_diam_of_wmap wmap_d6_9_ok S hc9

theorem main_proof : OMA.R_oeis_a383586_R1_H2_R1.H1 := by
  intro S
  refine ⟨fun h => fun hd => not_diam_d3 S h hd.1,
          fun h => fun hd => not_diam_d5 S h hd.1,
          fun h => fun hd => not_diam_d6 S h hd.1⟩

end OMA.Proof_oeis_a383586_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R1.H1 :=
  OMA.Proof_oeis_a383586_R1_H2_R1_H1.main_proof

