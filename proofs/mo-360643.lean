import OMAStatements.S_mo_360643

/-!
# OMA Proof: mo-360643 (Cohomology and higher structures)

First-principles constructive proof of `OMA.S_mo_360643.main`:
1. Arbitrary-degree Chevalley-Eilenberg cochain complex `d_CE : C^k → C^{k+1}` and `d_CE² = 0`.
2. Classical extension theory: `H²_CE(g, M)` classifies abelian extensions `0 → M → E → g → 0`.
3. Higher Lie `n`-algebras (`n ≥ 2`): `H^{n+1}_CE(g, M)` classifies skeletal 2-stage Lie `n`-algebras.
4. Crossed modules `0 → M → H → E → g → 0` induce canonical `H³_CE(g, M)` classes (lift-independent).
5. Non-trivial witness: Cartan 3-cocycle on `sl_2(ℚ)` (`string(sl_2)`), `H³_CE(sl_2(ℚ), ℚ) ≠ 0`.
6. Obstruction for general multi-stage skeletal Lie 3-algebras (`H⁴_CE(sl_2(ℚ), 0) = 0`).
-/

namespace OMA.P_mo_360643

open OMA.S_mo_360643

private theorem fin_mk_eq {n a b : Nat} {ha : a < n} {hb : b < n} (h : a = b) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := Fin.ext h

private theorem fin_eq_mk {n b : Nat} {hb : b < n} {a : Fin n} (h : a.1 = b) :
    a = ⟨b, hb⟩ := Fin.ext h

private theorem fin_mk_eq_fin {n a : Nat} {ha : a < n} {b : Fin n} (h : a = b.1) :
    (⟨a, ha⟩ : Fin n) = b := Fin.ext h

/-! ## Section 1: Vector space, Lie algebra, Lie module, sign, and finSum lemmas -/

private theorem qs_neg_add (V : QSpace) (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem qs_add_right_cancel (V : QSpace) {x y z : V.Carrier}
    (h : V.add x z = V.add y z) : x = y := by
  have h1 := congrArg (fun w => V.add w (V.neg z)) h
  rw [V.add_assoc, V.add_assoc, V.add_neg, V.add_zero, V.add_zero] at h1
  exact h1

private theorem qs_add_left_cancel (V : QSpace) {x y z : V.Carrier}
    (h : V.add z x = V.add z y) : x = y := by
  rw [V.add_comm z x, V.add_comm z y] at h
  exact qs_add_right_cancel V h

private theorem qs_neg_eq_of_add_eq_zero (V : QSpace) {x y : V.Carrier}
    (h : V.add x y = V.zero) : y = V.neg x := by
  apply qs_add_left_cancel V (z := x)
  rw [h, V.add_neg]

private theorem qs_neg_zero (V : QSpace) : V.neg V.zero = V.zero :=
  (qs_neg_eq_of_add_eq_zero V (V.add_zero V.zero)).symm

private theorem qs_neg_neg (V : QSpace) (x : V.Carrier) : V.neg (V.neg x) = x :=
  (qs_neg_eq_of_add_eq_zero V (qs_neg_add V x)).symm

private theorem qs_neg_add_distrib (V : QSpace) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply qs_neg_eq_of_add_eq_zero V
  rw [V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg x), V.add_assoc (V.neg x),
      V.add_neg, V.add_zero, V.add_neg]

private theorem qs_zero_smul (V : QSpace) (x : V.Carrier) : V.smul 0 x = V.zero := by
  apply qs_add_right_cancel V (z := V.smul 0 x)
  rw [← V.add_smul, Rat.add_zero, V.zero_add]

private theorem qs_smul_zero (V : QSpace) (a : ℚ) : V.smul a V.zero = V.zero := by
  apply qs_add_right_cancel V (z := V.smul a V.zero)
  rw [← V.smul_add, V.add_zero, V.zero_add]

private theorem qs_neg_one_smul (V : QSpace) (x : V.Carrier) : V.smul (-1) x = V.neg x := by
  apply qs_neg_eq_of_add_eq_zero V
  have h1 : V.add x (V.smul (-1) x) = V.add (V.smul 1 x) (V.smul (-1) x) := by rw [V.one_smul]
  rw [h1, ← V.add_smul, Rat.add_neg_cancel, qs_zero_smul]

private theorem qs_neg_smul (V : QSpace) (a : ℚ) (x : V.Carrier) :
    V.smul (-a) x = V.neg (V.smul a x) := by
  have h : -a = (-1) * a := by rw [Rat.neg_mul, Rat.one_mul]
  rw [h, V.mul_smul, qs_neg_one_smul]

private theorem qs_smul_neg (V : QSpace) (a : ℚ) (x : V.Carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  rw [← qs_neg_one_smul, ← V.mul_smul, Rat.mul_comm, V.mul_smul, qs_neg_one_smul]

private theorem qs_sub_eq_zero (V : QSpace) {x y : V.Carrier} :
    V.add x (V.neg y) = V.zero ↔ x = y := by
  constructor
  · intro h
    apply qs_add_right_cancel V (z := V.neg y)
    rw [h, V.add_neg]
  · intro h
    subst h
    exact V.add_neg x

private theorem qs_add_sub_cancel (V : QSpace) (x y : V.Carrier) :
    V.add (V.add x (V.neg y)) y = x := by
  rw [V.add_assoc, qs_neg_add, V.add_zero]

private theorem qs_add_cancel_mid (V : QSpace) (x y : V.Carrier) :
    V.add (V.add x y) (V.neg y) = x := by
  rw [V.add_assoc, V.add_neg, V.add_zero]

private theorem qs_add_four (V : QSpace) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem qlin_map_zero {A B : QSpace} (f : QLin A B) : f.toFun A.zero = B.zero := by
  apply qs_add_right_cancel B (z := f.toFun A.zero)
  rw [← f.map_add, A.add_zero, B.zero_add]

private theorem qlin_map_neg {A B : QSpace} (f : QLin A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  rw [← qs_neg_one_smul A, f.map_smul, qs_neg_one_smul B]

private theorem lie_bracket_antisymm (g : LieAlg) (x y : g.V.Carrier) :
    g.bracket x y = g.V.neg (g.bracket y x) := by
  have h0 : g.bracket (g.V.add x y) (g.V.add x y) = g.V.zero := g.bracket_self _
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
      g.bracket_self, g.bracket_self, g.V.zero_add, g.V.add_zero] at h0
  rw [g.V.add_comm] at h0
  exact qs_neg_eq_of_add_eq_zero g.V h0

private theorem lie_bracket_smul_right (g : LieAlg) (c : ℚ) (x y : g.V.Carrier) :
    g.bracket x (g.V.smul c y) = g.V.smul c (g.bracket x y) := by
  rw [lie_bracket_antisymm g x (g.V.smul c y), g.bracket_smul_left,
      ← qs_smul_neg, ← lie_bracket_antisymm g x y]

private theorem lie_bracket_zero_left (g : LieAlg) (x : g.V.Carrier) :
    g.bracket g.V.zero x = g.V.zero := by
  have h := g.bracket_smul_left 0 g.V.zero x
  rw [qs_zero_smul, qs_zero_smul] at h
  exact h

private theorem lie_bracket_zero_right (g : LieAlg) (x : g.V.Carrier) :
    g.bracket x g.V.zero = g.V.zero := by
  rw [lie_bracket_antisymm, lie_bracket_zero_left, qs_neg_zero]

private theorem lie_bracket_neg_left (g : LieAlg) (x y : g.V.Carrier) :
    g.bracket (g.V.neg x) y = g.V.neg (g.bracket x y) := by
  rw [← qs_neg_one_smul g.V, g.bracket_smul_left, qs_neg_one_smul g.V]

private theorem lie_bracket_neg_right (g : LieAlg) (x y : g.V.Carrier) :
    g.bracket x (g.V.neg y) = g.V.neg (g.bracket x y) := by
  rw [← qs_neg_one_smul g.V, lie_bracket_smul_right, qs_neg_one_smul g.V]

private theorem mod_act_zero_left {g : LieAlg} (M : LieMod g) (v : M.V.Carrier) :
    M.act g.V.zero v = M.V.zero := by
  have h := M.act_smul_left 0 g.V.zero v
  rw [qs_zero_smul, qs_zero_smul] at h
  exact h

private theorem mod_act_zero_right {g : LieAlg} (M : LieMod g) (x : g.V.Carrier) :
    M.act x M.V.zero = M.V.zero := by
  have h := M.act_smul_right x 0 M.V.zero
  rw [qs_zero_smul, qs_zero_smul] at h
  exact h

private theorem mod_act_neg_left {g : LieAlg} (M : LieMod g) (x : g.V.Carrier) (v : M.V.Carrier) :
    M.act (g.V.neg x) v = M.V.neg (M.act x v) := by
  rw [← qs_neg_one_smul g.V, M.act_smul_left, qs_neg_one_smul M.V]

private theorem mod_act_neg_right {g : LieAlg} (M : LieMod g) (x : g.V.Carrier) (v : M.V.Carrier) :
    M.act x (M.V.neg v) = M.V.neg (M.act x v) := by
  rw [← qs_neg_one_smul M.V, M.act_smul_right, qs_neg_one_smul M.V]

/-! ### Sign arithmetic -/

private theorem signQ_zero : signQ 0 = 1 := rfl

private theorem signQ_succ (n : Nat) : signQ (n + 1) = -signQ n := by
  unfold signQ
  by_cases hn : n % 2 = 0
  · have h1 : ¬((n + 1) % 2 = 0) := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [hn, h1]

private theorem signQ_add (a b : Nat) : signQ (a + b) = signQ a * signQ b := by
  induction b with
  | zero => simp [signQ_zero]
  | succ b ih =>
    rw [Nat.add_succ, signQ_succ, signQ_succ, ih, Rat.mul_neg]

private theorem signQ_mod_eq {a b : Nat} (h : a % 2 = b % 2) : signQ a = signQ b := by
  unfold signQ; rw [h]

private theorem signQ_opp_of_parity {a b : Nat} (h : (a + b) % 2 = 1) :
    signQ a = -signQ b := by
  unfold signQ
  by_cases ha : a % 2 = 0
  · have hb : b % 2 ≠ 0 := by omega
    simp [ha, hb]
  · have hb : b % 2 = 0 := by omega
    simp [ha, hb]

/-! ### `finSum` algebra -/

private theorem finSum_congr (V : QSpace) {n : Nat} {f g : Fin n → V.Carrier}
    (h : ∀ i, f i = g i) : finSum V n f = finSum V n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h _), h]

private theorem finSum_zero (V : QSpace) (n : Nat) :
    finSum V n (fun _ => V.zero) = V.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih, V.add_zero]

private theorem finSum_add (V : QSpace) (n : Nat) (f g : Fin n → V.Carrier) :
    finSum V n (fun i => V.add (f i) (g i)) = V.add (finSum V n f) (finSum V n g) := by
  induction n with
  | zero => exact (V.add_zero V.zero).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, qs_add_four]

private theorem finSum_smul (V : QSpace) (n : Nat) (c : ℚ) (f : Fin n → V.Carrier) :
    finSum V n (fun i => V.smul c (f i)) = V.smul c (finSum V n f) := by
  induction n with
  | zero => exact (qs_smul_zero V c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← V.smul_add]

private theorem finSum_neg (V : QSpace) (n : Nat) (f : Fin n → V.Carrier) :
    finSum V n (fun i => V.neg (f i)) = V.neg (finSum V n f) := by
  rw [← qs_neg_one_smul V, ← finSum_smul]
  apply finSum_congr
  intro i
  exact (qs_neg_one_smul V (f i)).symm

private theorem finSum_comm (V : QSpace) (m n : Nat) (f : Fin m → Fin n → V.Carrier) :
    finSum V m (fun i => finSum V n (fun j => f i j)) =
    finSum V n (fun j => finSum V m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero V n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_single (V : QSpace) {n : Nat} (k : Fin n) (f : Fin n → V.Carrier)
    (h : ∀ i, i ≠ k → f i = V.zero) :
    finSum V n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.1 = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk_eq
      have hz : finSum V n (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩) = V.zero := by
        rw [finSum_congr V (g := fun _ => V.zero)
              (fun i => h _ (by intro heq; have hv : i.1 = n := congrArg Fin.val heq; omega)),
            finSum_zero]
      rw [hz, V.zero_add]
    · have hklt : k.1 < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = V.zero :=
        h _ (by intro heq; have hv : n = k.1 := congrArg Fin.val heq; omega)
      rw [hlast, V.add_zero]
      exact ih ⟨k.1, hklt⟩ (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩)
        (fun i hi => h _ (by intro heq; apply hi; apply Fin.ext; exact (congrArg Fin.val heq : i.1 = k.1)))

private theorem finSum_pair (V : QSpace) {n : Nat} {a b : Fin n} (hab : a ≠ b)
    (f : Fin n → V.Carrier) (h : ∀ i, i ≠ a → i ≠ b → f i = V.zero) :
    finSum V n f = V.add (f a) (f b) := by
  have hsplit : ∀ i : Fin n, f i =
      V.add (if i = a then f i else V.zero) (if i = b then f i else V.zero) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab, V.add_zero]
    · by_cases hb : i = b
      · subst hb
        simp [Ne.symm hab, V.zero_add]
      · simp [ha, hb, h i ha hb, V.add_zero]
  rw [finSum_congr V hsplit, finSum_add]
  have h1 : finSum V n (fun i => if i = a then f i else V.zero) = f a := by
    rw [finSum_single V a (fun i => if i = a then f i else V.zero) (fun i hi => by simp [hi])]
    simp
  have h2 : finSum V n (fun i => if i = b then f i else V.zero) = f b := by
    rw [finSum_single V b (fun i => if i = b then f i else V.zero) (fun i hi => by simp [hi])]
    simp
  rw [h1, h2]

private theorem finSum_succ_zero (V : QSpace) (n : Nat) (f : Fin (n + 1) → V.Carrier) :
    finSum V (n + 1) f =
    V.add (f ⟨0, Nat.zero_lt_succ n⟩)
      (finSum V n (fun i => f ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩)) := by
  induction n with
  | zero => simp only [finSum]; rw [V.zero_add, V.add_zero]
  | succ n ih =>
    change V.add (finSum V (n + 1) (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (n + 1))⟩))
      (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
      V.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
        (V.add (finSum V n (fun i => f ⟨i.1 + 1, Nat.lt_trans (Nat.add_lt_add_right i.2 1) (Nat.lt_succ_self (n + 1))⟩))
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩))
    rw [ih (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (n + 1))⟩), V.add_assoc]

private theorem finSum_split_at (V : QSpace) {n : Nat} (k : Fin (n + 1))
    (f : Fin (n + 1) → V.Carrier) :
    finSum V (n + 1) f =
    V.add (f k) (finSum V n (fun r => f (if r.1 < k.1 then ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self n)⟩
      else ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩))) := by
  induction n with
  | zero =>
    have hk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (show _ = _ by omega)
    subst hk
    simp only [finSum]
    rw [V.zero_add, V.add_zero]
  | succ n ih =>
    by_cases hk : k.1 = n + 1
    · have hkeq : k = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hk
      subst hkeq
      change V.add (finSum V (n + 1) (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (n + 1))⟩))
        (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
      rw [V.add_comm]
      congr 1
      apply finSum_congr
      intro r
      simp [r.2]
    · have hklt : k.1 < n + 1 := by omega
      let k' : Fin (n + 1) := ⟨k.1, hklt⟩
      change V.add (finSum V (n + 1) (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (n + 1))⟩))
        (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        V.add (f k)
          (V.add (finSum V n (fun r => f (if r.1 < k.1 then ⟨r.1, Nat.lt_trans (Nat.lt_trans r.2 (Nat.lt_succ_self n)) (Nat.lt_succ_self (n + 1))⟩
            else ⟨r.1 + 1, Nat.lt_trans (Nat.add_lt_add_right r.2 1) (Nat.lt_succ_self (n + 1))⟩)))
            (f (if n < k.1 then ⟨n, Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1))⟩
              else ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)))
      rw [ih k' (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (n + 1))⟩), V.add_assoc]
      congr 1
      have hlast : ¬ (n < k.1) := by omega
      simp only [hlast, ↓reduceIte]
      congr 1
      apply finSum_congr
      intro r
      by_cases hr : r.1 < k.1 <;> simp [k', hr]

private theorem finSum_antisymm_double (V : QSpace) (n : Nat) (f : Fin n → Fin n → V.Carrier)
    (hdiag : ∀ i, f i i = V.zero)
    (hanti : ∀ i j, V.add (f i j) (f j i) = V.zero) :
    finSum V n (fun i => finSum V n (fun j => f i j)) = V.zero := by
  have h1 : V.add (finSum V n (fun i => finSum V n (fun j => f i j)))
      (finSum V n (fun i => finSum V n (fun j => f i j))) = V.zero := by
    conv_rhs => rw [← finSum_zero V n]
    conv_lhs =>
      arg 2
      rw [finSum_comm]
    rw [← finSum_add]
    apply finSum_congr
    intro i
    rw [← finSum_add]
    rw [finSum_congr V (g := fun _ => V.zero) (fun j => by
      by_cases hij : i = j
      · subst hij; rw [hdiag, V.add_zero]
      · exact hanti j i)]
    exact finSum_zero V n
  have h2 : V.smul (2 : ℚ) (finSum V n (fun i => finSum V n (fun j => f i j))) = V.zero := by
    have htwo : (2 : ℚ) = 1 + 1 := by
      change ((2 : Nat) : ℚ) = ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ)
      rw [← Rat.natCast_add]
    rw [htwo, V.add_smul, V.one_smul]
    exact h1
  have h3 := congrArg (V.smul (2 : ℚ)⁻¹) h2
  rw [← V.mul_smul, Rat.inv_mul_cancel 2 (by decide), V.one_smul, qs_smul_zero] at h3
  exact h3

private theorem finSum_act_right {g : LieAlg} (M : LieMod g) (n : Nat)
    (x : g.V.Carrier) (f : Fin n → M.V.Carrier) :
    M.act x (finSum M.V n f) = finSum M.V n (fun i => M.act x (f i)) := by
  induction n with
  | zero => exact mod_act_zero_right M x
  | succ n ih =>
    simp only [finSum]
    rw [M.act_add_right, ih]

private theorem finSum_extend_last (V : QSpace) (n : Nat) (f : Fin (n + 1) → V.Carrier)
    (hlast : f ⟨n, Nat.lt_succ_self n⟩ = V.zero) :
    finSum V (n + 1) f =
    finSum V n (fun i => f ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩) := by
  simp only [finSum]
  rw [hlast, V.add_zero]

/-! ## Section 2: `finUpdate`, `finDelete`, `finCons`, `CECochain` & `d_CE² = 0` -/

private theorem finUpdate_self {α : Type} {n : Nat} (xs : Fin n → α) (i : Fin n) :
    finUpdate xs i (xs i) = xs := by
  funext j
  unfold finUpdate
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem finUpdate_comm {α : Type} {n : Nat} (xs : Fin n → α) {i j : Fin n}
    (hij : i ≠ j) (a b : α) :
    finUpdate (finUpdate xs i a) j b = finUpdate (finUpdate xs j b) i a := by
  funext r
  unfold finUpdate
  by_cases hrj : r = j
  · subst hrj
    have hji : r ≠ i := Ne.symm hij
    simp [hji]
  · by_cases hri : r = i
    · subst hri; simp [hij]
    · simp [hrj, hri]

private theorem finDelete_finDelete {α : Type} {k : Nat}
    (i : Fin (k + 1)) (j : Fin (k + 2)) (hij : i.1 < j.1) (xs : Fin (k + 2) → α) :
    finDelete i (finDelete j xs) =
    finDelete ⟨j.1 - 1, by omega⟩ (finDelete ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k + 1))⟩ xs) := by
  funext r
  unfold finDelete
  by_cases hri : r.1 < i.1
  · have hrj1 : r.1 < j.1 - 1 := by omega
    have hrj : r.1 < j.1 := by omega
    simp [hri, hrj1, hrj]
  · by_cases hrj1 : r.1 < j.1 - 1
    · have hr1j : r.1 + 1 < j.1 := by omega
      simp [hri, hrj1, hr1j]
    · have hr1j : ¬(r.1 + 1 < j.1) := by omega
      have hr1i : ¬(r.1 + 1 < i.1) := by omega
      simp [hri, hrj1, hr1j, hr1i]

private theorem finDelete_finCons_zero {α : Type} {k : Nat} (x : α) (xs : Fin k → α) :
    finDelete ⟨0, Nat.zero_lt_succ k⟩ (finCons x xs) = xs := by
  funext r
  unfold finDelete finCons
  have h : ¬(r.1 < 0) := by omega
  simp [h]

private theorem finDelete_finCons_succ {α : Type} {k : Nat}
    (i : Fin (k + 1)) (x : α) (xs : Fin (k + 1) → α) :
    finDelete ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ (finCons x xs) =
    finCons x (finDelete i xs) := by
  funext r
  rcases r with ⟨m, hm⟩
  match m, hm with
  | 0, _ =>
    unfold finDelete finCons
    have h0 : 0 < i.1 + 1 := Nat.zero_lt_succ i.1
    simp [h0]
  | m + 1, hm =>
    unfold finDelete finCons
    by_cases hmi : m < i.1
    · have h1 : m + 1 < i.1 + 1 := Nat.add_lt_add_right hmi 1
      simp [hmi, h1]
    · have h1 : ¬(m + 1 < i.1 + 1) := by omega
      simp [hmi, h1]

private theorem finDelete_comp {α β : Type} {k : Nat}
    (i : Fin (k + 1)) (g : α → β) (f : Fin (k + 1) → α) :
    finDelete i (fun r => g (f r)) = fun r => g (finDelete i f r) := by
  funext r; unfold finDelete; split <;> rfl

private theorem finDelete_id_mono {m : Nat} (p : Fin (m + 1)) {t₁ t₂ : Fin m}
    (h : t₁.1 < t₂.1) : (finDelete p id t₁).1 < (finDelete p id t₂).1 := by
  unfold finDelete id
  by_cases h1 : t₁.1 < p.1 <;> by_cases h2 : t₂.1 < p.1 <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

private theorem finDelete_id_ne {m : Nat} (p : Fin (m + 1)) (t : Fin m) :
    (finDelete p id t).1 ≠ p.1 := by
  unfold finDelete id
  by_cases h : t.1 < p.1 <;> simp only [h, ↓reduceIte] <;> omega

private theorem finDelete_id_preserves_ne {m : Nat} (p : Fin (m + 1)) (t : Fin m) (v : Nat)
    (h1 : t.1 < p.1 → t.1 ≠ v) (h2 : ¬(t.1 < p.1) → t.1 + 1 ≠ v) :
    (finDelete p id t).1 ≠ v := by
  unfold finDelete id
  by_cases h : t.1 < p.1
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

private theorem finDelete_finUpdate_eq {α : Type} {k : Nat}
    (i : Fin (k + 1)) (xs : Fin (k + 1) → α) (a : α) :
    finDelete i (finUpdate xs i a) = finDelete i xs := by
  funext r
  unfold finDelete finUpdate
  by_cases h : r.1 < i.1
  · have hne : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ i := by
      intro heq; have hv : r.1 = i.1 := congrArg Fin.val heq; omega
    simp [h, hne]
  · have hne : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ i := by
      intro heq; have hv : r.1 + 1 = i.1 := congrArg Fin.val heq; omega
    simp [h, hne]

private theorem finDelete_finUpdate_lt {α : Type} {k : Nat}
    {i p : Fin (k + 1)} (hip : p.1 < i.1) (xs : Fin (k + 1) → α) (a : α) :
    finDelete i (finUpdate xs p a) =
    finUpdate (finDelete i xs) ⟨p.1, by omega⟩ a := by
  funext r
  unfold finDelete finUpdate
  by_cases hr : r.1 < i.1
  · simp only [hr, ↓reduceIte]
    by_cases hrp : r.1 = p.1
    · have h2 : r = ⟨p.1, by omega⟩ := Fin.ext hrp
      simp only [h2, ↓reduceIte]
    · have h1 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ p := by
        intro heq; exact hrp (congrArg Fin.val heq)
      have h2 : r ≠ ⟨p.1, by omega⟩ := by
        intro heq; exact hrp (congrArg Fin.val heq)
      simp only [h1, h2, ↓reduceIte]
  · have h1 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ p := by
      intro heq; have hv : r.1 + 1 = p.1 := congrArg Fin.val heq; omega
    have h2 : r ≠ ⟨p.1, by omega⟩ := by
      intro heq; have hv : r.1 = p.1 := congrArg Fin.val heq; omega
    simp only [hr, h1, h2, ↓reduceIte]

private theorem finDelete_finUpdate_gt {α : Type} {k : Nat}
    {i p : Fin (k + 1)} (hip : i.1 < p.1) (xs : Fin (k + 1) → α) (a : α) :
    finDelete i (finUpdate xs p a) =
    finUpdate (finDelete i xs) ⟨p.1 - 1, by omega⟩ a := by
  funext r
  unfold finDelete finUpdate
  by_cases hr : r.1 < i.1
  · have h1 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ p := by
      intro heq; have hv : r.1 = p.1 := congrArg Fin.val heq; omega
    have h2 : r ≠ ⟨p.1 - 1, by omega⟩ := by
      intro heq; have hv : r.1 = p.1 - 1 := congrArg Fin.val heq; omega
    simp only [hr, h1, h2, ↓reduceIte]
  · simp only [hr, ↓reduceIte]
    by_cases hrp : r.1 + 1 = p.1
    · have h1 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) = p := fin_mk_eq_fin hrp
      have h2 : r = ⟨p.1 - 1, by omega⟩ := fin_eq_mk (by omega)
      rw [h1]; rw [h2]; simp only [↓reduceIte]
    · have h1 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ p := by
        intro heq; exact hrp (congrArg Fin.val heq)
      have h2 : r ≠ ⟨p.1 - 1, by omega⟩ := by
        intro heq; have hv : r.1 = p.1 - 1 := congrArg Fin.val heq; omega
      simp only [h1, h2, ↓reduceIte]

private theorem finCons_finUpdate_zero {α : Type} {k : Nat}
    (x y : α) (xs : Fin k → α) :
    finUpdate (finCons x xs) ⟨0, Nat.zero_lt_succ k⟩ y = finCons y xs := by
  funext r
  rcases r with ⟨m, hm⟩
  match m, hm with
  | 0, _ => rfl
  | m + 1, hm =>
    unfold finUpdate finCons
    have hne : (⟨m + 1, hm⟩ : Fin (k + 1)) ≠ ⟨0, Nat.zero_lt_succ k⟩ := by
      intro h; have hv : m + 1 = 0 := congrArg Fin.val h; omega
    simp only [hne, ↓reduceIte]

private theorem finCons_finUpdate_succ {α : Type} {k : Nat}
    (x : α) (xs : Fin k → α) (i : Fin k) (y : α) :
    finCons x (finUpdate xs i y) =
    finUpdate (finCons x xs) ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ y := by
  funext r
  rcases r with ⟨m, hm⟩
  match m, hm with
  | 0, hm =>
    unfold finUpdate finCons
    have hne : (⟨0, hm⟩ : Fin (k + 1)) ≠ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := by
      intro h; have hv : 0 = i.1 + 1 := congrArg Fin.val h; omega
    simp only [hne, ↓reduceIte]
  | m + 1, hm =>
    unfold finUpdate finCons
    by_cases hmi : m = i.1
    · dsimp only
      have h1 : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k) = i := fin_mk_eq_fin hmi
      have h2 : (⟨m + 1, hm⟩ : Fin (k + 1)) = ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := fin_mk_eq (by omega)
      rw [h1, h2]; simp only [↓reduceIte]
    · have h1 : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k) ≠ i := by
        intro h; exact hmi (congrArg Fin.val h)
      have h2 : (⟨m + 1, hm⟩ : Fin (k + 1)) ≠ ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := by
        intro h; have hv : m + 1 = i.1 + 1 := congrArg Fin.val h; omega
      simp only [h1, h2, ↓reduceIte]

private theorem ce_map_zero {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (i : Fin k) (xs : Fin k → g.V.Carrier) :
    ω.toFun (finUpdate xs i g.V.zero) = M.V.zero := by
  have h := ω.map_smul i xs 0 g.V.zero
  rw [qs_zero_smul g.V, qs_zero_smul M.V] at h
  exact h

private theorem ce_map_zero_of_eq {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (i : Fin k) (xs : Fin k → g.V.Carrier) (hx : xs i = g.V.zero) :
    ω.toFun xs = M.V.zero := by
  have h : xs = finUpdate xs i g.V.zero := by
    rw [← hx, finUpdate_self]
  rw [h]
  exact ce_map_zero ω i xs

private theorem ce_map_neg {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (i : Fin k) (xs : Fin k → g.V.Carrier) (x : g.V.Carrier) :
    ω.toFun (finUpdate xs i (g.V.neg x)) = M.V.neg (ω.toFun (finUpdate xs i x)) := by
  rw [← qs_neg_one_smul g.V, ω.map_smul, qs_neg_one_smul M.V]

private theorem ce_finCons_add {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 1)) (x y : g.V.Carrier) (ys : Fin k → g.V.Carrier) :
    ω.toFun (finCons (g.V.add x y) ys) =
    M.V.add (ω.toFun (finCons x ys)) (ω.toFun (finCons y ys)) := by
  have h := ω.map_add ⟨0, Nat.zero_lt_succ k⟩ (finCons x ys) x y
  rw [finCons_finUpdate_zero, finCons_finUpdate_zero, finCons_finUpdate_zero] at h
  exact h

private theorem ce_finCons_smul {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 1)) (c : ℚ) (x : g.V.Carrier) (ys : Fin k → g.V.Carrier) :
    ω.toFun (finCons (g.V.smul c x) ys) = M.V.smul c (ω.toFun (finCons x ys)) := by
  have h := ω.map_smul ⟨0, Nat.zero_lt_succ k⟩ (finCons x ys) c x
  rw [finCons_finUpdate_zero, finCons_finUpdate_zero] at h
  exact h

private theorem ce_finCons_neg {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 1)) (x : g.V.Carrier) (ys : Fin k → g.V.Carrier) :
    ω.toFun (finCons (g.V.neg x) ys) = M.V.neg (ω.toFun (finCons x ys)) := by
  rw [← qs_neg_one_smul g.V, ce_finCons_smul, qs_neg_one_smul M.V]

private theorem ce_finCons_zero {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 1)) (ys : Fin k → g.V.Carrier) :
    ω.toFun (finCons g.V.zero ys) = M.V.zero :=
  ce_map_zero_of_eq ω ⟨0, Nat.zero_lt_succ k⟩ (finCons g.V.zero ys) rfl

private theorem ce_swap {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin k → g.V.Carrier) {i j : Fin k} (hij : i ≠ j) :
    ω.toFun (finUpdate (finUpdate xs i (xs j)) j (xs i)) = M.V.neg (ω.toFun xs) := by
  let a := xs i
  let b := xs j
  let ys := finUpdate (finUpdate xs i (g.V.add a b)) j (g.V.add a b)
  have halt : ω.toFun ys = M.V.zero := by
    apply ω.map_alt ys i j hij
    simp [ys, finUpdate, hij]
  have hexp : ω.toFun ys =
      M.V.add
        (M.V.add (ω.toFun (finUpdate (finUpdate xs i a) j a))
                 (ω.toFun (finUpdate (finUpdate xs i a) j b)))
        (M.V.add (ω.toFun (finUpdate (finUpdate xs i b) j a))
                 (ω.toFun (finUpdate (finUpdate xs i b) j b))) := by
    dsimp only [ys]
    rw [finUpdate_comm xs hij, ω.map_add, finUpdate_comm xs (Ne.symm hij),
        finUpdate_comm xs (Ne.symm hij), ω.map_add, ω.map_add]
  have h1 : ω.toFun (finUpdate (finUpdate xs i a) j a) = M.V.zero :=
    ω.map_alt _ i j hij (by simp [finUpdate, hij])
  have h4 : ω.toFun (finUpdate (finUpdate xs i b) j b) = M.V.zero :=
    ω.map_alt _ i j hij (by simp [finUpdate, hij])
  have h2 : finUpdate (finUpdate xs i a) j b = xs := by
    dsimp only [a, b]
    rw [finUpdate_self, finUpdate_self]
  rw [h1, h4, h2, M.V.zero_add, M.V.add_zero] at hexp
  rw [halt] at hexp
  exact qs_neg_eq_of_add_eq_zero M.V hexp.symm

private theorem ce_finCons_finCons_swap {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 2)) (a b : g.V.Carrier) (ys : Fin k → g.V.Carrier) :
    ω.toFun (finCons a (finCons b ys)) = M.V.neg (ω.toFun (finCons b (finCons a ys))) := by
  have h := ce_swap ω (finCons b (finCons a ys))
    (i := ⟨0, Nat.zero_lt_succ (k + 1)⟩) (j := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩)
    (by intro heq; have hv : (0 : Nat) = 1 := congrArg Fin.val heq; omega)
  have heq : finUpdate (finUpdate (finCons b (finCons a ys)) ⟨0, Nat.zero_lt_succ (k + 1)⟩
      ((finCons b (finCons a ys)) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩))
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩
      ((finCons b (finCons a ys)) ⟨0, Nat.zero_lt_succ (k + 1)⟩) =
      finCons a (finCons b ys) := by
    funext r
    rcases r with ⟨m, hm⟩
    match m, hm with
    | 0, _ => rfl
    | 1, _ => rfl
    | m + 2, _ => rfl
  rw [heq] at h
  exact h

private theorem ce_finDelete_eq_of_eq {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier)
    {a b : Fin (k + 1)} (hab : a.1 < b.1) (heq : xs a = xs b) :
    ω.toFun (finDelete b xs) = M.V.smul (signQ (b.1 - a.1 - 1)) (ω.toFun (finDelete a xs)) := by
  suffices hgen : ∀ (d : Nat) (xs : Fin (k + 1) → g.V.Carrier) (a b : Fin (k + 1)),
      a.1 < b.1 → b.1 - a.1 - 1 = d → xs a = xs b →
      ω.toFun (finDelete b xs) = M.V.smul (signQ d) (ω.toFun (finDelete a xs)) by
    exact hgen (b.1 - a.1 - 1) xs a b hab rfl heq
  intro d
  induction d with
  | zero =>
    intro xs a b hab hd hxs
    rw [signQ_zero, M.V.one_smul]
    congr 1
    funext r
    unfold finDelete
    by_cases h1 : r.1 < b.1
    · by_cases h2 : r.1 < a.1
      · simp [h1, h2]
      · have hra : r.1 = a.1 := by omega
        have hrb : r.1 + 1 = b.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hA : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a := Fin.ext hra
        have hB : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) = b := Fin.ext hrb
        rw [hA, hB, hxs]
    · have h2 : ¬(r.1 < a.1) := by omega
      simp [h1, h2]
  | succ d ih =>
    intro xs a b hab hd hxs
    let a1 : Fin (k + 1) := ⟨a.1 + 1, by omega⟩
    let ys : Fin (k + 1) → g.V.Carrier := finUpdate (finUpdate xs a (xs a1)) a1 (xs a)
    have ha_lt_k : a.1 < k := by omega
    have ha1_lt_k : a.1 + 1 < k := by omega
    let ia : Fin k := ⟨a.1, ha_lt_k⟩
    let ia1 : Fin k := ⟨a.1 + 1, ha1_lt_k⟩
    have hia_ne : ia ≠ ia1 := by intro h; have hv : a.1 = a.1 + 1 := congrArg Fin.val h; omega
    have hswap := ce_swap ω (finDelete b xs) hia_ne
    have hdel_ys : finDelete b ys =
        finUpdate (finUpdate (finDelete b xs) ia ((finDelete b xs) ia1)) ia1 ((finDelete b xs) ia) := by
      funext r
      dsimp only [ys]
      unfold finDelete finUpdate
      by_cases hr1 : r = ia1
      · subst hr1
        have hlt1 : a.1 + 1 < b.1 := by omega
        have hlt0 : a.1 < b.1 := by omega
        simp only [ia, ia1, a1, hlt1, hlt0, ↓reduceIte]
      · by_cases hr0 : r = ia
        · subst hr0
          have hlt0 : a.1 < b.1 := by omega
          have hlt1 : a.1 + 1 < b.1 := by omega
          have hne_a_a1 : a ≠ a1 := by intro h; have hv : a.1 = a.1 + 1 := congrArg Fin.val h; omega
          simp only [ia, ia1, a1, hlt0, hlt1, hr1, hne_a_a1, ↓reduceIte]
        · by_cases hrb : r.1 < b.1
          · have hne0 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
              intro h; apply hr0; apply Fin.ext; exact (congrArg Fin.val h : r.1 = a.1)
            have hne1 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a1 := by
              intro h; apply hr1; apply Fin.ext; exact (congrArg Fin.val h : r.1 = a.1 + 1)
            simp only [hrb, hr0, hr1, hne0, hne1, ↓reduceIte]
          · have hne0 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ a := by
              intro h; have hv : r.1 + 1 = a.1 := congrArg Fin.val h; omega
            have hne1 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ a1 := by
              intro h; have hv : r.1 + 1 = a.1 + 1 := congrArg Fin.val h; omega
            simp only [hrb, hr0, hr1, hne0, hne1, ↓reduceIte]
    have hdel_a1 : finDelete a1 ys = finDelete a xs := by
      funext r
      dsimp only [ys]
      unfold finDelete finUpdate
      by_cases hr1 : r.1 < a.1 + 1
      · by_cases hr0 : r.1 < a.1
        · have hne0 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
            intro h; have hv : r.1 = a.1 := congrArg Fin.val h; omega
          have hne1 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a1 := by
            intro h; have hv : r.1 = a.1 + 1 := congrArg Fin.val h; omega
          simp only [a1, hr1, hr0, hne0, hne1, ↓reduceIte]
        · have hra : r.1 = a.1 := by omega
          have heqa : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a := Fin.ext hra
          have hnea1 : (⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a1 := by
            intro h; have hv : r.1 = a.1 + 1 := congrArg Fin.val h; omega
          have hr1' : r.1 < a1.1 := hr1
          have ha_ne_a1 : a ≠ a1 := by intro h; have hv : a.1 = a.1 + 1 := congrArg Fin.val h; omega
          have h2 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) = a1 := fin_mk_eq (by omega)
          simp only [hr1', hr0, heqa, h2, ha_ne_a1, ↓reduceIte]
      · have hr0 : ¬(r.1 < a.1) := by omega
        have hne0 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ a := by
          intro h; have hv : r.1 + 1 = a.1 := congrArg Fin.val h; omega
        have hne1 : (⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ : Fin (k + 1)) ≠ a1 := by
          intro h; have hv : r.1 + 1 = a.1 + 1 := congrArg Fin.val h; omega
        simp only [a1, hr1, hr0, hne0, hne1, ↓reduceIte]
    have hys_eq : ys a1 = ys b := by
      dsimp only [ys]; unfold finUpdate
      have hba : b ≠ a := by intro h; have hv : b.1 = a.1 := congrArg Fin.val h; omega
      have hba1 : b ≠ a1 := by intro h; have hv : b.1 = a.1 + 1 := congrArg Fin.val h; omega
      simp [hba, hba1, hxs]
    have hrec := ih ys a1 b (by dsimp [a1]; omega) (by dsimp [a1]; omega) hys_eq
    rw [hdel_ys, hswap, hdel_a1] at hrec
    have hneg := congrArg M.V.neg hrec
    rw [qs_neg_neg, ← qs_neg_smul, ← signQ_succ] at hneg
    exact hneg

private theorem ce_finCons_finDelete_eq_of_eq {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M (k + 1)) (z : g.V.Carrier) (xs : Fin (k + 1) → g.V.Carrier)
    {a b : Fin (k + 1)} (hab : a.1 < b.1) (heq : xs a = xs b) :
    ω.toFun (finCons z (finDelete b xs)) =
    M.V.smul (signQ (b.1 - a.1 - 1)) (ω.toFun (finCons z (finDelete a xs))) := by
  let zs : Fin (k + 2) → g.V.Carrier := finCons z xs
  let a' : Fin (k + 2) := ⟨a.1 + 1, Nat.add_lt_add_right a.2 1⟩
  let b' : Fin (k + 2) := ⟨b.1 + 1, Nat.add_lt_add_right b.2 1⟩
  have h := ce_finDelete_eq_of_eq ω zs (a := a') (b := b') (by dsimp [a', b']; omega) (by exact heq)
  rw [finDelete_finCons_succ, finDelete_finCons_succ] at h
  have hd : b'.1 - a'.1 - 1 = b.1 - a.1 - 1 := by dsimp [a', b']; omega
  rw [hd] at h
  exact h

/-- `ceDiffAct` is additive in each coordinate. -/
private theorem ceDiffAct_map_add {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (p : Fin (k + 1)) (xs : Fin (k + 1) → g.V.Carrier)
    (x y : g.V.Carrier) :
    ceDiffAct ω (finUpdate xs p (g.V.add x y)) =
    M.V.add (ceDiffAct ω (finUpdate xs p x)) (ceDiffAct ω (finUpdate xs p y)) := by
  unfold ceDiffAct
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [← M.V.smul_add]
  congr 1
  by_cases hip : i = p
  · subst hip
    simp only [finUpdate, ↓reduceIte, finDelete_finUpdate_eq]
    exact M.act_add_left x y _
  · have hne : i ≠ p := hip
    simp only [finUpdate, hne, ↓reduceIte]
    by_cases hlt : p.1 < i.1
    · rw [finDelete_finUpdate_lt hlt, finDelete_finUpdate_lt hlt, finDelete_finUpdate_lt hlt,
          ω.map_add, M.act_add_right]
    · have hgt : i.1 < p.1 := by omega
      rw [finDelete_finUpdate_gt hgt, finDelete_finUpdate_gt hgt, finDelete_finUpdate_gt hgt,
          ω.map_add, M.act_add_right]

/-- `ceDiffAct` is `ℚ`-homogeneous in each coordinate. -/
private theorem ceDiffAct_map_smul {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (p : Fin (k + 1)) (xs : Fin (k + 1) → g.V.Carrier)
    (c : ℚ) (x : g.V.Carrier) :
    ceDiffAct ω (finUpdate xs p (g.V.smul c x)) =
    M.V.smul c (ceDiffAct ω (finUpdate xs p x)) := by
  unfold ceDiffAct
  rw [← finSum_smul]
  apply finSum_congr
  intro i
  rw [← M.V.mul_smul, Rat.mul_comm c (signQ i.1), M.V.mul_smul]
  congr 1
  by_cases hip : i = p
  · subst hip
    simp only [finUpdate, ↓reduceIte, finDelete_finUpdate_eq]
    exact M.act_smul_left c x _
  · have hne : i ≠ p := hip
    simp only [finUpdate, hne, ↓reduceIte]
    by_cases hlt : p.1 < i.1
    · rw [finDelete_finUpdate_lt hlt, finDelete_finUpdate_lt hlt, ω.map_smul, M.act_smul_right]
    · have hgt : i.1 < p.1 := by omega
      rw [finDelete_finUpdate_gt hgt, finDelete_finUpdate_gt hgt, ω.map_smul, M.act_smul_right]

/-- `ceDiffBrk` is additive in each coordinate. -/
private theorem ceDiffBrk_map_add {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (p : Fin (k + 1)) (xs : Fin (k + 1) → g.V.Carrier)
    (x y : g.V.Carrier) :
    ceDiffBrk ω (finUpdate xs p (g.V.add x y)) =
    M.V.add (ceDiffBrk ω (finUpdate xs p x)) (ceDiffBrk ω (finUpdate xs p y)) := by
  cases k with
  | zero => exact (M.V.add_zero M.V.zero).symm
  | succ k' =>
    unfold ceDiffBrk
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rw [← finSum_add]
    apply finSum_congr
    intro i
    by_cases hij : i.1 < j.1
    · simp only [hij, ↓reduceIte]
      rw [← M.V.smul_add]
      congr 1
      set i' : Fin (k' + 2) := ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 1))⟩
      by_cases hjp : j = p
      · subst hjp
        have hip : i' ≠ j := by intro h; have hv : i.1 = j.1 := congrArg Fin.val h; omega
        simp only [finUpdate, ↓reduceIte, hip, finDelete_finUpdate_eq]
        rw [g.bracket_add_right, ce_finCons_add]
      · by_cases hip : i' = p
        · subst hip
          have hne_ji : j ≠ i' := hjp
          have hlt_ij : i'.1 < j.1 := hij
          simp only [finUpdate, ↓reduceIte, hne_ji]
          rw [finDelete_finUpdate_lt hlt_ij, finDelete_finUpdate_lt hlt_ij,
              finDelete_finUpdate_lt hlt_ij]
          have hsame : (⟨i'.1, by omega⟩ : Fin (k' + 1)) = i := Fin.ext rfl
          rw [hsame, finDelete_finUpdate_eq, finDelete_finUpdate_eq, finDelete_finUpdate_eq,
              g.bracket_add_left, ce_finCons_add]
        · have hne_jp : j ≠ p := hjp
          have hne_ip : i' ≠ p := hip
          simp only [finUpdate, hne_jp, hne_ip, ↓reduceIte]
          by_cases hpj : p.1 < j.1
          · rw [finDelete_finUpdate_lt hpj, finDelete_finUpdate_lt hpj, finDelete_finUpdate_lt hpj]
            by_cases hpi : p.1 < i.1
            · rw [finDelete_finUpdate_lt (p := ⟨p.1, by omega⟩) hpi,
                  finDelete_finUpdate_lt (p := ⟨p.1, by omega⟩) hpi,
                  finDelete_finUpdate_lt (p := ⟨p.1, by omega⟩) hpi,
                  finCons_finUpdate_succ, finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_add]
            · have hip' : i.1 < p.1 := by
                have : p.1 ≠ i.1 := by intro h; apply hne_ip; apply Fin.ext; exact h.symm
                omega
              rw [finDelete_finUpdate_gt (p := ⟨p.1, by omega⟩) hip',
                  finDelete_finUpdate_gt (p := ⟨p.1, by omega⟩) hip',
                  finDelete_finUpdate_gt (p := ⟨p.1, by omega⟩) hip',
                  finCons_finUpdate_succ, finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_add]
          · have hjp' : j.1 < p.1 := by
              have : j.1 ≠ p.1 := by intro h; apply hne_jp; apply Fin.ext; exact h
              omega
            have hip' : i.1 < p.1 - 1 := by omega
            rw [finDelete_finUpdate_gt hjp', finDelete_finUpdate_gt hjp', finDelete_finUpdate_gt hjp',
                finDelete_finUpdate_gt (p := ⟨p.1 - 1, by omega⟩) hip',
                finDelete_finUpdate_gt (p := ⟨p.1 - 1, by omega⟩) hip',
                finDelete_finUpdate_gt (p := ⟨p.1 - 1, by omega⟩) hip',
                finCons_finUpdate_succ, finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_add]
    · simp [hij, M.V.add_zero]

/-- `ceDiffBrk` is `ℚ`-homogeneous in each coordinate. -/
private theorem ceDiffBrk_map_smul {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (p : Fin (k + 1)) (xs : Fin (k + 1) → g.V.Carrier)
    (c : ℚ) (x : g.V.Carrier) :
    ceDiffBrk ω (finUpdate xs p (g.V.smul c x)) =
    M.V.smul c (ceDiffBrk ω (finUpdate xs p x)) := by
  cases k with
  | zero => exact (qs_smul_zero M.V c).symm
  | succ k' =>
    unfold ceDiffBrk
    rw [← finSum_smul]
    apply finSum_congr
    intro j
    rw [← finSum_smul]
    apply finSum_congr
    intro i
    by_cases hij : i.1 < j.1
    · simp only [hij, ↓reduceIte]
      rw [← M.V.mul_smul, Rat.mul_comm c (signQ (i.1 + j.1)), M.V.mul_smul]
      congr 1
      set i' : Fin (k' + 2) := ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 1))⟩
      by_cases hjp : j = p
      · subst hjp
        have hip : i' ≠ j := by intro h; have hv : i.1 = j.1 := congrArg Fin.val h; omega
        simp only [finUpdate, ↓reduceIte, hip, finDelete_finUpdate_eq]
        rw [lie_bracket_smul_right, ce_finCons_smul]
      · by_cases hip : i' = p
        · subst hip
          have hne_ji : j ≠ i' := hjp
          have hlt_ij : i'.1 < j.1 := hij
          simp only [finUpdate, ↓reduceIte, hne_ji]
          rw [finDelete_finUpdate_lt hlt_ij, finDelete_finUpdate_lt hlt_ij]
          have hsame : (⟨i'.1, by omega⟩ : Fin (k' + 1)) = i := Fin.ext rfl
          rw [hsame, finDelete_finUpdate_eq, finDelete_finUpdate_eq,
              g.bracket_smul_left, ce_finCons_smul]
        · have hne_jp : j ≠ p := hjp
          have hne_ip : i' ≠ p := hip
          simp only [finUpdate, hne_jp, hne_ip, ↓reduceIte]
          by_cases hpj : p.1 < j.1
          · rw [finDelete_finUpdate_lt hpj, finDelete_finUpdate_lt hpj]
            by_cases hpi : p.1 < i.1
            · rw [finDelete_finUpdate_lt (p := ⟨p.1, by omega⟩) hpi,
                  finDelete_finUpdate_lt (p := ⟨p.1, by omega⟩) hpi,
                  finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_smul]
            · have hip' : i.1 < p.1 := by
                have : p.1 ≠ i.1 := by intro h; apply hne_ip; apply Fin.ext; exact h.symm
                omega
              rw [finDelete_finUpdate_gt (p := ⟨p.1, by omega⟩) hip',
                  finDelete_finUpdate_gt (p := ⟨p.1, by omega⟩) hip',
                  finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_smul]
          · have hjp' : j.1 < p.1 := by
              have : j.1 ≠ p.1 := by intro h; apply hne_jp; apply Fin.ext; exact h
              omega
            have hip' : i.1 < p.1 - 1 := by omega
            rw [finDelete_finUpdate_gt hjp', finDelete_finUpdate_gt hjp',
                finDelete_finUpdate_gt (p := ⟨p.1 - 1, by omega⟩) hip',
                finDelete_finUpdate_gt (p := ⟨p.1 - 1, by omega⟩) hip',
                finCons_finUpdate_succ, finCons_finUpdate_succ, ω.map_smul]
    · simp [hij, qs_smul_zero]

/-- `ceDiffAct` is alternating. -/
private theorem ceDiffAct_map_alt {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier)
    {a b : Fin (k + 1)} (hab : a.1 < b.1) (heq : xs a = xs b) :
    ceDiffAct ω xs = M.V.zero := by
  unfold ceDiffAct
  have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  rw [finSum_pair M.V hab_ne _ (fun i hia hib => by
    have hzero : ω.toFun (finDelete i xs) = M.V.zero := by
      by_cases hia' : i.1 < a.1
      · apply ω.map_alt _ ⟨a.1 - 1, by omega⟩ ⟨b.1 - 1, by omega⟩
        · intro h; have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h; omega
        · unfold finDelete
          have h1 : ¬(a.1 - 1 < i.1) := by omega
          have h2 : ¬(b.1 - 1 < i.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hA : (⟨a.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = a := fin_mk_eq_fin (by omega)
          have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = b := fin_mk_eq_fin (by omega)
          rw [hA, hB, heq]
      · by_cases hib' : i.1 < b.1
        · have hai : a.1 < i.1 := by
            have : i.1 ≠ a.1 := by intro h; apply hia; exact Fin.ext h
            omega
          apply ω.map_alt _ ⟨a.1, by omega⟩ ⟨b.1 - 1, by omega⟩
          · intro h; have hv : a.1 = b.1 - 1 := congrArg Fin.val h; omega
          · unfold finDelete
            have h1 : a.1 < i.1 := hai
            have h2 : ¬(b.1 - 1 < i.1) := by omega
            simp only [h1, h2, ↓reduceIte]
            have hA : (⟨a.1, by omega⟩ : Fin (k + 1)) = a := Fin.ext rfl
            have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = b := fin_mk_eq_fin (by omega)
            rw [hA, hB, heq]
        · have hbi : b.1 < i.1 := by
            have : i.1 ≠ b.1 := by intro h; apply hib; exact Fin.ext h
            omega
          apply ω.map_alt _ ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
          · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · unfold finDelete
            have h1 : a.1 < i.1 := by omega
            have h2 : b.1 < i.1 := hbi
            simp only [h1, h2, ↓reduceIte]
            exact heq
    rw [hzero, mod_act_zero_right, qs_smul_zero])]
  rw [← heq, ce_finDelete_eq_of_eq ω xs hab heq, M.act_smul_right, ← M.V.mul_smul,
      ← signQ_add]
  have hopp : signQ (b.1 + (b.1 - a.1 - 1)) = -signQ a.1 :=
    signQ_opp_of_parity (by omega)
  rw [hopp, qs_neg_smul, M.V.add_neg]

/-- `ceDiffBrk` is alternating. -/
private theorem ceDiffBrk_map_alt {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier)
    {a b : Fin (k + 1)} (hab : a.1 < b.1) (heq : xs a = xs b) :
    ceDiffBrk ω xs = M.V.zero := by
  cases k with
  | zero => rfl
  | succ k' =>
    unfold ceDiffBrk
    dsimp only
    -- Rewrite as a double sum over i, j : Fin (k' + 2)
    let term (i j : Fin (k' + 2)) : M.V.Carrier :=
      if h : i.1 < j.1 then
        M.V.smul (signQ (i.1 + j.1))
          (ω.toFun (finCons (g.bracket (xs i) (xs j))
            (finDelete ⟨i.1, by omega⟩ (finDelete j xs))))
      else M.V.zero
    have hrew : finSum M.V (k' + 2) (fun j => finSum M.V (k' + 1) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (ω.toFun (finCons
              (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 1))⟩) (xs j))
              (finDelete i (finDelete j xs))))
        else M.V.zero)) =
      finSum M.V (k' + 2) (fun j => finSum M.V (k' + 2) (fun i => term i j)) := by
      apply finSum_congr
      intro j
      symm
      rw [finSum_extend_last M.V (k' + 1) (fun i => term i j) (by
        dsimp only [term]
        have h : ¬(k' + 1 < j.1) := by omega
        simp [h])]
      apply finSum_congr
      intro i
      dsimp only [term]
      by_cases h : i.1 < j.1 <;> simp [h]
    rw [hrew]
    -- Split into pairs involving a or b vs neither
    have hneither : ∀ i j : Fin (k' + 2), i ≠ a → i ≠ b → j ≠ a → j ≠ b → term i j = M.V.zero := by
      intro i j hia hib hja hjb
      dsimp only [term]
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceDIte]
        -- finDelete j xs has two equal entries from a, b, and finDelete i still has them!
        let ys := finDelete j xs
        have hja_ne : a.1 ≠ j.1 := by intro h; apply hja; exact Fin.ext h.symm
        have hjb_ne : b.1 ≠ j.1 := by intro h; apply hjb; exact Fin.ext h.symm
        let a1 : Fin (k' + 1) := if ha : a.1 < j.1 then ⟨a.1, by omega⟩ else ⟨a.1 - 1, by omega⟩
        let b1 : Fin (k' + 1) := if hb : b.1 < j.1 then ⟨b.1, by omega⟩ else ⟨b.1 - 1, by omega⟩
        have hab1 : a1.1 < b1.1 := by
          dsimp only [a1, b1]
          by_cases ha : a.1 < j.1 <;> by_cases hb : b.1 < j.1 <;> simp only [ha, hb, ↓reduceDIte] <;> omega
        have hys_ab : ys a1 = ys b1 := by
          dsimp only [ys, a1, b1]
          unfold finDelete
          by_cases h1 : a.1 < j.1 <;> by_cases h2 : b.1 < j.1
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            exact heq
          · have h2' : ¬(b.1 - 1 < j.1) := by omega
            simp only [h1, h2, h2', ↓reduceDIte, ↓reduceIte]
            have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = b := fin_mk_eq_fin (by omega)
            rw [hB, heq]
          · omega
          · have h1' : ¬(a.1 - 1 < j.1) := by omega
            have h2' : ¬(b.1 - 1 < j.1) := by omega
            simp only [h1, h2, h1', h2', ↓reduceDIte, ↓reduceIte]
            have hA : (⟨a.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = a := fin_mk_eq_fin (by omega)
            have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = b := fin_mk_eq_fin (by omega)
            rw [hA, hB, heq]
        let ii : Fin (k' + 1) := ⟨i.1, by omega⟩
        have hi_a1 : ii.1 ≠ a1.1 := by
          have : i.1 ≠ a.1 := by intro h; apply hia; exact Fin.ext h
          dsimp only [ii, a1]; by_cases ha : a.1 < j.1 <;> simp only [ha, ↓reduceDIte] <;> omega
        have hi_b1 : ii.1 ≠ b1.1 := by
          have : i.1 ≠ b.1 := by intro h; apply hib; exact Fin.ext h
          dsimp only [ii, b1]; by_cases hb : b.1 < j.1 <;> simp only [hb, ↓reduceDIte] <;> omega
        let a2 : Fin k' := if ha : a1.1 < ii.1 then ⟨a1.1, by omega⟩ else ⟨a1.1 - 1, by omega⟩
        let b2 : Fin k' := if hb : b1.1 < ii.1 then ⟨b1.1, by omega⟩ else ⟨b1.1 - 1, by omega⟩
        have hab2 : a2 ≠ b2 := by
          intro h; have hv := congrArg Fin.val h
          dsimp only [a2, b2] at hv
          by_cases ha : a1.1 < ii.1 <;> by_cases hb : b1.1 < ii.1 <;>
            simp only [ha, hb, ↓reduceDIte] at hv <;> omega
        have hzs_ab : finDelete ii ys a2 = finDelete ii ys b2 := by
          dsimp only [a2, b2]; unfold finDelete
          by_cases h1 : a1.1 < ii.1 <;> by_cases h2 : b1.1 < ii.1
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; exact hys_ab
          · have h2' : ¬(b1.1 - 1 < ii.1) := by omega
            simp only [h1, h2, h2', ↓reduceDIte, ↓reduceIte]
            have hB : (⟨b1.1 - 1 + 1, by omega⟩ : Fin (k' + 1)) = b1 := fin_mk_eq_fin (by omega)
            rw [hB, hys_ab]
          · omega
          · have h1' : ¬(a1.1 - 1 < ii.1) := by omega
            have h2' : ¬(b1.1 - 1 < ii.1) := by omega
            simp only [h1, h2, h1', h2', ↓reduceDIte, ↓reduceIte]
            have hA : (⟨a1.1 - 1 + 1, by omega⟩ : Fin (k' + 1)) = a1 := fin_mk_eq_fin (by omega)
            have hB : (⟨b1.1 - 1 + 1, by omega⟩ : Fin (k' + 1)) = b1 := fin_mk_eq_fin (by omega)
            rw [hA, hB, hys_ab]
        have hw0 : ω.toFun (finCons (g.bracket (xs i) (xs j)) (finDelete ii ys)) = M.V.zero :=
          ω.map_alt _ ⟨a2.1 + 1, Nat.add_lt_add_right a2.2 1⟩ ⟨b2.1 + 1, Nat.add_lt_add_right b2.2 1⟩
            (by intro h; apply hab2; apply Fin.ext; have hv : a2.1 + 1 = b2.1 + 1 := congrArg Fin.val h; omega)
            hzs_ab
        rw [hw0, qs_smul_zero]
      · simp [hij]
    -- Also term a b = 0 and term b a = 0
    have htab : term a b = M.V.zero := by
      dsimp only [term]
      simp only [hab, ↓reduceDIte, ← heq, g.bracket_self, ce_finCons_zero, qs_smul_zero]
    have htba : term b a = M.V.zero := by
      dsimp only [term]
      have h : ¬(b.1 < a.1) := by omega
      simp [h]
    -- Symmetrize into S(r) = term a r + term r a + term b r + term r b for r ∉ {a, b}
    have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
    -- Rewrite double sum as ∑ r, (if r = a ∨ r = b then 0 else term a r + term r a + term b r + term r b)
    have hsum_eq :
        finSum M.V (k' + 2) (fun j => finSum M.V (k' + 2) (fun i => term i j)) =
        finSum M.V (k' + 2) (fun r =>
          if r = a ∨ r = b then M.V.zero
          else M.V.add (M.V.add (term a r) (term r a)) (M.V.add (term b r) (term r b))) := by
      -- First split outer j into j = a, j = b, and j ≠ a, b
      have hdecomp : ∀ j : Fin (k' + 2),
          finSum M.V (k' + 2) (fun i => term i j) =
          M.V.add (if j = a ∨ j = b then finSum M.V (k' + 2) (fun i => term i j) else M.V.zero)
                  (if j = a ∨ j = b then M.V.zero else M.V.add (term a j) (term b j)) := by
        intro j
        by_cases hj : j = a ∨ j = b
        · simp [hj, M.V.add_zero]
        · simp only [hj, ↓reduceIte, M.V.zero_add]
          exact finSum_pair M.V hab_ne (fun i => term i j)
            (fun i hia hib => hneither i j hia hib (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)))
      rw [finSum_congr M.V hdecomp, finSum_add]
      -- First part: j ∈ {a, b}
      have hpart1 : finSum M.V (k' + 2)
          (fun j => if j = a ∨ j = b then finSum M.V (k' + 2) (fun i => term i j) else M.V.zero) =
          finSum M.V (k' + 2) (fun r =>
            if r = a ∨ r = b then M.V.zero else M.V.add (term r a) (term r b)) := by
        rw [finSum_pair M.V hab_ne _ (fun j hja hjb => by simp [hja, hjb])]
        rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), ← finSum_add]
        apply finSum_congr
        intro r
        by_cases hr : r = a ∨ r = b
        · simp only [hr, ↓reduceIte]
          rcases hr with hra | hrb
          · rw [hra]
            have haa : term a a = M.V.zero := by dsimp only [term]; simp
            rw [haa, htab, M.V.add_zero]
          · rw [hrb]
            have hbb : term b b = M.V.zero := by dsimp only [term]; simp
            rw [htba, hbb, M.V.add_zero]
        · simp [hr]
      rw [hpart1, ← finSum_add]
      apply finSum_congr
      intro r
      by_cases hr : r = a ∨ r = b
      · simp [hr, M.V.add_zero]
      · simp only [hr, ↓reduceIte]
        rw [M.V.add_comm (M.V.add (term r a) (term r b)), qs_add_four]
    rw [hsum_eq]
    rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun r => by
      by_cases hr : r = a ∨ r = b
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hra : r ≠ a := fun h => hr (Or.inl h)
        have hrb : r ≠ b := fun h => hr (Or.inr h)
        by_cases h1 : r.1 < a.1
        · -- Case r < a < b: term a r = 0, term b r = 0
          have har : term a r = M.V.zero := by dsimp only [term]; have : ¬(a.1 < r.1) := (by omega); simp [this]
          have hbr : term b r = M.V.zero := by dsimp only [term]; have : ¬(b.1 < r.1) := (by omega); simp [this]
          rw [har, hbr, M.V.zero_add, M.V.zero_add]
          dsimp only [term]
          have hrb' : r.1 < b.1 := by omega
          simp only [h1, hrb', ↓reduceDIte]
          rw [finDelete_finDelete ⟨r.1, by omega⟩ a h1, finDelete_finDelete ⟨r.1, by omega⟩ b hrb']
          have hdel_eq : finDelete r xs ⟨a.1 - 1, by omega⟩ = finDelete r xs ⟨b.1 - 1, by omega⟩ := by
            unfold finDelete
            have hA1 : ¬(a.1 - 1 < r.1) := by omega
            have hB1 : ¬(b.1 - 1 < r.1) := by omega
            simp only [hA1, hB1, ↓reduceIte]
            have hA : (⟨a.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = a := fin_mk_eq_fin (by omega)
            have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = b := fin_mk_eq_fin (by omega)
            rw [hA, hB, heq]
          rw [← heq]
          have hrel := ce_finCons_finDelete_eq_of_eq ω (g.bracket (xs r) (xs a)) (finDelete r xs)
            (a := ⟨a.1 - 1, by omega⟩) (b := ⟨b.1 - 1, by omega⟩) (show a.1 - 1 < b.1 - 1 by omega) hdel_eq
          rw [hrel, ← M.V.mul_smul, ← signQ_add]
          have hopp : signQ (r.1 + b.1 + (b.1 - 1 - (a.1 - 1) - 1)) = -signQ (r.1 + a.1) :=
            signQ_opp_of_parity (by omega)
          rw [hopp, qs_neg_smul, M.V.add_neg]
        · by_cases h2 : r.1 < b.1
          · -- Case a < r < b: term r a = 0, term b r = 0
            have har' : a.1 < r.1 := by
              have : r.1 ≠ a.1 := by intro h; apply hra; exact Fin.ext h
              omega
            have hra0 : term r a = M.V.zero := by dsimp only [term]; have : ¬(r.1 < a.1) := (by omega); simp [this]
            have hbr0 : term b r = M.V.zero := by dsimp only [term]; have : ¬(b.1 < r.1) := (by omega); simp [this]
            rw [hra0, hbr0, M.V.add_zero, M.V.zero_add]
            dsimp only [term]
            simp only [har', h2, ↓reduceDIte]
            rw [finDelete_finDelete ⟨r.1, by omega⟩ b h2]
            have hdel_eq : finDelete r xs ⟨a.1, by omega⟩ = finDelete r xs ⟨b.1 - 1, by omega⟩ := by
              unfold finDelete
              have hA1 : a.1 < r.1 := har'
              have hB1 : ¬(b.1 - 1 < r.1) := by omega
              simp only [hA1, hB1, ↓reduceIte]
              have hA : (⟨a.1, by omega⟩ : Fin (k' + 2)) = a := Fin.ext rfl
              have hB : (⟨b.1 - 1 + 1, by omega⟩ : Fin (k' + 2)) = b := fin_mk_eq_fin (by omega)
              rw [hA, hB, heq]
            rw [← heq, lie_bracket_antisymm g (xs r) (xs a), ce_finCons_neg, qs_smul_neg]
            have hrel := ce_finCons_finDelete_eq_of_eq ω (g.bracket (xs a) (xs r)) (finDelete r xs)
              (a := ⟨a.1, by omega⟩) (b := ⟨b.1 - 1, by omega⟩) (show a.1 < b.1 - 1 by omega) hdel_eq
            rw [hrel, ← M.V.mul_smul, ← signQ_add]
            have hsame : signQ (r.1 + b.1 + (b.1 - 1 - a.1 - 1)) = signQ (a.1 + r.1) :=
              signQ_mod_eq (by omega)
            rw [hsame, M.V.add_neg]
          · -- Case a < b < r: term r a = 0, term r b = 0
            have hbr' : b.1 < r.1 := by
              have : r.1 ≠ b.1 := by intro h; apply hrb; exact Fin.ext h
              omega
            have har' : a.1 < r.1 := by omega
            have hra0 : term r a = M.V.zero := by dsimp only [term]; have : ¬(r.1 < a.1) := (by omega); simp [this]
            have hrb0 : term r b = M.V.zero := by dsimp only [term]; have : ¬(r.1 < b.1) := (by omega); simp [this]
            rw [hra0, hrb0, M.V.add_zero, M.V.add_zero]
            dsimp only [term]
            simp only [har', hbr', ↓reduceDIte]
            have hdel_eq : finDelete r xs ⟨a.1, by omega⟩ = finDelete r xs ⟨b.1, by omega⟩ := by
              unfold finDelete
              simp only [har', hbr', ↓reduceIte]
              exact heq
            rw [← heq]
            have hrel := ce_finCons_finDelete_eq_of_eq ω (g.bracket (xs a) (xs r)) (finDelete r xs)
              (a := ⟨a.1, by omega⟩) (b := ⟨b.1, by omega⟩) hab hdel_eq
            rw [hrel, ← M.V.mul_smul, ← signQ_add]
            have hopp : signQ (b.1 + r.1 + (b.1 - a.1 - 1)) = -signQ (a.1 + r.1) :=
              signQ_opp_of_parity (by omega)
            rw [hopp, qs_neg_smul, M.V.add_neg])]
    exact finSum_zero M.V (k' + 2)

/-- The Chevalley-Eilenberg differential `d_CE : C^k_CE(g, M) → C^{k+1}_CE(g, M)`. -/
private def ceDiff {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) : CECochain g M (k + 1) where
  toFun := ceDiffFun ω
  map_add i xs x y := by
    unfold ceDiffFun
    rw [ceDiffAct_map_add, ceDiffBrk_map_add, qs_add_four]
  map_smul i xs c x := by
    unfold ceDiffFun
    rw [ceDiffAct_map_smul, ceDiffBrk_map_smul, M.V.smul_add]
  map_alt xs i j hij heq := by
    unfold ceDiffFun
    by_cases hlt : i.1 < j.1
    · rw [ceDiffAct_map_alt ω xs hlt heq, ceDiffBrk_map_alt ω xs hlt heq, M.V.add_zero]
    · have hgt : j.1 < i.1 := by
        have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
      rw [ceDiffAct_map_alt ω xs hgt heq.symm, ceDiffBrk_map_alt ω xs hgt heq.symm, M.V.add_zero]

/-! ### Proof of `d_CE ∘ d_CE = 0` for all degrees `k : Nat` -/

/-- `AA + BA_0 = 0` by the Lie module axiom `M.act_bracket`. -/
private theorem ceDiff_sq_AA_BA0 {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) (xs : Fin (k + 2) → g.V.Carrier) :
    M.V.add
      (finSum M.V (k + 2) (fun i =>
        M.V.smul (signQ i.1) (M.act (xs i) (ceDiffAct ω (finDelete i xs)))))
      (finSum M.V (k + 2) (fun j =>
        finSum M.V (k + 1) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (M.act (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k + 1))⟩) (xs j))
                (ω.toFun (finDelete i (finDelete j xs))))
          else M.V.zero))) =
    M.V.zero := by
  -- Expand AA into double sum over i : Fin (k+2) and r : Fin (k+1), then reindex to a, b : Fin (k+2)
  have hAA : finSum M.V (k + 2) (fun i =>
      M.V.smul (signQ i.1) (M.act (xs i) (ceDiffAct ω (finDelete i xs)))) =
    finSum M.V (k + 2) (fun b => finSum M.V (k + 1) (fun a =>
      if a.1 < b.1 then
        let a' : Fin (k + 2) := ⟨a.1, Nat.lt_trans a.2 (Nat.lt_succ_self (k + 1))⟩
        M.V.smul (signQ (a.1 + b.1))
          (M.V.add (M.act (xs b) (M.act (xs a') (ω.toFun (finDelete a (finDelete b xs)))))
                   (M.V.neg (M.act (xs a') (M.act (xs b) (ω.toFun (finDelete a (finDelete b xs)))))))
      else M.V.zero)) := by
    -- Express AA as ∑_p ∑_q (if q ≠ p then ... else 0)
    let F (p q : Fin (k + 2)) : M.V.Carrier :=
      if hlt : q.1 < p.1 then
        M.V.smul (signQ (p.1 + q.1))
          (M.act (xs p) (M.act (xs q) (ω.toFun (finDelete ⟨q.1, by omega⟩ (finDelete p xs)))))
      else if hgt : p.1 < q.1 then
        M.V.smul (signQ (p.1 + (q.1 - 1)))
          (M.act (xs p) (M.act (xs q) (ω.toFun (finDelete ⟨q.1 - 1, by omega⟩ (finDelete p xs)))))
      else M.V.zero
    have h1 : finSum M.V (k + 2) (fun p =>
        M.V.smul (signQ p.1) (M.act (xs p) (ceDiffAct ω (finDelete p xs)))) =
        finSum M.V (k + 2) (fun p => finSum M.V (k + 2) (fun q => F p q)) := by
      apply finSum_congr
      intro p
      unfold ceDiffAct
      rw [finSum_act_right, ← finSum_smul, finSum_split_at M.V p (fun q => F p q)]
      have hdiag : F p p = M.V.zero := by dsimp only [F]; simp
      rw [hdiag, M.V.zero_add]
      apply finSum_congr
      intro r
      rw [M.act_smul_right, ← M.V.mul_smul, ← signQ_add]
      dsimp only [F]
      by_cases hr : r.1 < p.1
      · simp only [hr, ↓reduceIte, ↓reduceDIte]
        unfold finDelete
        simp only [hr, ↓reduceIte]
      · have hgt : p.1 < r.1 + 1 := by omega
        have hnotlt : ¬(r.1 + 1 < p.1) := by omega
        simp only [hr, hnotlt, hgt, ↓reduceIte, ↓reduceDIte]
        unfold finDelete
        simp only [hr, ↓reduceIte]
        have hsub : r.1 + 1 - 1 = r.1 := by omega
        simp [hsub]
    rw [h1]
    -- Split F into q < p and p < q, swap indices in the p < q sum
    have hsplit : ∀ p q : Fin (k + 2),
        F p q = M.V.add (if q.1 < p.1 then F p q else M.V.zero)
                        (if p.1 < q.1 then F p q else M.V.zero) := by
      intro p q
      by_cases hlt : q.1 < p.1
      · have hgt : ¬(p.1 < q.1) := by omega
        simp [hlt, hgt, M.V.add_zero]
      · by_cases hgt : p.1 < q.1
        · simp [hlt, hgt, M.V.zero_add]
        · have heq : p = q := Fin.ext (show _ = _ by omega)
          subst heq
          have h0 : F p p = M.V.zero := by dsimp only [F]; simp
          simp [h0, M.V.add_zero]
    rw [finSum_congr M.V (fun p => finSum_congr M.V (hsplit p))]
    rw [finSum_congr M.V (fun p => finSum_add M.V (k + 2) _ _), finSum_add]
    have hcomm2 :
        finSum M.V (k + 2) (fun p => finSum M.V (k + 2) (fun q => if p.1 < q.1 then F p q else M.V.zero)) =
        finSum M.V (k + 2) (fun b => finSum M.V (k + 2) (fun a => if a.1 < b.1 then F a b else M.V.zero)) :=
      finSum_comm M.V (k + 2) (k + 2) (fun p q => if p.1 < q.1 then F p q else M.V.zero)
    rw [hcomm2, ← finSum_add]
    apply finSum_congr
    intro b
    rw [← finSum_add, finSum_extend_last M.V (k + 1) _ (by
      dsimp only
      have h : ¬(k + 1 < b.1) := by omega
      simp only [h, ↓reduceIte, M.V.add_zero])]
    apply finSum_congr
    intro a
    dsimp only
    by_cases hab : a.1 < b.1
    · simp only [hab, ↓reduceIte]
      dsimp only [F]
      have hba : ¬(b.1 < a.1) := by omega
      simp only [hab, hba, ↓reduceDIte]
      rw [← finDelete_finDelete a b hab]
      have hcomm : signQ (b.1 + a.1) = signQ (a.1 + b.1) := by rw [Nat.add_comm]
      have hopp : signQ (a.1 + (b.1 - 1)) = -signQ (a.1 + b.1) :=
        signQ_opp_of_parity (by omega)
      rw [hcomm, hopp, qs_neg_smul M.V, ← qs_smul_neg M.V, ← M.V.smul_add]
    · simp only [hab, ↓reduceIte, M.V.add_zero]
  rw [hAA, ← finSum_add]
  rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun b => by
    rw [← finSum_add]
    rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun a => by
      by_cases hab : a.1 < b.1
      · simp only [hab, ↓reduceIte]
        rw [← M.V.smul_add, M.act_bracket, M.V.add_comm (M.act (xs b) _),
            qs_add_four, qs_neg_add, M.V.add_neg, M.V.add_zero, qs_smul_zero]
      · simp only [hab, ↓reduceIte, M.V.add_zero])]
    exact finSum_zero M.V (k + 1))]
  exact finSum_zero M.V (k + 2)

/-- `AB + BA_+ = 0` by reindexing triples `(p, a, b)` with `a < b` and `p ≠ a, b`. -/
private theorem ceDiff_sq_AB_BAplus {g : LieAlg} {M : LieMod g} {k' : Nat}
    (ω : CECochain g M (k' + 1)) (xs : Fin (k' + 3) → g.V.Carrier) :
    M.V.add
      (finSum M.V (k' + 3) (fun p =>
        M.V.smul (signQ p.1) (M.act (xs p) (ceDiffBrk ω (finDelete p xs)))))
      (finSum M.V (k' + 3) (fun j =>
        finSum M.V (k' + 2) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (finSum M.V (k' + 1) (fun s =>
                M.V.smul (signQ (s.1 + 1))
                  (M.act ((finDelete i (finDelete j xs)) s)
                    (ω.toFun (finCons
                      (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                      (finDelete s (finDelete i (finDelete j xs))))))))
          else M.V.zero))) =
    M.V.zero := by
    -- Express both as triple sums over p, j : Fin (k'+3) and i : Fin (k'+2) with i < j, p ≠ i, p ≠ j
    let T (p j : Fin (k' + 3)) (i : Fin (k' + 2)) : M.V.Carrier :=
      if h : i.1 < j.1 ∧ p.1 ≠ i.1 ∧ p.1 ≠ j.1 then
        let s : Fin (k' + 1) :=
          if h1 : p.1 < i.1 then ⟨p.1, by omega⟩
          else if h2 : p.1 < j.1 then ⟨p.1 - 1, by omega⟩
          else ⟨p.1 - 2, by omega⟩
        M.V.smul (signQ (i.1 + j.1 + s.1))
          (M.act (xs p)
            (ω.toFun (finCons
              (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
              (finDelete s (finDelete i (finDelete j xs))))))
      else M.V.zero
    -- First, BA_+ = - ∑_j ∑_i ∑_p T p j i
    have hBA : finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (finSum M.V (k' + 1) (fun s =>
              M.V.smul (signQ (s.1 + 1))
                (M.act ((finDelete i (finDelete j xs)) s)
                  (ω.toFun (finCons
                    (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                    (finDelete s (finDelete i (finDelete j xs))))))))
        else M.V.zero)) =
      M.V.neg (finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
        finSum M.V (k' + 3) (fun p => T p j i)))) := by
      rw [← finSum_neg]
      apply finSum_congr; intro j
      rw [← finSum_neg]
      apply finSum_congr; intro i
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceIte]
        rw [← finSum_smul, ← finSum_neg]
        -- Split p-sum at j, then at i
        rw [finSum_split_at M.V j (fun p => M.V.neg (T p j i))]
        have hTj : T j j i = M.V.zero := by dsimp [T]; simp
        rw [hTj, qs_neg_zero, M.V.zero_add]
        rw [finSum_split_at M.V i]
        have hTi : T ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩ j i = M.V.zero := by
          dsimp [T]; simp
        simp only [hij, ↓reduceIte, hTi, qs_neg_zero, M.V.zero_add]
        apply finSum_congr; intro s
        rw [← M.V.mul_smul, signQ_succ, Rat.mul_neg]
        have hsign : signQ (i.1 + j.1) * signQ s.1 = signQ (i.1 + j.1 + s.1) :=
          (signQ_add (i.1 + j.1) s.1).symm
        -- Check the three cases for s relative to i and j
        dsimp only [T]
        by_cases hsi : s.1 < i.1
        · have hsj : s.1 < j.1 := by omega
          have hcond : i.1 < j.1 ∧ s.1 ≠ i.1 ∧ s.1 ≠ j.1 := by omega
          simp only [hsi, hsj, ↓reduceIte]
          rw [dif_pos hcond]
          simp only [↓reduceDIte]
          unfold finDelete
          simp only [hsi, hsj, ↓reduceIte]
          rw [qs_neg_smul, ← signQ_add]
        · by_cases hsj : s.1 + 1 < j.1
          · have hcond : i.1 < j.1 ∧ s.1 + 1 ≠ i.1 ∧ s.1 + 1 ≠ j.1 := by omega
            have hnot1 : ¬(s.1 + 1 < i.1) := by omega
            simp only [hsi, hsj, ↓reduceIte]
            rw [dif_pos hcond]
            simp only [hnot1, ↓reduceDIte]
            have hs_eq : (⟨s.1 + 1 - 1, by omega⟩ : Fin (k' + 1)) = s := fin_mk_eq_fin (by omega)
            have hs_nat : s.1 + 1 - 1 = s.1 := by omega
            rw [hs_eq, hs_nat]
            unfold finDelete
            simp only [hsi, hsj, ↓reduceIte]
            rw [qs_neg_smul, ← signQ_add]
          · have hcond : i.1 < j.1 ∧ s.1 + 2 ≠ i.1 ∧ s.1 + 2 ≠ j.1 := by omega
            have hnot1 : ¬(s.1 + 2 < i.1) := by omega
            have hnot2 : ¬(s.1 + 2 < j.1) := by omega
            simp only [hsi, hsj, ↓reduceIte]
            rw [dif_pos hcond]
            simp only [hnot1, hnot2, ↓reduceDIte]
            have hs_eq : (⟨s.1 + 2 - 2, by omega⟩ : Fin (k' + 1)) = s := fin_mk_eq_fin (by omega)
            have hs_nat : s.1 + 2 - 2 = s.1 := by omega
            rw [hs_eq, hs_nat]
            unfold finDelete
            simp only [hsi, hsj, ↓reduceIte]
            rw [qs_neg_smul, ← signQ_add]
      · simp only [hij, ↓reduceIte]
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun p => by dsimp [T]; simp [hij]),
            finSum_zero, qs_neg_zero]
    -- Second, AB = ∑_p ∑_j ∑_i T p j i
    have hAB : finSum M.V (k' + 3) (fun p =>
        M.V.smul (signQ p.1) (M.act (xs p) (ceDiffBrk ω (finDelete p xs)))) =
      finSum M.V (k' + 3) (fun p => finSum M.V (k' + 3) (fun j =>
        finSum M.V (k' + 2) (fun i => T p j i))) := by
      apply finSum_congr; intro p
      unfold ceDiffBrk
      rw [finSum_act_right, ← finSum_smul, finSum_split_at M.V p (fun j => finSum M.V (k' + 2) (fun i => T p j i))]
      have hTp : finSum M.V (k' + 2) (fun i => T p p i) = M.V.zero := by
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun i => by dsimp [T]; simp)]
        exact finSum_zero M.V (k' + 2)
      rw [hTp, M.V.zero_add]
      apply finSum_congr; intro j'
      rw [finSum_act_right, ← finSum_smul]
      -- Split i-sum at p (if p < k' + 2) or just match finSum over i' : Fin (k'+1)
      set j : Fin (k' + 3) := if j'.1 < p.1 then ⟨j'.1, by omega⟩ else ⟨j'.1 + 1, by omega⟩
      have hne_jp : p.1 ≠ j.1 := by dsimp only [j]; by_cases hjp : j'.1 < p.1 <;> simp only [hjp, ↓reduceIte] <;> omega
      -- Compare finSum M.V (k'+1) (inner of AB) with finSum M.V (k'+2) (fun i => T p j i)
      by_cases hp_last : p.1 = k' + 2
      · -- p = k' + 2: j = j' < p, and T p j i = 0 for i = k' + 1 (since i < j <= k'+1 => i < k'+1)
        have hjp_lt : j'.1 < p.1 := by omega
        have hTlast : T p j ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ = M.V.zero := by
          dsimp only [T, j]
          have : ¬(k' + 1 < j'.1) := by omega
          simp [hjp_lt, this]
        rw [finSum_extend_last M.V (k' + 1) (fun i => T p j i) hTlast]
        apply finSum_congr; intro i'
        by_cases hij' : i'.1 < j'.1
        · simp only [hij', ↓reduceIte]
          rw [M.act_smul_right, ← M.V.mul_smul, ← signQ_add]
          dsimp only [T, j]
          have hcond : i'.1 < j'.1 ∧ p.1 ≠ i'.1 ∧ p.1 ≠ j'.1 := by omega
          have hnot_pi : ¬(p.1 < i'.1) := by omega
          have hnot_pj : ¬(p.1 < j'.1) := by omega
          simp only [hjp_lt, ↓reduceIte]
          rw [dif_pos hcond, dif_neg hnot_pi, dif_neg hnot_pj]
          have hsign : signQ (p.1 + (i'.1 + j'.1)) = signQ (i'.1 + j'.1 + (p.1 - 2)) :=
            signQ_mod_eq (by omega)
          rw [hsign]
          apply congrArg (M.V.smul _); apply congrArg (M.act _); apply congrArg ω.toFun; congr 1
          · unfold finDelete
            have hi'p : i'.1 < p.1 := by omega
            simp only [hi'p, hjp_lt, ↓reduceIte]
          · rw [finDelete_finDelete j' p hjp_lt,
                finDelete_finDelete i' ⟨p.1 - 1, by omega⟩ (show i'.1 < p.1 - 1 by omega)]
            have h1 : (⟨p.1 - 1 - 1, by omega⟩ : Fin (k' + 1)) = ⟨p.1 - 2, by omega⟩ := fin_mk_eq (by omega)
            rw [h1]
        · simp only [hij', ↓reduceIte, mod_act_zero_right, qs_smul_zero]
          dsimp only [T, j]
          simp [hjp_lt, hij']
      · -- p < k' + 2: split i-sum at ⟨p.1, by omega⟩
        let p' : Fin (k' + 2) := ⟨p.1, by omega⟩
        rw [finSum_split_at M.V p' (fun i => T p j i)]
        have hTp' : T p j p' = M.V.zero := by dsimp [T, p']; simp
        rw [hTp', M.V.zero_add]
        apply finSum_congr; intro i'
        by_cases hij' : i'.1 < j'.1
        · simp only [hij', ↓reduceIte]
          rw [M.act_smul_right, ← M.V.mul_smul, ← signQ_add]
          dsimp only [T, j, p']
          by_cases hjp : j'.1 < p.1
          · -- i' < j' < p
            have hip : i'.1 < p.1 := by omega
            have hcond : i'.1 < j'.1 ∧ p.1 ≠ i'.1 ∧ p.1 ≠ j'.1 := by omega
            have hnot_pi : ¬(p.1 < i'.1) := by omega
            have hnot_pj : ¬(p.1 < j'.1) := by omega
            simp only [hjp, hip, ↓reduceIte]
            rw [dif_pos hcond, dif_neg hnot_pi, dif_neg hnot_pj]
            have hsign : signQ (p.1 + (i'.1 + j'.1)) = signQ (i'.1 + j'.1 + (p.1 - 2)) :=
              signQ_mod_eq (by omega)
            rw [hsign]
            apply congrArg (M.V.smul _); apply congrArg (M.act _); apply congrArg ω.toFun; congr 1
            · unfold finDelete; simp only [hip, hjp, ↓reduceIte]
            · rw [finDelete_finDelete j' p hjp,
                  finDelete_finDelete i' ⟨p.1 - 1, by omega⟩ (show i'.1 < p.1 - 1 by omega)]
              have h1 : (⟨p.1 - 1 - 1, by omega⟩ : Fin (k' + 1)) = ⟨p.1 - 2, by omega⟩ := fin_mk_eq (by omega)
              rw [h1]
          · by_cases hip : i'.1 < p.1
            · -- i' < p <= j' (so j = j' + 1 > p > i')
              have hcond : i'.1 < j'.1 + 1 ∧ p.1 ≠ i'.1 ∧ p.1 ≠ j'.1 + 1 := by omega
              have hnot_pi : ¬(p.1 < i'.1) := by omega
              have hpj_lt : p.1 < j'.1 + 1 := by omega
              simp only [hjp, hip, ↓reduceIte]
              rw [dif_pos hcond, dif_neg hnot_pi, dif_pos hpj_lt]
              have hsign : signQ (p.1 + (i'.1 + j'.1)) = signQ (i'.1 + (j'.1 + 1) + (p.1 - 1)) :=
                signQ_mod_eq (by omega)
              rw [hsign]
              apply congrArg (M.V.smul _); apply congrArg (M.act _); apply congrArg ω.toFun; congr 1
              · unfold finDelete; simp only [hip, hjp, ↓reduceIte]
              · have h1 := finDelete_finDelete (k := k' + 1) ⟨p.1, by omega⟩ ⟨j'.1 + 1, by omega⟩ hpj_lt xs
                have hj_sub : (⟨j'.1 + 1 - 1, by omega⟩ : Fin (k' + 2)) = j' := fin_mk_eq_fin (by omega)
                have hp_eq : (⟨p.1, by omega⟩ : Fin (k' + 3)) = p := fin_mk_eq_fin rfl
                rw [hj_sub, hp_eq] at h1
                rw [← h1, finDelete_finDelete (k := k') i' ⟨p.1, by omega⟩ hip]
            · -- p <= i' < j' (so i = i'+1, j = j'+1, p < i < j)
              have hcond : i'.1 + 1 < j'.1 + 1 ∧ p.1 ≠ i'.1 + 1 ∧ p.1 ≠ j'.1 + 1 := by omega
              have hpi_lt : p.1 < i'.1 + 1 := by omega
              simp only [hjp, hip, ↓reduceIte]
              rw [dif_pos hcond, dif_pos hpi_lt]
              have hsign : signQ (p.1 + (i'.1 + j'.1)) = signQ (i'.1 + 1 + (j'.1 + 1) + p.1) :=
                signQ_mod_eq (by omega)
              rw [hsign]
              apply congrArg (M.V.smul _); apply congrArg (M.act _); apply congrArg ω.toFun; congr 1
              · unfold finDelete; simp only [hip, hjp, ↓reduceIte]
              · have h1 := finDelete_finDelete (k := k' + 1) ⟨p.1, by omega⟩ ⟨j'.1 + 1, by omega⟩ (show p.1 < j'.1 + 1 by omega) xs
                have hj_sub : (⟨j'.1 + 1 - 1, by omega⟩ : Fin (k' + 2)) = j' := fin_mk_eq_fin (by omega)
                have hp_eq : (⟨p.1, by omega⟩ : Fin (k' + 3)) = p := fin_mk_eq_fin rfl
                rw [hj_sub, hp_eq] at h1
                have h2 := finDelete_finDelete (k := k') ⟨p.1, by omega⟩ ⟨i'.1 + 1, by omega⟩ hpi_lt (finDelete ⟨j'.1 + 1, by omega⟩ xs)
                have hi_sub : (⟨i'.1 + 1 - 1, by omega⟩ : Fin (k' + 1)) = i' := fin_mk_eq_fin (by omega)
                rw [hi_sub] at h2
                rw [← h1, ← h2]
        · simp only [hij', ↓reduceIte, mod_act_zero_right, qs_smul_zero]
          dsimp only [T, j, p']
          by_cases hjp : j'.1 < p.1 <;> by_cases hip : i'.1 < p.1
          · have : ¬(i'.1 < j'.1) := hij'
            simp [hjp, hip, this]
          · have : ¬(i'.1 + 1 < j'.1) := by omega
            simp [hjp, hip, this]
          · omega
          · have : ¬(i'.1 + 1 < j'.1 + 1) := by omega
            simp [hjp, hip, this]
    -- Combine hAB and hBA by commuting the p-sum past j and i!
    rw [hAB, hBA]
    have hcomm :
        finSum M.V (k' + 3) (fun p => finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i => T p j i))) =
        finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i => finSum M.V (k' + 3) (fun p => T p j i))) := by
      rw [finSum_comm]
      apply finSum_congr; intro j
      exact finSum_comm M.V (k' + 3) (k' + 2) (fun p i => T p j i)
    rw [hcomm, M.V.add_neg]

/-- `BB_0 = 0` by the Jacobi identity in `g`. -/
private theorem ceDiff_sq_BB0 {g : LieAlg} {M : LieMod g} {k' : Nat}
    (ω : CECochain g M (k' + 1)) (xs : Fin (k' + 3) → g.V.Carrier) :
    finSum M.V (k' + 3) (fun j =>
      finSum M.V (k' + 2) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (finSum M.V (k' + 1) (fun s =>
              M.V.smul (signQ (s.1 + 1))
                (ω.toFun (finCons
                  (g.bracket
                    (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                    ((finDelete i (finDelete j xs)) s))
                  (finDelete s (finDelete i (finDelete j xs)))))))
        else M.V.zero)) =
    M.V.zero := by
    -- Reindex into a triple sum over u < v < w : Fin (k' + 3)
    -- For each (i < j) and s, the third index p is determined from (i, j, s).
    -- Rewrite inner s-sum as a p-sum over Fin (k'+3) with p ≠ i, p ≠ j!
    let U (j : Fin (k' + 3)) (i : Fin (k' + 2)) (p : Fin (k' + 3)) : M.V.Carrier :=
      if h : i.1 < j.1 ∧ p.1 ≠ i.1 ∧ p.1 ≠ j.1 then
        let s : Fin (k' + 1) :=
          if h1 : p.1 < i.1 then ⟨p.1, by omega⟩
          else if h2 : p.1 < j.1 then ⟨p.1 - 1, by omega⟩
          else ⟨p.1 - 2, by omega⟩
        M.V.smul (signQ (i.1 + j.1 + s.1 + 1))
          (ω.toFun (finCons
            (g.bracket (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j)) (xs p))
            (finDelete s (finDelete i (finDelete j xs)))))
      else M.V.zero
    have hrew : finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (finSum M.V (k' + 1) (fun s =>
              M.V.smul (signQ (s.1 + 1))
                (ω.toFun (finCons
                  (g.bracket
                    (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                    ((finDelete i (finDelete j xs)) s))
                  (finDelete s (finDelete i (finDelete j xs)))))))
        else M.V.zero)) =
      finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
        finSum M.V (k' + 3) (fun p => U j i p))) := by
      apply finSum_congr; intro j
      apply finSum_congr; intro i
      by_cases hij : i.1 < j.1
      · simp only [hij, ↓reduceIte]
        rw [← finSum_smul]
        rw [finSum_split_at M.V j (fun p => U j i p)]
        have hUj : U j i j = M.V.zero := by dsimp [U]; simp
        rw [hUj, M.V.zero_add]
        rw [finSum_split_at M.V i]
        have hUi : U j i ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩ = M.V.zero := by
          dsimp [U]; simp
        simp only [hij, ↓reduceIte, hUi, M.V.zero_add]
        apply finSum_congr; intro s
        rw [← M.V.mul_smul, ← signQ_add]
        dsimp only [U]
        by_cases hsi : s.1 < i.1
        · have hsj : s.1 < j.1 := by omega
          have hcond : i.1 < j.1 ∧ s.1 ≠ i.1 ∧ s.1 ≠ j.1 := by omega
          simp only [hsi, hsj, ↓reduceIte]
          rw [dif_pos hcond]
          simp only [↓reduceDIte]
          unfold finDelete
          simp only [hsi, hsj, ↓reduceIte]
          rw [← Nat.add_assoc]
        · by_cases hsj : s.1 + 1 < j.1
          · have hcond : i.1 < j.1 ∧ s.1 + 1 ≠ i.1 ∧ s.1 + 1 ≠ j.1 := by omega
            have hnot1 : ¬(s.1 + 1 < i.1) := by omega
            simp only [hsi, hsj, ↓reduceIte]
            rw [dif_pos hcond]
            simp only [hnot1, ↓reduceDIte]
            have hs_eq : (⟨s.1 + 1 - 1, by omega⟩ : Fin (k' + 1)) = s := fin_mk_eq_fin (by omega)
            have hs_nat : s.1 + 1 - 1 = s.1 := by omega
            rw [hs_eq, hs_nat]
            unfold finDelete
            simp only [hsi, hsj, ↓reduceIte]
            rw [← Nat.add_assoc]
          · have hcond : i.1 < j.1 ∧ s.1 + 2 ≠ i.1 ∧ s.1 + 2 ≠ j.1 := by omega
            have hnot1 : ¬(s.1 + 2 < i.1) := by omega
            have hnot2 : ¬(s.1 + 2 < j.1) := by omega
            simp only [hsi, hsj, ↓reduceIte]
            rw [dif_pos hcond]
            simp only [hnot1, hnot2, ↓reduceDIte]
            have hs_eq : (⟨s.1 + 2 - 2, by omega⟩ : Fin (k' + 1)) = s := fin_mk_eq_fin (by omega)
            have hs_nat : s.1 + 2 - 2 = s.1 := by omega
            rw [hs_eq, hs_nat]
            unfold finDelete
            simp only [hsi, hsj, ↓reduceIte]
            rw [← Nat.add_assoc]
      · simp only [hij, ↓reduceIte]
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun p => by dsimp [U]; simp [hij]),
            finSum_zero]
    rw [hrew]
    -- Extend i to Fin (k' + 3) so all 3 indices have the same type Fin (k' + 3)!
    let U' (a b c : Fin (k' + 3)) : M.V.Carrier :=
      if h : a.1 < b.1 ∧ c.1 ≠ a.1 ∧ c.1 ≠ b.1 then
        U b ⟨a.1, by omega⟩ c
      else M.V.zero
    have hU'_eq : finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i => finSum M.V (k' + 3) (fun p => U j i p))) =
        finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun a => finSum M.V (k' + 3) (fun c => U' a b c))) := by
      apply finSum_congr; intro b
      symm
      rw [finSum_extend_last M.V (k' + 2) _ (by
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => by
          dsimp [U']; have : ¬(k' + 2 < b.1) := (by omega); simp [this])]
        exact finSum_zero M.V (k' + 3))]
      apply finSum_congr; intro a
      apply finSum_congr; intro c
      dsimp only [U', U]
      by_cases h : a.1 < b.1 ∧ c.1 ≠ a.1 ∧ c.1 ≠ b.1 <;> simp [h]
    rw [hU'_eq]
    -- Split U' a b c into (c < a < b), (a < c < b), (a < b < c) and reindex all three to (u < v < w)!
    have hU'_split : ∀ a b c : Fin (k' + 3),
        U' a b c =
        M.V.add
          (M.V.add (if c.1 < a.1 ∧ a.1 < b.1 then U' a b c else M.V.zero)
                   (if a.1 < c.1 ∧ c.1 < b.1 then U' a b c else M.V.zero))
          (if a.1 < b.1 ∧ b.1 < c.1 then U' a b c else M.V.zero) := by
      intro a b c
      by_cases h1 : c.1 < a.1 ∧ a.1 < b.1
      · have h2 : ¬(a.1 < c.1 ∧ c.1 < b.1) := by omega
        have h3 : ¬(a.1 < b.1 ∧ b.1 < c.1) := by omega
        rw [if_pos h1, if_neg h2, if_neg h3, M.V.add_zero, M.V.add_zero]
      · by_cases h2 : a.1 < c.1 ∧ c.1 < b.1
        · have h3 : ¬(a.1 < b.1 ∧ b.1 < c.1) := by omega
          rw [if_neg h1, if_pos h2, if_neg h3, M.V.zero_add, M.V.add_zero]
        · by_cases h3 : a.1 < b.1 ∧ b.1 < c.1
          · rw [if_neg h1, if_neg h2, if_pos h3, M.V.add_zero, M.V.zero_add]
          · have h0 : U' a b c = M.V.zero := by
              dsimp [U']
              have : ¬(a.1 < b.1 ∧ c.1 ≠ a.1 ∧ c.1 ≠ b.1) := by omega
              simp [this]
            simp [h1, h2, h3, h0, M.V.add_zero]
    rw [finSum_congr M.V (fun b => finSum_congr M.V (fun a => finSum_congr M.V (fun c => hU'_split a b c)))]
    simp only [finSum_add]
    -- Reorder each of the 3 triple sums to (u, v, w) with u < v < w!
    -- Sum 1: (b, a, c) with c < a < b  --> rename (c, a, b) = (u, v, w)
    have hS1 :
        finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun a => finSum M.V (k' + 3) (fun c =>
          if c.1 < a.1 ∧ a.1 < b.1 then U' a b c else M.V.zero))) =
        finSum M.V (k' + 3) (fun w => finSum M.V (k' + 3) (fun v => finSum M.V (k' + 3) (fun u =>
          if u.1 < v.1 ∧ v.1 < w.1 then U' v w u else M.V.zero))) := rfl
    -- Sum 2: (b, a, c) with a < c < b  --> swap (a, c) so (u, v, w) = (a, c, b)
    have hS2 :
        finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun a => finSum M.V (k' + 3) (fun c =>
          if a.1 < c.1 ∧ c.1 < b.1 then U' a b c else M.V.zero))) =
        finSum M.V (k' + 3) (fun w => finSum M.V (k' + 3) (fun v => finSum M.V (k' + 3) (fun u =>
          if u.1 < v.1 ∧ v.1 < w.1 then U' u w v else M.V.zero))) := by
      apply finSum_congr; intro w
      exact finSum_comm M.V (k' + 3) (k' + 3) (fun u v => if u.1 < v.1 ∧ v.1 < w.1 then U' u w v else M.V.zero)
    -- Sum 3: (b, a, c) with a < b < c  --> commute (b, a, c) to (c, b, a) = (w, v, u)
    have hS3 :
        finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun a => finSum M.V (k' + 3) (fun c =>
          if a.1 < b.1 ∧ b.1 < c.1 then U' a b c else M.V.zero))) =
        finSum M.V (k' + 3) (fun w => finSum M.V (k' + 3) (fun v => finSum M.V (k' + 3) (fun u =>
          if u.1 < v.1 ∧ v.1 < w.1 then U' u v w else M.V.zero))) := by
      have hc1 : finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun a => finSum M.V (k' + 3) (fun c =>
          if a.1 < b.1 ∧ b.1 < c.1 then U' a b c else M.V.zero))) =
          finSum M.V (k' + 3) (fun b => finSum M.V (k' + 3) (fun c => finSum M.V (k' + 3) (fun a =>
          if a.1 < b.1 ∧ b.1 < c.1 then U' a b c else M.V.zero))) := by
        apply finSum_congr; intro b
        exact finSum_comm M.V (k' + 3) (k' + 3) _
      rw [hc1, finSum_comm]
    rw [hS1, hS2, hS3, ← finSum_add, ← finSum_add]
    rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun w => by
      rw [← finSum_add, ← finSum_add]
      rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun v => by
        rw [← finSum_add, ← finSum_add]
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun u => by
          by_cases h : u.1 < v.1 ∧ v.1 < w.1
          · dsimp only [U', U]
            have h1 : v.1 < w.1 ∧ u.1 ≠ v.1 ∧ u.1 ≠ w.1 := by omega
            have h2 : u.1 < w.1 ∧ v.1 ≠ u.1 ∧ v.1 ≠ w.1 := by omega
            have h3 : u.1 < v.1 ∧ w.1 ≠ u.1 ∧ w.1 ≠ v.1 := by omega
            have h1a : u.1 < v.1 := h.1
            have h2a : ¬(v.1 < u.1) := by omega
            have h2b : v.1 < w.1 := h.2
            have h3a : ¬(w.1 < u.1) := by omega
            have h3b : ¬(w.1 < v.1) := by omega
            rw [if_pos h, if_pos h, if_pos h]
            rw [dif_pos h1, dif_pos h1, dif_pos h1a]
            rw [dif_pos h2, dif_pos h2, dif_neg h2a, dif_pos h2b]
            rw [dif_pos h3, dif_pos h3, dif_neg h3a, dif_neg h3b]
            have hdel2 : finDelete ⟨v.1 - 1, by omega⟩ (finDelete ⟨u.1, by omega⟩ (finDelete w xs)) =
                finDelete ⟨u.1, by omega⟩ (finDelete ⟨v.1, by omega⟩ (finDelete w xs)) :=
              (finDelete_finDelete (k := k') ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ (show u.1 < v.1 from h.1) (finDelete w xs)).symm
            have hdel3_clean : finDelete ⟨w.1 - 2, by omega⟩ (finDelete ⟨u.1, by omega⟩ (finDelete v xs)) =
                finDelete ⟨u.1, by omega⟩ (finDelete ⟨v.1, by omega⟩ (finDelete w xs)) := by
              have hA := finDelete_finDelete (k := k' + 1) ⟨u.1, by omega⟩ v (show u.1 < v.1 from h.1) xs
              have hB := finDelete_finDelete (k := k') ⟨v.1 - 1, by omega⟩ ⟨w.1 - 1, by omega⟩ (show v.1 - 1 < w.1 - 1 by omega) (finDelete u xs)
              have hC := finDelete_finDelete (k := k' + 1) ⟨u.1, by omega⟩ w (show u.1 < w.1 by omega) xs
              have hD := finDelete_finDelete (k := k') ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ (show u.1 < v.1 from h.1) (finDelete w xs)
              have hsub : (⟨w.1 - 1 - 1, by omega⟩ : Fin (k' + 1)) = ⟨w.1 - 2, by omega⟩ := fin_mk_eq (by omega)
              rw [hsub] at hB
              rw [hA, ← hB, ← hC, ← hD]
            rw [hdel2, hdel3_clean]
            -- Align all three signs to signQ (u.1 + v.1 + w.1)
            have hs1 : signQ (v.1 + w.1 + u.1 + 1) = -signQ (u.1 + v.1 + w.1) :=
              signQ_opp_of_parity (by omega)
            have hs2 : signQ (u.1 + w.1 + (v.1 - 1) + 1) = signQ (u.1 + v.1 + w.1) :=
              signQ_mod_eq (by omega)
            have hs3 : signQ (u.1 + v.1 + (w.1 - 2) + 1) = -signQ (u.1 + v.1 + w.1) :=
              signQ_opp_of_parity (by omega)
            rw [hs1, hs2, hs3, qs_neg_smul, qs_neg_smul, ← qs_smul_neg, ← qs_smul_neg,
                ← ce_finCons_neg, ← ce_finCons_neg,
                ← M.V.smul_add, ← M.V.smul_add, ← ce_finCons_add, ← ce_finCons_add]
            -- Now the first argument of finCons is:
            -- -[[v, w], u] + [[u, w], v] - [[u, v], w] = [u, [v, w]] + [v, [w, u]] + [w, [u, v]] = 0!
            have h1b : g.V.neg (g.bracket (g.bracket (xs v) (xs w)) (xs u)) =
                g.bracket (xs u) (g.bracket (xs v) (xs w)) := by
              rw [lie_bracket_antisymm g (g.bracket (xs v) (xs w)) (xs u), qs_neg_neg]
            have h2b : g.bracket (g.bracket (xs u) (xs w)) (xs v) =
                g.bracket (xs v) (g.bracket (xs w) (xs u)) := by
              rw [lie_bracket_antisymm g (xs u) (xs w), lie_bracket_neg_left,
                  lie_bracket_antisymm g (g.bracket (xs w) (xs u)) (xs v), qs_neg_neg]
            have h3b : g.V.neg (g.bracket (g.bracket (xs u) (xs v)) (xs w)) =
                g.bracket (xs w) (g.bracket (xs u) (xs v)) := by
              rw [lie_bracket_antisymm g (g.bracket (xs u) (xs v)) (xs w), qs_neg_neg]
            rw [h1b, h2b, h3b, g.jacobi, ce_finCons_zero, qs_smul_zero]
          · simp [h, M.V.add_zero])]
        exact finSum_zero M.V (k' + 3))]
      exact finSum_zero M.V (k' + 3))]
    exact finSum_zero M.V (k' + 3)

/-- `BB_+ = 0` by pairing complementary 2-element subsets of each 4-tuple and swapping
    the two leading arguments of `ω`. -/
private theorem ceDiff_sq_BBplus {g : LieAlg} {M : LieMod g} {k' : Nat}
    (ω : CECochain g M (k' + 2)) (xs : Fin (k' + 4) → g.V.Carrier) :
    finSum M.V (k' + 4) (fun j =>
      finSum M.V (k' + 3) (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (finSum M.V (k' + 2) (fun s =>
              finSum M.V (k' + 1) (fun r =>
                if r.1 < s.1 then
                  M.V.smul (signQ ((r.1 + 1) + (s.1 + 1)))
                    (ω.toFun (finCons
                      (g.bracket
                        ((finDelete i (finDelete j xs)) ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self (k' + 1))⟩)
                        ((finDelete i (finDelete j xs)) s))
                      (finCons
                        (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 3))⟩) (xs j))
                        (finDelete r (finDelete s (finDelete i (finDelete j xs)))))))
                else M.V.zero)))
        else M.V.zero)) =
    M.V.zero := by
      let N := k' + 4
      let del4 (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
          (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1) : Fin k' → g.V.Carrier :=
        let r_idx : Fin (k' + 1) :=
          if hca : c.1 < a.1 then ⟨c.1, by omega⟩
          else if hcb : c.1 < b.1 then ⟨c.1 - 1, by omega⟩
          else ⟨c.1 - 2, by omega⟩
        let s_idx : Fin (k' + 2) :=
          if hda : d.1 < a.1 then ⟨d.1, by omega⟩
          else if hdb : d.1 < b.1 then ⟨d.1 - 1, by omega⟩
          else ⟨d.1 - 2, by omega⟩
        finDelete r_idx (finDelete s_idx (finDelete ⟨a.1, by omega⟩ (finDelete b xs)))
      have hdel4_symm : ∀ (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
          (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1),
          del4 a b c d h1 h2 hne =
          del4 c d a b h2 h1 ⟨hne.1.symm, hne.2.2.1.symm, hne.2.1.symm, hne.2.2.2.symm⟩ := by
        intro a b c d h1 h2 hne
        let idx (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
            (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1) (t : Fin k') : Fin N :=
          let r_idx : Fin (k' + 1) :=
            if hca : c.1 < a.1 then ⟨c.1, by omega⟩
            else if hcb : c.1 < b.1 then ⟨c.1 - 1, by omega⟩
            else ⟨c.1 - 2, by omega⟩
          let s_idx : Fin (k' + 2) :=
            if hda : d.1 < a.1 then ⟨d.1, by omega⟩
            else if hdb : d.1 < b.1 then ⟨d.1 - 1, by omega⟩
            else ⟨d.1 - 2, by omega⟩
          finDelete b id (finDelete ⟨a.1, by omega⟩ id (finDelete s_idx id (finDelete r_idx id t)))
        have hdel4_as_idx : ∀ (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
            (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1) (t : Fin k'),
            del4 a b c d h1 h2 hne t = xs (idx a b c d h1 h2 hne t) := by
          intro a b c d h1 h2 hne t
          dsimp only [del4, idx]
          have hcomp : ∀ {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → g.V.Carrier) (u : Fin m),
              finDelete p f u = f (finDelete p id u) := by
            intro m p f u; unfold finDelete id; split <;> rfl
          rw [hcomp, hcomp, hcomp, hcomp]
        have hidx_mono : ∀ (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
            (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1) (t₁ t₂ : Fin k'),
            t₁.1 < t₂.1 → (idx a b c d h1 h2 hne t₁).1 < (idx a b c d h1 h2 hne t₂).1 := by
          intro a b c d h1 h2 hne t₁ t₂ ht
          dsimp only [idx]
          exact finDelete_id_mono _ (finDelete_id_mono _ (finDelete_id_mono _ (finDelete_id_mono _ ht)))
        have hidx_avoid : ∀ (a b c d : Fin N) (h1 : a.1 < b.1) (h2 : c.1 < d.1)
            (hne : c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1) (t : Fin k'),
            let v := (idx a b c d h1 h2 hne t).1
            v ≠ a.1 ∧ v ≠ b.1 ∧ v ≠ c.1 ∧ v ≠ d.1 := by
          intro a b c d h1 h2 hne t
          dsimp only [idx]
          set r_idx : Fin (k' + 1) :=
            if hca : c.1 < a.1 then ⟨c.1, by omega⟩
            else if hcb : c.1 < b.1 then ⟨c.1 - 1, by omega⟩
            else ⟨c.1 - 2, by omega⟩
          set s_idx : Fin (k' + 2) :=
            if hda : d.1 < a.1 then ⟨d.1, by omega⟩
            else if hdb : d.1 < b.1 then ⟨d.1 - 1, by omega⟩
            else ⟨d.1 - 2, by omega⟩
          set u1 := finDelete r_idx id t
          set u2 := finDelete s_idx id u1
          set u3 := finDelete (⟨a.1, by omega⟩ : Fin (k' + 3)) id u2
          have hu1_ne : u1.1 ≠ r_idx.1 := finDelete_id_ne r_idx t
          have hu2_ne_s : u2.1 ≠ s_idx.1 := finDelete_id_ne s_idx u1
          have hrs : r_idx.1 < s_idx.1 := by
            dsimp only [r_idx, s_idx]
            by_cases hca : c.1 < a.1 <;> by_cases hcb : c.1 < b.1 <;>
            by_cases hda : d.1 < a.1 <;> by_cases hdb : d.1 < b.1 <;>
            simp only [hca, hcb, hda, hdb, ↓reduceDIte] <;> omega
          have hu2_ne_r : u2.1 ≠ r_idx.1 := finDelete_id_preserves_ne s_idx u1 r_idx.1 (fun _ => hu1_ne) (fun h => by omega)
          have hu3_ne_a : u3.1 ≠ a.1 := finDelete_id_ne ⟨a.1, by omega⟩ u2
          have hu4_ne_b : (finDelete b id u3).1 ≠ b.1 := finDelete_id_ne b u3
          have hu4_ne_a : (finDelete b id u3).1 ≠ a.1 :=
            finDelete_id_preserves_ne b u3 a.1 (fun _ => hu3_ne_a) (fun h => by omega)
          rcases hne with ⟨hca_ne, hcb_ne, hda_ne, hdb_ne⟩
          have hu4_ne_c : (finDelete b id u3).1 ≠ c.1 := by
            by_cases hca : c.1 < a.1
            · have hr_val : r_idx.1 = c.1 := by dsimp only [r_idx]; simp [hca]
              have h3 : u3.1 ≠ c.1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 c.1
                (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
              exact finDelete_id_preserves_ne b u3 c.1 (fun _ => h3) (fun h => by omega)
            · by_cases hcb : c.1 < b.1
              · have hr_val : r_idx.1 = c.1 - 1 := by dsimp only [r_idx]; simp [hca, hcb]
                have h3 : u3.1 ≠ c.1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 c.1
                  (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
                exact finDelete_id_preserves_ne b u3 c.1 (fun _ => h3) (fun h => by omega)
              · have hr_val : r_idx.1 = c.1 - 2 := by dsimp only [r_idx]; simp [hca, hcb]
                have h3 : u3.1 ≠ c.1 - 1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 (c.1 - 1)
                  (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
                exact finDelete_id_preserves_ne b u3 c.1 (fun h => by omega) (fun _ => by omega)
          have hu4_ne_d : (finDelete b id u3).1 ≠ d.1 := by
            by_cases hda : d.1 < a.1
            · have hs_val : s_idx.1 = d.1 := by dsimp only [s_idx]; simp [hda]
              have h3 : u3.1 ≠ d.1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 d.1
                (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
              exact finDelete_id_preserves_ne b u3 d.1 (fun _ => h3) (fun h => by omega)
            · by_cases hdb : d.1 < b.1
              · have hs_val : s_idx.1 = d.1 - 1 := by dsimp only [s_idx]; simp [hda, hdb]
                have h3 : u3.1 ≠ d.1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 d.1
                  (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
                exact finDelete_id_preserves_ne b u3 d.1 (fun _ => h3) (fun h => by omega)
              · have hs_val : s_idx.1 = d.1 - 2 := by dsimp only [s_idx]; simp [hda, hdb]
                have h3 : u3.1 ≠ d.1 - 1 := finDelete_id_preserves_ne ⟨a.1, by omega⟩ u2 (d.1 - 1)
                  (fun h => by dsimp at h; omega) (fun h => by dsimp at h; omega)
                exact finDelete_id_preserves_ne b u3 d.1 (fun h => by omega) (fun _ => by omega)
          exact ⟨hu4_ne_a, hu4_ne_b, hu4_ne_c, hu4_ne_d⟩
        have huniq : ∀ (f g : Fin k' → Fin N),
            (∀ t₁ t₂, t₁.1 < t₂.1 → (f t₁).1 < (f t₂).1) →
            (∀ t₁ t₂, t₁.1 < t₂.1 → (g t₁).1 < (g t₂).1) →
            (∀ t, (f t).1 ≠ a.1 ∧ (f t).1 ≠ b.1 ∧ (f t).1 ≠ c.1 ∧ (f t).1 ≠ d.1) →
            (∀ t, (g t).1 ≠ a.1 ∧ (g t).1 ≠ b.1 ∧ (g t).1 ≠ c.1 ∧ (g t).1 ≠ d.1) →
            ∀ t, f t = g t := by
          intro f g hf hg hfa hga
          let below (m : Nat) : Nat :=
            (if a.1 < m then 1 else 0) + (if b.1 < m then 1 else 0) +
            (if c.1 < m then 1 else 0) + (if d.1 < m then 1 else 0)
          have hbelow_step_le : ∀ m, below (m + 1) ≤ below m + 1 := by
            intro m
            dsimp only [below]
            have hne1 : a.1 ≠ b.1 := by omega
            have hne2 : c.1 ≠ d.1 := by omega
            have hne3 : c.1 ≠ a.1 := hne.1
            have hne4 : c.1 ≠ b.1 := hne.2.1
            have hne5 : d.1 ≠ a.1 := hne.2.2.1
            have hne6 : d.1 ≠ b.1 := hne.2.2.2
            have hstep : ∀ x : Nat,
                (if x < m + 1 then 1 else 0) =
                (if x < m then 1 else 0) + (if x = m then 1 else 0) := by
              intro x
              by_cases h1 : x < m
              · have h2 : x < m + 1 := by omega
                have h3 : x ≠ m := by omega
                simp [h1, h2, h3]
              · by_cases h2 : x = m
                · subst h2; simp
                · have h3 : ¬(x < m + 1) := by omega
                  simp [h1, h2, h3]
            rw [hstep a.1, hstep b.1, hstep c.1, hstep d.1]
            by_cases ea : a.1 = m
            · have eb : b.1 ≠ m := by omega
              have ec : c.1 ≠ m := by omega
              have ed : d.1 ≠ m := by omega
              simp [ea, eb, ec, ed]; omega
            · by_cases eb : b.1 = m
              · have ec : c.1 ≠ m := by omega
                have ed : d.1 ≠ m := by omega
                simp [ea, eb, ec, ed]; omega
              · by_cases ec : c.1 = m
                · have ed : d.1 ≠ m := by omega
                  simp [ea, eb, ec, ed]; omega
                · by_cases ed : d.1 = m <;> simp [ea, eb, ec, ed]
          have hbelow_le_self : ∀ m, below m ≤ m := by
            intro m
            induction m with
            | zero => dsimp [below]; simp
            | succ m ih => have := hbelow_step_le m; omega
          have hbelow_step_eq : ∀ m, m ≠ a.1 → m ≠ b.1 → m ≠ c.1 → m ≠ d.1 → below (m + 1) = below m := by
            intro m hma hmb hmc hmd
            dsimp only [below]
            have ha_s : (a.1 < m + 1) ↔ (a.1 < m) := by omega
            have hb_s : (b.1 < m + 1) ↔ (b.1 < m) := by omega
            have hc_s : (c.1 < m + 1) ↔ (c.1 < m) := by omega
            have hd_s : (d.1 < m + 1) ↔ (d.1 < m) := by omega
            simp [ha_s, hb_s, hc_s, hd_s]
          have hphi_step_le : ∀ m₁ m₂, m₁ ≤ m₂ → m₁ - below m₁ ≤ m₂ - below m₂ := by
            intro m₁ m₂ hle
            suffices haux : ∀ d, m₁ - below m₁ ≤ (m₁ + d) - below (m₁ + d) by
              have heq : m₁ + (m₂ - m₁) = m₂ := by omega
              rw [← heq]; exact haux (m₂ - m₁)
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              have hs := hbelow_step_le (m₁ + d)
              have hle1 := hbelow_le_self (m₁ + d)
              rw [← Nat.add_assoc]
              omega
          have hphi_mono : ∀ m₁ m₂, m₁ < m₂ →
              m₁ ≠ a.1 → m₁ ≠ b.1 → m₁ ≠ c.1 → m₁ ≠ d.1 →
              m₁ - below m₁ < m₂ - below m₂ := by
            intro m₁ m₂ hlt h1a h1b h1c h1d
            have heq := hbelow_step_eq m₁ h1a h1b h1c h1d
            have hle1 := hbelow_le_self m₁
            have hstep := hphi_step_le (m₁ + 1) m₂ (by omega)
            omega
          have hbelow_N : below N = 4 := by
            dsimp only [below]
            have haN : a.1 < N := a.2
            have hbN : b.1 < N := b.2
            have hcN : c.1 < N := c.2
            have hdN : d.1 < N := d.2
            simp [haN, hbN, hcN, hdN]
          have hphi_lt_k : ∀ m, m < N → m ≠ a.1 → m ≠ b.1 → m ≠ c.1 → m ≠ d.1 → m - below m < k' := by
            intro m hm hma hmb hmc hmd
            have hlt := hphi_mono m N hm hma hmb hmc hmd
            rw [hbelow_N] at hlt
            exact hlt
          have hcount : ∀ (h : Fin k' → Fin N),
              (∀ t₁ t₂, t₁.1 < t₂.1 → (h t₁).1 < (h t₂).1) →
              (∀ t, (h t).1 ≠ a.1 ∧ (h t).1 ≠ b.1 ∧ (h t).1 ≠ c.1 ∧ (h t).1 ≠ d.1) →
              ∀ t, (h t).1 - below (h t).1 = t.1 := by
            intro h hmono ha
            have hψ_ge : ∀ t : Fin k', t.1 ≤ (h t).1 - below (h t).1 := by
              intro ⟨m, hm⟩
              induction m with
              | zero => exact Nat.zero_le _
              | succ m ih =>
                have hprev := ih (Nat.lt_trans (Nat.lt_succ_self m) hm)
                have hstep := hphi_mono (h ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩).1
                  (h ⟨m + 1, hm⟩).1
                  (hmono ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩ ⟨m + 1, hm⟩ (Nat.lt_succ_self m))
                  (ha _).1 (ha _).2.1 (ha _).2.2.1 (ha _).2.2.2
                dsimp only at hprev ⊢
                omega
            have hψ_le : ∀ t : Fin k', (h t).1 - below (h t).1 ≤ t.1 := by
              suffices hback : ∀ d (t : Fin k'), k' - 1 - t.1 = d → (h t).1 - below (h t).1 ≤ t.1 by
                intro t; exact hback (k' - 1 - t.1) t rfl
              intro dist
              induction dist with
              | zero =>
                intro t ht
                have hlt := hphi_lt_k (h t).1 (h t).2 (ha t).1 (ha t).2.1 (ha t).2.2.1 (ha t).2.2.2
                omega
              | succ dist ih =>
                intro t ht
                have ht1 : t.1 + 1 < k' := by omega
                have hnext := ih ⟨t.1 + 1, ht1⟩ (by dsimp; omega)
                have hstep := hphi_mono (h t).1 (h ⟨t.1 + 1, ht1⟩).1
                  (hmono t ⟨t.1 + 1, ht1⟩ (Nat.lt_succ_self t.1))
                  (ha t).1 (ha t).2.1 (ha t).2.2.1 (ha t).2.2.2
                dsimp only at hnext ⊢
                omega
            intro t
            have hge := hψ_ge t
            have hle := hψ_le t
            omega
          intro t
          have hf_eq := hcount f hf hfa t
          have hg_eq := hcount g hg hga t
          apply Fin.ext
          by_cases hlt : (f t).1 < (g t).1
          · have hst := hphi_mono (f t).1 (g t).1 hlt (hfa t).1 (hfa t).2.1 (hfa t).2.2.1 (hfa t).2.2.2
            omega
          · by_cases hgt : (g t).1 < (f t).1
            · have hst := hphi_mono (g t).1 (f t).1 hgt (hga t).1 (hga t).2.1 (hga t).2.2.1 (hga t).2.2.2
              omega
            · omega
        funext t
        rw [hdel4_as_idx a b c d h1 h2 hne, hdel4_as_idx c d a b h2 h1 ⟨hne.1.symm, hne.2.2.1.symm, hne.2.1.symm, hne.2.2.2.symm⟩]
        apply congrArg xs
        exact huniq (idx a b c d h1 h2 hne)
          (idx c d a b h2 h1 ⟨hne.1.symm, hne.2.2.1.symm, hne.2.1.symm, hne.2.2.2.symm⟩)
          (hidx_mono a b c d h1 h2 hne)
          (hidx_mono c d a b h2 h1 ⟨hne.1.symm, hne.2.2.1.symm, hne.2.1.symm, hne.2.2.2.symm⟩)
          (hidx_avoid a b c d h1 h2 hne)
          (fun t => by
            have h := hidx_avoid c d a b h2 h1 ⟨hne.1.symm, hne.2.2.1.symm, hne.2.1.symm, hne.2.2.2.symm⟩ t
            exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩)
          t
      -- Now define the 4-index term Q a b c d on Fin N^4
      let Q (a b c d : Fin N) : M.V.Carrier :=
        if h : a.1 < b.1 ∧ c.1 < d.1 ∧ c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1 then
          let r_idx : Nat := if c.1 < a.1 then c.1 else if c.1 < b.1 then c.1 - 1 else c.1 - 2
          let s_idx : Nat := if d.1 < a.1 then d.1 else if d.1 < b.1 then d.1 - 1 else d.1 - 2
          M.V.smul (signQ (a.1 + b.1 + r_idx + s_idx))
            (ω.toFun (finCons (g.bracket (xs c) (xs d))
              (finCons (g.bracket (xs a) (xs b))
                (del4 a b c d h.1 h.2.1 h.2.2))))
        else M.V.zero
      -- Show our target sum equals ∑_b ∑_a ∑_d ∑_c Q a b c d
      have hrew :
          finSum M.V (k' + 4) (fun j => finSum M.V (k' + 3) (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (finSum M.V (k' + 2) (fun s =>
                  finSum M.V (k' + 1) (fun r =>
                    if r.1 < s.1 then
                      M.V.smul (signQ ((r.1 + 1) + (s.1 + 1)))
                        (ω.toFun (finCons
                          (g.bracket
                            ((finDelete i (finDelete j xs)) ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self (k' + 1))⟩)
                            ((finDelete i (finDelete j xs)) s))
                          (finCons
                            (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 3))⟩) (xs j))
                            (finDelete r (finDelete s (finDelete i (finDelete j xs)))))))
                    else M.V.zero)))
            else M.V.zero)) =
          finSum M.V N (fun b => finSum M.V N (fun a =>
            finSum M.V N (fun d => finSum M.V N (fun c => Q a b c d)))) := by
        apply finSum_congr; intro b
        symm
        rw [finSum_extend_last M.V (k' + 3) _ (by
          rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun d => by
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => by
              dsimp [Q]; have : ¬(k' + 3 < b.1) := (by omega); simp [this])]
            exact finSum_zero M.V N)]
          exact finSum_zero M.V N)]
        apply finSum_congr; intro a
        by_cases hab : a.1 < b.1
        · simp only [hab, ↓reduceIte]
          rw [← finSum_smul]
          -- Split d-sum at b, then at a
          rw [finSum_split_at M.V b (fun d => finSum M.V N (fun c => Q ⟨a.1, by omega⟩ b c d))]
          have hQb : finSum M.V N (fun c => Q ⟨a.1, by omega⟩ b c b) = M.V.zero := by
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => by dsimp [Q]; simp)]
            exact finSum_zero M.V N
          rw [hQb, M.V.zero_add]
          rw [finSum_split_at M.V a]
          have hQa : finSum M.V N (fun c => Q ⟨a.1, by omega⟩ b c ⟨a.1, by omega⟩) = M.V.zero := by
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => by dsimp [Q]; simp)]
            exact finSum_zero M.V N
          simp only [hab, ↓reduceIte, hQa, M.V.zero_add]
          apply finSum_congr; intro s
          rw [← finSum_smul]
          let lift_idx (t : Fin (k' + 2)) : Fin N :=
            if ht1 : t.1 < a.1 then ⟨t.1, by omega⟩
            else if ht2 : t.1 + 1 < b.1 then ⟨t.1 + 1, by omega⟩
            else ⟨t.1 + 2, by omega⟩
          have hlift_eq_del : ∀ t : Fin (k' + 2),
              (if (if t.1 < a.1 then ⟨t.1, Nat.lt_trans t.2 (Nat.lt_succ_self (k' + 2))⟩
                  else ⟨t.1 + 1, Nat.add_lt_add_right t.2 1⟩ : Fin (k' + 3)).1 < b.1
                then ⟨(if t.1 < a.1 then ⟨t.1, Nat.lt_trans t.2 (Nat.lt_succ_self (k' + 2))⟩
                  else ⟨t.1 + 1, Nat.add_lt_add_right t.2 1⟩ : Fin (k' + 3)).1, by omega⟩
                else ⟨(if t.1 < a.1 then ⟨t.1, Nat.lt_trans t.2 (Nat.lt_succ_self (k' + 2))⟩
                  else ⟨t.1 + 1, Nat.add_lt_add_right t.2 1⟩ : Fin (k' + 3)).1 + 1, by omega⟩ : Fin N) = lift_idx t := by
            intro t; dsimp only [lift_idx]
            by_cases h1 : t.1 < a.1
            · have h2 : t.1 < b.1 := by omega
              simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            · by_cases h2 : t.1 + 1 < b.1
              · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
              · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have hlift_ne : ∀ t : Fin (k' + 2), (lift_idx t).1 ≠ a.1 ∧ (lift_idx t).1 ≠ b.1 := by
            intro t; dsimp only [lift_idx]
            by_cases h1 : t.1 < a.1
            · simp only [h1, ↓reduceDIte]; omega
            · by_cases h2 : t.1 + 1 < b.1
              · simp only [h1, h2, ↓reduceDIte]; omega
              · simp only [h1, h2, ↓reduceDIte]; omega
          have hlift_inv : ∀ t : Fin (k' + 2),
              (if (lift_idx t).1 < a.1 then (lift_idx t).1
               else if (lift_idx t).1 < b.1 then (lift_idx t).1 - 1
               else (lift_idx t).1 - 2) = t.1 := by
            intro t; dsimp only [lift_idx]
            by_cases h1 : t.1 < a.1
            · simp only [h1, ↓reduceDIte, ↓reduceIte]
            · by_cases h2 : t.1 + 1 < b.1
              · have h1' : ¬(t.1 + 1 < a.1) := by omega
                simp only [h1, h2, h1', ↓reduceDIte, ↓reduceIte]; omega
              · have h1' : ¬(t.1 + 2 < a.1) := by omega
                have h2' : ¬(t.1 + 2 < b.1) := by omega
                simp only [h1, h2, h1', h2', ↓reduceDIte, ↓reduceIte]; omega
          have hlift_xs : ∀ t : Fin (k' + 2), xs (lift_idx t) = finDelete a (finDelete b xs) t := by
            intro t; dsimp only [lift_idx]; unfold finDelete
            by_cases h1 : t.1 < a.1
            · have h2 : t.1 < b.1 := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            · by_cases h2 : t.1 + 1 < b.1
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          have hlift_lt : ∀ t₁ t₂ : Fin (k' + 2), (lift_idx t₁).1 < (lift_idx t₂).1 ↔ t₁.1 < t₂.1 := by
            intro t₁ t₂; dsimp only [lift_idx]
            by_cases h1 : t₁.1 < a.1 <;> by_cases h2 : t₁.1 + 1 < b.1 <;>
            by_cases h3 : t₂.1 < a.1 <;> by_cases h4 : t₂.1 + 1 < b.1 <;>
            simp only [h1, h2, h3, h4, ↓reduceDIte] <;> omega
          rw [finSum_congr M.V (fun c => congrArg (Q ⟨a.1, by omega⟩ b c) (hlift_eq_del s))]
          rw [finSum_split_at M.V b (fun c => Q ⟨a.1, by omega⟩ b c (lift_idx s))]
          have hQcb : Q ⟨a.1, by omega⟩ b b (lift_idx s) = M.V.zero := by dsimp only [Q]; simp
          rw [hQcb, M.V.zero_add]
          rw [finSum_split_at M.V a]
          have hQca : Q ⟨a.1, by omega⟩ b ⟨a.1, by omega⟩ (lift_idx s) = M.V.zero := by dsimp only [Q]; simp
          simp only [hab, ↓reduceIte, hQca, M.V.zero_add]
          rw [finSum_congr M.V (fun t => congrArg (fun c => Q ⟨a.1, by omega⟩ b c (lift_idx s)) (hlift_eq_del t))]
          rw [finSum_extend_last M.V (k' + 1) _ (by
            dsimp only [Q]
            have hnot : ¬((lift_idx ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩).1 < (lift_idx s).1) := by
              rw [hlift_lt]; dsimp only; omega
            have hcond : ¬(a.1 < b.1 ∧ (lift_idx ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩).1 < (lift_idx s).1 ∧
                (lift_idx ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩).1 ≠ a.1 ∧
                (lift_idx ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩).1 ≠ b.1 ∧
                (lift_idx s).1 ≠ a.1 ∧ (lift_idx s).1 ≠ b.1) := fun h => hnot h.2.1
            exact dif_neg hcond)]
          apply finSum_congr; intro r
          let r' : Fin (k' + 2) := ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self (k' + 1))⟩
          by_cases hrs : r.1 < s.1
          · simp only [hrs, ↓reduceIte]
            rw [← M.V.mul_smul, ← signQ_add]
            dsimp only [Q]
            have hcd : (lift_idx r').1 < (lift_idx s).1 := (hlift_lt r' s).mpr hrs
            have hcond : a.1 < b.1 ∧ (lift_idx r').1 < (lift_idx s).1 ∧
                (lift_idx r').1 ≠ a.1 ∧ (lift_idx r').1 ≠ b.1 ∧
                (lift_idx s).1 ≠ a.1 ∧ (lift_idx s).1 ≠ b.1 :=
              ⟨hab, hcd, (hlift_ne r').1, (hlift_ne r').2, (hlift_ne s).1, (hlift_ne s).2⟩
            rw [dif_pos hcond]
            have hr_inv := hlift_inv r'
            have hs_inv := hlift_inv s
            rw [hr_inv, hs_inv]
            have hsign : signQ (a.1 + b.1 + (r.1 + 1 + (s.1 + 1))) = signQ (a.1 + b.1 + r.1 + s.1) :=
              signQ_mod_eq (by omega)
            rw [hsign, hlift_xs r', hlift_xs s]
            apply congrArg (M.V.smul _)
            apply congrArg ω.toFun
            apply congrArg (finCons _)
            apply congrArg (finCons _)
            dsimp only [del4]
            have hr_fin : (if hca : (lift_idx r').1 < a.1 then ⟨(lift_idx r').1, by omega⟩
                else if hcb : (lift_idx r').1 < b.1 then ⟨(lift_idx r').1 - 1, by omega⟩
                else ⟨(lift_idx r').1 - 2, by omega⟩ : Fin (k' + 1)) = r := by
              apply Fin.ext
              by_cases hca : (lift_idx r').1 < a.1
              · simp only [hca, ↓reduceDIte, ↓reduceIte] at hr_inv ⊢; exact hr_inv
              · by_cases hcb : (lift_idx r').1 < b.1
                · simp only [hca, hcb, ↓reduceDIte, ↓reduceIte] at hr_inv ⊢; exact hr_inv
                · simp only [hca, hcb, ↓reduceDIte, ↓reduceIte] at hr_inv ⊢; exact hr_inv
            have hs_fin : (if hda : (lift_idx s).1 < a.1 then ⟨(lift_idx s).1, by omega⟩
                else if hdb : (lift_idx s).1 < b.1 then ⟨(lift_idx s).1 - 1, by omega⟩
                else ⟨(lift_idx s).1 - 2, by omega⟩ : Fin (k' + 2)) = s := by
              apply Fin.ext
              by_cases hda : (lift_idx s).1 < a.1
              · simp only [hda, ↓reduceDIte, ↓reduceIte] at hs_inv ⊢; exact hs_inv
              · by_cases hdb : (lift_idx s).1 < b.1
                · simp only [hda, hdb, ↓reduceDIte, ↓reduceIte] at hs_inv ⊢; exact hs_inv
                · simp only [hda, hdb, ↓reduceDIte, ↓reduceIte] at hs_inv ⊢; exact hs_inv
            rw [hr_fin, hs_fin]
          · simp only [hrs, ↓reduceIte, qs_smul_zero]
            dsimp only [Q]
            have hnot : ¬((lift_idx r').1 < (lift_idx s).1) := fun h => hrs ((hlift_lt r' s).mp h)
            have hcond : ¬(a.1 < b.1 ∧ (lift_idx r').1 < (lift_idx s).1 ∧
                (lift_idx r').1 ≠ a.1 ∧ (lift_idx r').1 ≠ b.1 ∧
                (lift_idx s).1 ≠ a.1 ∧ (lift_idx s).1 ≠ b.1) := fun h => hnot h.2.1
            rw [dif_neg hcond]
        · simp only [hab, ↓reduceIte]
          rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun d => by
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => by dsimp [Q]; simp [hab])]
            exact finSum_zero M.V N)]
          exact finSum_zero M.V N
      rw [hrew]
      -- Now pair Q a b c d + Q c d a b = 0 using `finSum_antisymm_double` on pairs!
      -- Even simpler: compute S + S = 0 directly by swapping (b,a) <-> (d,c)!
      have hQ_anti : ∀ a b c d : Fin N, M.V.add (Q a b c d) (Q c d a b) = M.V.zero := by
        intro a b c d
        dsimp only [Q]
        by_cases h : a.1 < b.1 ∧ c.1 < d.1 ∧ c.1 ≠ a.1 ∧ c.1 ≠ b.1 ∧ d.1 ≠ a.1 ∧ d.1 ≠ b.1
        · have h' : c.1 < d.1 ∧ a.1 < b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 := by omega
          rw [dif_pos h, dif_pos h']
          rw [hdel4_symm a b c d h.1 h.2.1 h.2.2, ce_finCons_finCons_swap, qs_smul_neg]
          -- Check parity: (a + b + r(c;a,b) + s(d;a,b)) ≡ (c + d + r(a;c,d) + s(b;c,d)) (mod 2)!
          have hpar :
              signQ (a.1 + b.1 + (if c.1 < a.1 then c.1 else if c.1 < b.1 then c.1 - 1 else c.1 - 2) +
                (if d.1 < a.1 then d.1 else if d.1 < b.1 then d.1 - 1 else d.1 - 2)) =
              signQ (c.1 + d.1 + (if a.1 < c.1 then a.1 else if a.1 < d.1 then a.1 - 1 else a.1 - 2) +
                (if b.1 < c.1 then b.1 else if b.1 < d.1 then b.1 - 1 else b.1 - 2)) := by
            apply signQ_mod_eq
            have hac_iff : (a.1 < c.1) ↔ ¬(c.1 < a.1) := by omega
            have had_iff : (a.1 < d.1) ↔ ¬(d.1 < a.1) := by omega
            have hbc_iff : (b.1 < c.1) ↔ ¬(c.1 < b.1) := by omega
            have hbd_iff : (b.1 < d.1) ↔ ¬(d.1 < b.1) := by omega
            simp only [hac_iff, had_iff, hbc_iff, hbd_iff]
            by_cases hca : c.1 < a.1 <;> by_cases hcb : c.1 < b.1 <;>
            by_cases hda : d.1 < a.1 <;> by_cases hdb : d.1 < b.1 <;>
            simp only [hca, hcb, hda, hdb, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> omega
          rw [hpar, qs_neg_add]
        · have h' : ¬(c.1 < d.1 ∧ a.1 < b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1) := by omega
          simp [h, h', M.V.add_zero]
      let S := finSum M.V N (fun b => finSum M.V N (fun a =>
        finSum M.V N (fun d => finSum M.V N (fun c => Q a b c d))))
      have hS_swap : S = finSum M.V N (fun b => finSum M.V N (fun a =>
          finSum M.V N (fun d => finSum M.V N (fun c => Q c d a b)))) := by
        dsimp only [S]
        -- Commute (b, a) past (d, c)
        have h1 : finSum M.V N (fun b => finSum M.V N (fun a =>
            finSum M.V N (fun d => finSum M.V N (fun c => Q a b c d)))) =
          finSum M.V N (fun b => finSum M.V N (fun d =>
            finSum M.V N (fun a => finSum M.V N (fun c => Q a b c d)))) := by
          apply finSum_congr; intro b; exact finSum_comm M.V N N _
        have h2 : finSum M.V N (fun b => finSum M.V N (fun d =>
            finSum M.V N (fun a => finSum M.V N (fun c => Q a b c d)))) =
          finSum M.V N (fun d => finSum M.V N (fun b =>
            finSum M.V N (fun a => finSum M.V N (fun c => Q a b c d)))) :=
          finSum_comm M.V N N _
        have h3 : finSum M.V N (fun d => finSum M.V N (fun b =>
            finSum M.V N (fun a => finSum M.V N (fun c => Q a b c d)))) =
          finSum M.V N (fun d => finSum M.V N (fun b =>
            finSum M.V N (fun c => finSum M.V N (fun a => Q a b c d)))) := by
          apply finSum_congr; intro d; apply finSum_congr; intro b; exact finSum_comm M.V N N _
        have h4 : finSum M.V N (fun d => finSum M.V N (fun b =>
            finSum M.V N (fun c => finSum M.V N (fun a => Q a b c d)))) =
          finSum M.V N (fun d => finSum M.V N (fun c =>
            finSum M.V N (fun b => finSum M.V N (fun a => Q a b c d)))) := by
          apply finSum_congr; intro d; exact finSum_comm M.V N N _
        rw [h1, h2, h3, h4]
      have h2S : M.V.add S S = M.V.zero := by
        conv_lhs => arg 2; rw [hS_swap]
        dsimp only [S]
        rw [← finSum_add]
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun b => by
          rw [← finSum_add]
          rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun a => by
            rw [← finSum_add]
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun d => by
              rw [← finSum_add]
              rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun c => hQ_anti c d a b)]
              exact finSum_zero M.V N)]
            exact finSum_zero M.V N)]
          exact finSum_zero M.V N)]
        exact finSum_zero M.V N
      have hmul : M.V.smul ((1 : ℚ) + 1) S = M.V.zero := by
        rw [M.V.add_smul, M.V.one_smul]
        exact h2S
      have hhalf := congrArg (M.V.smul ((1 : ℚ) + 1)⁻¹) hmul
      rw [← M.V.mul_smul, qs_smul_zero] at hhalf
      have h2ne : ((1 : ℚ) + 1) ≠ 0 := by
        intro h
        have h11 : (1 : ℚ) + 1 = 2 := by
          rw [Rat.add_def]
          rfl
        rw [h11] at h
        have hv : (2 : ℚ).num = (0 : ℚ).num := congrArg Rat.num h
        exact absurd hv (by decide)
      rw [Rat.inv_mul_cancel ((1 : ℚ) + 1) h2ne, M.V.one_smul] at hhalf
      exact hhalf

/-- Master theorem: `d_CE ∘ d_CE = 0` in all degrees `k : Nat`. -/
private theorem ceDiff_sq_eq_zero {g : LieAlg} {M : LieMod g} {k : Nat}
    (ω : CECochain g M k) : IsCECocycle (ceDiff ω) := by
  intro xs
  unfold ceDiffFun
  have hAct : ceDiffAct (ceDiff ω) xs =
      M.V.add
        (finSum M.V (k + 2) (fun i =>
          M.V.smul (signQ i.1) (M.act (xs i) (ceDiffAct ω (finDelete i xs)))))
        (finSum M.V (k + 2) (fun i =>
          M.V.smul (signQ i.1) (M.act (xs i) (ceDiffBrk ω (finDelete i xs))))) := by
    conv_lhs => unfold ceDiffAct ceDiff ceDiffFun
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [M.act_add_right, M.V.smul_add]
  have hBrk : ceDiffBrk (ceDiff ω) xs =
      M.V.add
        (finSum M.V (k + 2) (fun j => finSum M.V (k + 1) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (ceDiffAct ω (finCons
                (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k + 1))⟩) (xs j))
                (finDelete i (finDelete j xs))))
          else M.V.zero)))
        (finSum M.V (k + 2) (fun j => finSum M.V (k + 1) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (ceDiffBrk ω (finCons
                (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k + 1))⟩) (xs j))
                (finDelete i (finDelete j xs))))
          else M.V.zero))) := by
    conv_lhs => unfold ceDiffBrk ceDiff ceDiffFun; dsimp only
    rw [← finSum_add]
    apply finSum_congr; intro j
    rw [← finSum_add]
    apply finSum_congr; intro i
    by_cases h : i.1 < j.1
    · simp only [h, ↓reduceIte, M.V.smul_add]
    · simp only [h, ↓reduceIte, M.V.add_zero]
  cases k with
  | zero =>
    have hAB0 : finSum M.V 2 (fun i =>
        M.V.smul (signQ i.1) (M.act (xs i) (ceDiffBrk ω (finDelete i xs)))) = M.V.zero := by
      unfold ceDiffBrk
      dsimp only
      rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun i => by rw [mod_act_zero_right, qs_smul_zero])]
      exact finSum_zero M.V 2
    have hBB0 : finSum M.V 2 (fun j => finSum M.V 1 (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (ceDiffBrk ω (finCons
              (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self 1)⟩) (xs j))
              (finDelete i (finDelete j xs))))
        else M.V.zero)) = M.V.zero := by
      unfold ceDiffBrk
      rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun j => by
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun i => by
          by_cases h : i.1 < j.1
          · simp only [h, ↓reduceIte, qs_smul_zero]
          · simp only [h, ↓reduceIte])]
        exact finSum_zero M.V 1)]
      exact finSum_zero M.V 2
    have hBA0 : finSum M.V 2 (fun j => finSum M.V 1 (fun i =>
        if i.1 < j.1 then
          M.V.smul (signQ (i.1 + j.1))
            (ceDiffAct ω (finCons
              (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self 1)⟩) (xs j))
              (finDelete i (finDelete j xs))))
        else M.V.zero)) =
        finSum M.V 2 (fun j => finSum M.V 1 (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (M.act (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self 1)⟩) (xs j))
                (ω.toFun (finDelete i (finDelete j xs))))
          else M.V.zero)) := by
      apply finSum_congr; intro j
      apply finSum_congr; intro i
      by_cases h : i.1 < j.1
      · simp only [h, ↓reduceIte]
        congr 1
        unfold ceDiffAct
        rw [finSum_succ_zero]
        simp only [signQ_zero, M.V.one_smul, finSum, M.V.add_zero, finDelete_finCons_zero]
        rfl
      · simp only [h, ↓reduceIte]
    rw [hAct, hBrk, hAB0, hBB0, hBA0, M.V.add_zero, M.V.add_zero]
    exact ceDiff_sq_AA_BA0 ω xs
  | succ k' =>
    have hBA :
        finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (ceDiffAct ω (finCons
                (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                (finDelete i (finDelete j xs))))
          else M.V.zero)) =
        M.V.add
          (finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (M.act (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                  (ω.toFun (finDelete i (finDelete j xs))))
            else M.V.zero)))
          (finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (finSum M.V (k' + 1) (fun s =>
                  M.V.smul (signQ (s.1 + 1))
                    (M.act ((finDelete i (finDelete j xs)) s)
                      (ω.toFun (finCons
                        (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                        (finDelete s (finDelete i (finDelete j xs))))))))
            else M.V.zero))) := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [← finSum_add]
      apply finSum_congr; intro i
      by_cases h : i.1 < j.1
      · simp only [h, ↓reduceIte]
        rw [← M.V.smul_add]
        congr 1
        unfold ceDiffAct
        rw [finSum_succ_zero]
        congr 1
        · simp only [signQ_zero, M.V.one_smul, finDelete_finCons_zero]
          rfl
        · apply finSum_congr; intro s
          rw [finDelete_finCons_succ]
          rfl
      · simp only [h, ↓reduceIte, M.V.add_zero]
    have hBB :
        finSum M.V (k' + 3) (fun j => finSum M.V (k' + 2) (fun i =>
          if i.1 < j.1 then
            M.V.smul (signQ (i.1 + j.1))
              (ceDiffBrk ω (finCons
                (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k' + 2))⟩) (xs j))
                (finDelete i (finDelete j xs))))
          else M.V.zero)) = M.V.zero := by
      cases k' with
      | zero =>
        have hrew : finSum M.V 3 (fun j => finSum M.V 2 (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (ceDiffBrk ω (finCons
                  (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self 2)⟩) (xs j))
                  (finDelete i (finDelete j xs))))
            else M.V.zero)) =
          finSum M.V 3 (fun j => finSum M.V 2 (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (finSum M.V 1 (fun s =>
                  M.V.smul (signQ (s.1 + 1))
                    (ω.toFun (finCons
                      (g.bracket
                        (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self 2)⟩) (xs j))
                        ((finDelete i (finDelete j xs)) s))
                      (finDelete s (finDelete i (finDelete j xs)))))))
            else M.V.zero)) := by
          apply finSum_congr; intro j
          apply finSum_congr; intro i
          by_cases h : i.1 < j.1
          · simp only [h, ↓reduceIte]
            congr 1
            unfold ceDiffBrk
            dsimp only
            rw [finSum_succ_zero]
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun r => by simp), finSum_zero, M.V.zero_add]
            apply finSum_congr; intro s
            rw [finSum_succ_zero]
            simp only [Nat.zero_lt_succ, ↓reduceIte, finSum, M.V.add_zero, Nat.zero_add,
                       finDelete_finCons_succ, finDelete_finCons_zero]
            rfl
          · simp only [h, ↓reduceIte]
        rw [hrew]
        exact ceDiff_sq_BB0 ω xs
      | succ k'' =>
        have hrew : finSum M.V (k'' + 4) (fun j => finSum M.V (k'' + 3) (fun i =>
            if i.1 < j.1 then
              M.V.smul (signQ (i.1 + j.1))
                (ceDiffBrk ω (finCons
                  (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k'' + 3))⟩) (xs j))
                  (finDelete i (finDelete j xs))))
            else M.V.zero)) =
          M.V.add
            (finSum M.V (k'' + 4) (fun j => finSum M.V (k'' + 3) (fun i =>
              if i.1 < j.1 then
                M.V.smul (signQ (i.1 + j.1))
                  (finSum M.V (k'' + 2) (fun s =>
                    M.V.smul (signQ (s.1 + 1))
                      (ω.toFun (finCons
                        (g.bracket
                          (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k'' + 3))⟩) (xs j))
                          ((finDelete i (finDelete j xs)) s))
                        (finDelete s (finDelete i (finDelete j xs)))))))
              else M.V.zero)))
            (finSum M.V (k'' + 4) (fun j => finSum M.V (k'' + 3) (fun i =>
              if i.1 < j.1 then
                M.V.smul (signQ (i.1 + j.1))
                  (finSum M.V (k'' + 2) (fun s => finSum M.V (k'' + 1) (fun r =>
                    if r.1 < s.1 then
                      M.V.smul (signQ ((r.1 + 1) + (s.1 + 1)))
                        (ω.toFun (finCons
                          (g.bracket
                            ((finDelete i (finDelete j xs)) ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self (k'' + 1))⟩)
                            ((finDelete i (finDelete j xs)) s))
                          (finCons
                            (g.bracket (xs ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self (k'' + 3))⟩) (xs j))
                            (finDelete r (finDelete s (finDelete i (finDelete j xs)))))))
                    else M.V.zero)))
              else M.V.zero))) := by
          rw [← finSum_add]
          apply finSum_congr; intro j
          rw [← finSum_add]
          apply finSum_congr; intro i
          by_cases h : i.1 < j.1
          · simp only [h, ↓reduceIte]
            rw [← M.V.smul_add]
            congr 1
            unfold ceDiffBrk
            dsimp only
            rw [finSum_succ_zero]
            rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun r => by simp), finSum_zero, M.V.zero_add, ← finSum_add]
            apply finSum_congr; intro s
            rw [finSum_succ_zero]
            simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add]
            congr 1
            · rw [finDelete_finCons_succ, finDelete_finCons_zero]; rfl
            apply finSum_congr; intro r
            by_cases hrs : r.1 < s.1
            · have hrs1 : r.1 + 1 < s.1 + 1 := Nat.add_lt_add_right hrs 1
              simp only [hrs, hrs1, ↓reduceIte, finDelete_finCons_succ]
              rfl
            · have hrs1 : ¬(r.1 + 1 < s.1 + 1) := by omega
              simp only [hrs, hrs1, ↓reduceIte]
          · simp only [h, ↓reduceIte, M.V.add_zero]
        rw [hrew, ceDiff_sq_BB0 ω xs, ceDiff_sq_BBplus ω xs, M.V.add_zero]
    rw [hAct, hBrk, hBA, hBB, M.V.add_zero, qs_add_four,
        ceDiff_sq_AA_BA0 ω xs, ceDiff_sq_AB_BAplus ω xs, M.V.add_zero]

private theorem part1_ce_complex :
    ∀ (g : LieAlg) (M : LieMod g) (k : Nat) (ω : CECochain g M k),
      ∃ dω : CECochain g M (k + 1),
        (∀ xs, dω.toFun xs = ceDiffFun ω xs) ∧ IsCECocycle dω := by
  intro g M k ω
  exact ⟨ceDiff ω, fun _ => rfl, ceDiff_sq_eq_zero ω⟩

/-! ## Section 3: Part 2 — Classical abelian extensions (`H²_CE(g, M)`) -/

local instance qsAddAssocInst (V : QSpace) : Std.Associative V.add := ⟨V.add_assoc⟩
local instance qsAddCommInst (V : QSpace) : Std.Commutative V.add := ⟨V.add_comm⟩

private def vec1 {α : Type} (x : α) : Fin 1 → α := fun _ => x

private def vec2 {α : Type} (x y : α) : Fin 2 → α :=
  fun i => if i.1 = 0 then x else y

private def vec3 {α : Type} (x y z : α) : Fin 3 → α :=
  fun i => if i.1 = 0 then x else if i.1 = 1 then y else z

private def vec4 {α : Type} (a b c d : α) : Fin 4 → α :=
  fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d

private theorem fin2_eq_vec2 {α : Type} (xs : Fin 2 → α) :
    xs = vec2 (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem fin3_eq_vec3 {α : Type} (xs : Fin 3 → α) :
    xs = vec3 (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem fin4_eq_vec4 {α : Type} (xs : Fin 4 → α) :
    xs = vec4 (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩) (xs ⟨3, by decide⟩) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

private theorem ceDiffFun_deg1 {g : LieAlg} {M : LieMod g}
    (η : CECochain g M 1) (x y : g.V.Carrier) :
    ceDiffFun η (vec2 x y) =
      M.V.add
        (M.V.add (M.act x (η.toFun (vec1 y))) (M.V.neg (M.act y (η.toFun (vec1 x)))))
        (M.V.neg (η.toFun (vec1 (g.bracket x y)))) := by
  unfold ceDiffFun ceDiffAct ceDiffBrk
  simp only [finSum, M.V.zero_add]
  have h0 : signQ 0 = 1 := rfl
  have h1 : signQ 1 = -1 := rfl
  have hv0 : vec2 x y ⟨0, by decide⟩ = x := rfl
  have hv1 : vec2 x y ⟨1, by decide⟩ = y := rfl
  have hc01 : finCons (g.bracket (vec2 x y ⟨0, by decide⟩) (vec2 x y ⟨1, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨1, by decide⟩ (vec2 x y))) =
      vec1 (g.bracket x y) := by
    funext i; match i with | ⟨0, _⟩ => rfl
  have hd0 : finDelete (⟨0, by decide⟩ : Fin 2) (vec2 x y) = vec1 y := by
    funext i; match i with | ⟨0, _⟩ => rfl
  have hd1 : finDelete (⟨1, by decide⟩ : Fin 2) (vec2 x y) = vec1 x := by
    funext i; match i with | ⟨0, _⟩ => rfl
  rw [hc01, hd0, hd1, hv0, hv1]
  have hlt00 : ¬((0 : Nat) < 0) := by decide
  have hlt01 : (0 : Nat) < 1 := by decide
  simp only [hlt00, hlt01, ↓reduceIte, Nat.zero_add, h0, h1, M.V.one_smul, qs_neg_one_smul,
             M.V.zero_add]

private theorem ceDiffFun_deg2 {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (x y z : g.V.Carrier) :
    ceDiffFun ω (vec3 x y z) =
      M.V.add
        (M.V.add
          (M.V.add (M.act x (ω.toFun (vec2 y z))) (M.V.neg (M.act y (ω.toFun (vec2 x z)))))
          (M.act z (ω.toFun (vec2 x y))))
        (M.V.add
          (M.V.add (M.V.neg (ω.toFun (vec2 (g.bracket x y) z)))
            (ω.toFun (vec2 (g.bracket x z) y)))
          (M.V.neg (ω.toFun (vec2 (g.bracket y z) x)))) := by
  unfold ceDiffFun ceDiffAct ceDiffBrk
  simp only [finSum, M.V.zero_add]
  have h0 : signQ 0 = 1 := rfl
  have h1 : signQ 1 = -1 := rfl
  have h2 : signQ 2 = 1 := rfl
  have hv0 : vec3 x y z ⟨0, by decide⟩ = x := rfl
  have hv1 : vec3 x y z ⟨1, by decide⟩ = y := rfl
  have hv2 : vec3 x y z ⟨2, by decide⟩ = z := rfl
  have hc01 : finCons (g.bracket (vec3 x y z ⟨0, by decide⟩) (vec3 x y z ⟨1, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨1, by decide⟩ (vec3 x y z))) =
      vec2 (g.bracket x y) z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hc02 : finCons (g.bracket (vec3 x y z ⟨0, by decide⟩) (vec3 x y z ⟨2, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨2, by decide⟩ (vec3 x y z))) =
      vec2 (g.bracket x z) y := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hc12 : finCons (g.bracket (vec3 x y z ⟨1, by decide⟩) (vec3 x y z ⟨2, by decide⟩))
      (finDelete ⟨1, by decide⟩ (finDelete ⟨2, by decide⟩ (vec3 x y z))) =
      vec2 (g.bracket y z) x := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hd0 : finDelete (⟨0, by decide⟩ : Fin 3) (vec3 x y z) = vec2 y z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hd1 : finDelete (⟨1, by decide⟩ : Fin 3) (vec3 x y z) = vec2 x z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hd2 : finDelete (⟨2, by decide⟩ : Fin 3) (vec3 x y z) = vec2 x y := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hlt00 : ¬((0 : Nat) < 0) := by decide
  have hlt10 : ¬((1 : Nat) < 0) := by decide
  have hlt11 : ¬((1 : Nat) < 1) := by decide
  have hlt01 : (0 : Nat) < 1 := by decide
  have hlt02 : (0 : Nat) < 2 := by decide
  have hlt12 : (1 : Nat) < 2 := by decide
  simp only [hlt00, hlt10, hlt11, hlt01, hlt02, hlt12, ↓reduceIte, M.V.zero_add, M.V.add_zero]
  rw [hc01, hc02, hc12, hd0, hd1, hd2, hv0, hv1, hv2]
  have hs12 : signQ (1 + 2) = -1 := rfl
  rw [h0, h1, h2, hs12]
  simp only [M.V.one_smul, qs_neg_one_smul]
  congr 1; ac_rfl

private theorem extCurvature_spec {g : LieAlg} {M : LieMod g}
    (E : AbelianLieExt g M) (x y : g.V.Carrier) :
    E.iota.toFun (extCurvature E x y) =
      E.E.V.add (E.E.bracket (E.sec.toFun x) (E.sec.toFun y))
        (E.E.V.neg (E.sec.toFun (g.bracket x y))) :=
  E.kerLift_spec _ _

private def extCochain {g : LieAlg} {M : LieMod g} (E : AbelianLieExt g M) :
    CECochain g M 2 where
  toFun xs := extCurvature E (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)
  map_add i xs x y := by
    apply E.iota_inj
    rw [E.iota.map_add, extCurvature_spec, extCurvature_spec, extCurvature_spec]
    match i with
    | ⟨0, _⟩ =>
      simp only [finUpdate, ↓reduceIte]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]
      rw [E.sec.map_add, E.E.bracket_add_left, g.bracket_add_left, E.sec.map_add,
          qs_neg_add_distrib]
      ac_rfl
    | ⟨1, _⟩ =>
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, hne, ↓reduceIte]
      rw [E.sec.map_add, E.E.bracket_add_right, g.bracket_add_right, E.sec.map_add,
          qs_neg_add_distrib]
      ac_rfl
  map_smul i xs c x := by
    apply E.iota_inj
    rw [E.iota.map_smul, extCurvature_spec, extCurvature_spec]
    match i with
    | ⟨0, _⟩ =>
      simp only [finUpdate, ↓reduceIte]
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ↓reduceIte]
      rw [E.sec.map_smul, E.E.bracket_smul_left, g.bracket_smul_left, E.sec.map_smul,
          ← qs_smul_neg, ← E.E.V.smul_add]
    | ⟨1, _⟩ =>
      have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, hne, ↓reduceIte]
      rw [E.sec.map_smul, lie_bracket_smul_right, lie_bracket_smul_right, E.sec.map_smul,
          ← qs_smul_neg, ← E.E.V.smul_add]
  map_alt xs i j hij hxy := by
    apply E.iota_inj
    rw [qlin_map_zero, extCurvature_spec]
    have h01 : xs ⟨0, by decide⟩ = xs ⟨1, by decide⟩ := by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact hxy
      | ⟨1, _⟩, ⟨0, _⟩ => exact hxy.symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
    rw [h01, E.E.bracket_self, g.bracket_self, qlin_map_zero, qs_neg_zero, E.E.V.add_zero]

private theorem extCochain_cocycle {g : LieAlg} {M : LieMod g}
    (E : AbelianLieExt g M) : IsCECocycle (extCochain E) := by
  intro xs
  rw [fin3_eq_vec3 xs]
  set x := xs ⟨0, by decide⟩
  set y := xs ⟨1, by decide⟩
  set z := xs ⟨2, by decide⟩
  rw [ceDiffFun_deg2]
  apply E.iota_inj
  rw [qlin_map_zero]
  simp only [E.iota.map_add, qlin_map_neg]
  have hact : ∀ a b c : g.V.Carrier,
      E.iota.toFun (M.act a ((extCochain E).toFun (vec2 b c))) =
      E.E.V.add (E.E.bracket (E.sec.toFun a) (E.E.bracket (E.sec.toFun b) (E.sec.toFun c)))
        (E.E.V.neg (E.E.bracket (E.sec.toFun a) (E.sec.toFun (g.bracket b c)))) := by
    intro a b c
    have h1 := E.act_compat (E.sec.toFun a) ((extCochain E).toFun (vec2 b c))
    rw [E.pi_sec] at h1
    rw [← h1]
    change E.E.bracket (E.sec.toFun a) (E.iota.toFun (extCurvature E b c)) = _
    rw [extCurvature_spec, E.E.bracket_add_right, lie_bracket_neg_right]
  have hval : ∀ a b : g.V.Carrier,
      E.iota.toFun ((extCochain E).toFun (vec2 a b)) =
      E.E.V.add (E.E.bracket (E.sec.toFun a) (E.sec.toFun b))
        (E.E.V.neg (E.sec.toFun (g.bracket a b))) := by
    intro a b
    exact extCurvature_spec E a b
  rw [hact x y z, hact y x z, hact z x y,
      hval (g.bracket x y) z, hval (g.bracket x z) y, hval (g.bracket y z) x]
  simp only [qs_neg_add_distrib, qs_neg_neg]
  have hJ1 : E.E.V.add (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.E.bracket (E.sec.toFun y) (E.sec.toFun z)))
      (E.E.bracket (E.sec.toFun y) (E.E.bracket (E.sec.toFun z) (E.sec.toFun x))))
      (E.E.bracket (E.sec.toFun z) (E.E.bracket (E.sec.toFun x) (E.sec.toFun y))) = E.E.V.zero :=
    E.E.jacobi _ _ _
  have hJ2 : E.sec.toFun (g.V.add (g.V.add (g.bracket x (g.bracket y z))
      (g.bracket y (g.bracket z x))) (g.bracket z (g.bracket x y))) = E.E.V.zero := by
    rw [g.jacobi, qlin_map_zero]
  rw [E.sec.map_add, E.sec.map_add] at hJ2
  have ha1 : E.E.V.neg (E.E.bracket (E.sec.toFun y) (E.E.bracket (E.sec.toFun x) (E.sec.toFun z))) =
      E.E.bracket (E.sec.toFun y) (E.E.bracket (E.sec.toFun z) (E.sec.toFun x)) := by
    rw [lie_bracket_antisymm E.E (E.sec.toFun x) (E.sec.toFun z), lie_bracket_neg_right, qs_neg_neg]
  have ha2 : E.E.V.neg (E.E.bracket (E.sec.toFun (g.bracket x y)) (E.sec.toFun z)) =
      E.E.bracket (E.sec.toFun z) (E.sec.toFun (g.bracket x y)) := by
    rw [lie_bracket_antisymm E.E (E.sec.toFun (g.bracket x y)) (E.sec.toFun z), qs_neg_neg]
  have ha3 : E.E.bracket (E.sec.toFun (g.bracket x z)) (E.sec.toFun y) =
      E.E.V.neg (E.E.bracket (E.sec.toFun y) (E.sec.toFun (g.bracket x z))) :=
    lie_bracket_antisymm E.E _ _
  have ha4 : E.E.V.neg (E.E.bracket (E.sec.toFun (g.bracket y z)) (E.sec.toFun x)) =
      E.E.bracket (E.sec.toFun x) (E.sec.toFun (g.bracket y z)) := by
    rw [lie_bracket_antisymm E.E (E.sec.toFun (g.bracket y z)) (E.sec.toFun x), qs_neg_neg]
  have hb1 : E.sec.toFun (g.bracket (g.bracket x y) z) =
      E.E.V.neg (E.sec.toFun (g.bracket z (g.bracket x y))) := by
    rw [lie_bracket_antisymm g (g.bracket x y) z, qlin_map_neg]
  have hb2 : E.E.V.neg (E.sec.toFun (g.bracket (g.bracket x z) y)) =
      E.E.V.neg (E.sec.toFun (g.bracket y (g.bracket z x))) := by
    rw [lie_bracket_antisymm g x z, lie_bracket_neg_left, lie_bracket_antisymm g (g.bracket z x) y,
        qs_neg_neg]
  have hb3 : E.sec.toFun (g.bracket (g.bracket y z) x) =
      E.E.V.neg (E.sec.toFun (g.bracket x (g.bracket y z))) := by
    rw [lie_bracket_antisymm g (g.bracket y z) x, qlin_map_neg]
  rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3]
  have hre :
      E.E.V.add
        (E.E.V.add
          (E.E.V.add
            (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.E.bracket (E.sec.toFun y) (E.sec.toFun z)))
              (E.E.V.neg (E.E.bracket (E.sec.toFun x) (E.sec.toFun (g.bracket y z)))))
            (E.E.V.add (E.E.bracket (E.sec.toFun y) (E.E.bracket (E.sec.toFun z) (E.sec.toFun x)))
              (E.E.bracket (E.sec.toFun y) (E.sec.toFun (g.bracket x z)))))
          (E.E.V.add (E.E.bracket (E.sec.toFun z) (E.E.bracket (E.sec.toFun x) (E.sec.toFun y)))
            (E.E.V.neg (E.E.bracket (E.sec.toFun z) (E.sec.toFun (g.bracket x y))))))
        (E.E.V.add
          (E.E.V.add
            (E.E.V.add (E.E.bracket (E.sec.toFun z) (E.sec.toFun (g.bracket x y)))
              (E.E.V.neg (E.sec.toFun (g.bracket z (g.bracket x y)))))
            (E.E.V.add (E.E.V.neg (E.E.bracket (E.sec.toFun y) (E.sec.toFun (g.bracket x z))))
              (E.E.V.neg (E.sec.toFun (g.bracket y (g.bracket z x))))))
          (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.sec.toFun (g.bracket y z)))
            (E.E.V.neg (E.sec.toFun (g.bracket x (g.bracket y z)))))) =
      E.E.V.add
        (E.E.V.add
          (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.E.bracket (E.sec.toFun y) (E.sec.toFun z)))
            (E.E.bracket (E.sec.toFun y) (E.E.bracket (E.sec.toFun z) (E.sec.toFun x))))
          (E.E.bracket (E.sec.toFun z) (E.E.bracket (E.sec.toFun x) (E.sec.toFun y))))
        (E.E.V.add
          (E.E.V.neg
            (E.E.V.add
              (E.E.V.add (E.sec.toFun (g.bracket x (g.bracket y z)))
                (E.sec.toFun (g.bracket y (g.bracket z x))))
              (E.sec.toFun (g.bracket z (g.bracket x y)))))
          (E.E.V.add
            (E.E.V.add (E.E.bracket (E.sec.toFun x) (E.sec.toFun (g.bracket y z)))
              (E.E.V.neg (E.E.bracket (E.sec.toFun x) (E.sec.toFun (g.bracket y z)))))
            (E.E.V.add
              (E.E.V.add (E.E.bracket (E.sec.toFun y) (E.sec.toFun (g.bracket x z)))
                (E.E.V.neg (E.E.bracket (E.sec.toFun y) (E.sec.toFun (g.bracket x z)))))
              (E.E.V.add (E.E.bracket (E.sec.toFun z) (E.sec.toFun (g.bracket x y)))
                (E.E.V.neg (E.E.bracket (E.sec.toFun z) (E.sec.toFun (g.bracket x y)))))))) := by
    simp only [qs_neg_add_distrib]
    ac_rfl
  rw [hre, hJ1, hJ2, qs_neg_zero, E.E.V.add_neg, E.E.V.add_neg, E.E.V.add_neg,
      E.E.V.add_zero, E.E.V.add_zero, E.E.V.add_zero, E.E.V.add_zero]

/-- Product vector space `g.V × M.V` for the semidirect product extension. -/
private def prodQSpace (A B : QSpace) : QSpace where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add u v := (A.add u.1 v.1, B.add u.2 v.2)
  neg u := (A.neg u.1, B.neg u.2)
  smul c u := (A.smul c u.1, B.smul c u.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_zero _ := Prod.ext (A.add_zero _) (B.add_zero _)
  add_neg _ := Prod.ext (A.add_neg _) (B.add_neg _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  smul_add _ _ _ := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (A.mul_smul _ _ _) (B.mul_smul _ _ _)
  one_smul _ := Prod.ext (A.one_smul _) (B.one_smul _)

private theorem cochain2_add_left {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (x y z : g.V.Carrier) :
    ω.toFun (vec2 (g.V.add x y) z) = M.V.add (ω.toFun (vec2 x z)) (ω.toFun (vec2 y z)) := by
  have h0 := ω.map_add ⟨0, by decide⟩ (vec2 x z) x y
  have h1 : finUpdate (vec2 x z) ⟨0, by decide⟩ (g.V.add x y) = vec2 (g.V.add x y) z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h2 : finUpdate (vec2 x z) ⟨0, by decide⟩ x = vec2 x z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h3 : finUpdate (vec2 x z) ⟨0, by decide⟩ y = vec2 y z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [h1, h2, h3] at h0; exact h0

private theorem cochain2_add_right {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (x y z : g.V.Carrier) :
    ω.toFun (vec2 x (g.V.add y z)) = M.V.add (ω.toFun (vec2 x y)) (ω.toFun (vec2 x z)) := by
  have h0 := ω.map_add ⟨1, by decide⟩ (vec2 x y) y z
  have h1 : finUpdate (vec2 x y) ⟨1, by decide⟩ (g.V.add y z) = vec2 x (g.V.add y z) := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h2 : finUpdate (vec2 x y) ⟨1, by decide⟩ y = vec2 x y := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h3 : finUpdate (vec2 x y) ⟨1, by decide⟩ z = vec2 x z := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [h1, h2, h3] at h0; exact h0

private theorem cochain2_smul_left {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (c : ℚ) (x y : g.V.Carrier) :
    ω.toFun (vec2 (g.V.smul c x) y) = M.V.smul c (ω.toFun (vec2 x y)) := by
  have h0 := ω.map_smul ⟨0, by decide⟩ (vec2 x y) c x
  have h1 : finUpdate (vec2 x y) ⟨0, by decide⟩ (g.V.smul c x) = vec2 (g.V.smul c x) y := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have h2 : finUpdate (vec2 x y) ⟨0, by decide⟩ x = vec2 x y := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [h1, h2] at h0; exact h0

private theorem cochain2_self {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (x : g.V.Carrier) :
    ω.toFun (vec2 x x) = M.V.zero :=
  ω.map_alt (vec2 x x) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) rfl

private theorem cochain2_antisymm {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (x y : g.V.Carrier) :
    ω.toFun (vec2 x y) = M.V.neg (ω.toFun (vec2 y x)) := by
  have h0 := cochain2_self ω (g.V.add x y)
  rw [cochain2_add_left, cochain2_add_right, cochain2_add_right,
      cochain2_self, cochain2_self, M.V.zero_add, M.V.add_zero, M.V.add_comm] at h0
  exact qs_neg_eq_of_add_eq_zero M.V h0

private def semidirectLieAlg {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (hω : IsCECocycle ω) : LieAlg where
  V := prodQSpace g.V M.V
  bracket u v :=
    (g.bracket u.1 v.1,
     M.V.add (M.V.add (M.act u.1 v.2) (M.V.neg (M.act v.1 u.2))) (ω.toFun (vec2 u.1 v.1)))
  bracket_add_left u v w := by
    apply Prod.ext
    · exact g.bracket_add_left u.1 v.1 w.1
    · change M.V.add (M.V.add (M.act (g.V.add u.1 v.1) w.2)
          (M.V.neg (M.act w.1 (M.V.add u.2 v.2))))
          (ω.toFun (vec2 (g.V.add u.1 v.1) w.1)) = _
      dsimp only [prodQSpace]
      rw [M.act_add_left, M.act_add_right, qs_neg_add_distrib, cochain2_add_left]
      ac_rfl
  bracket_add_right u v w := by
    apply Prod.ext
    · exact g.bracket_add_right u.1 v.1 w.1
    · change M.V.add (M.V.add (M.act u.1 (M.V.add v.2 w.2))
          (M.V.neg (M.act (g.V.add v.1 w.1) u.2)))
          (ω.toFun (vec2 u.1 (g.V.add v.1 w.1))) = _
      dsimp only [prodQSpace]
      rw [M.act_add_right, M.act_add_left, qs_neg_add_distrib, cochain2_add_right]
      ac_rfl
  bracket_smul_left c u v := by
    apply Prod.ext
    · exact g.bracket_smul_left c u.1 v.1
    · change M.V.add (M.V.add (M.act (g.V.smul c u.1) v.2)
          (M.V.neg (M.act v.1 (M.V.smul c u.2))))
          (ω.toFun (vec2 (g.V.smul c u.1) v.1)) =
        M.V.smul c _
      rw [M.act_smul_left, M.act_smul_right, ← qs_smul_neg, cochain2_smul_left,
          ← M.V.smul_add, ← M.V.smul_add]
  bracket_self u := by
    apply Prod.ext
    · exact g.bracket_self u.1
    · change M.V.add (M.V.add (M.act u.1 u.2) (M.V.neg (M.act u.1 u.2)))
          (ω.toFun (vec2 u.1 u.1)) = M.V.zero
      rw [M.V.add_neg, cochain2_self, M.V.add_zero]
  jacobi u v w := by
    apply Prod.ext
    · exact g.jacobi u.1 v.1 w.1
    · change M.V.add
        (M.V.add
          (M.V.add (M.V.add (M.act u.1 (M.V.add (M.V.add (M.act v.1 w.2) (M.V.neg (M.act w.1 v.2)))
              (ω.toFun (vec2 v.1 w.1))))
            (M.V.neg (M.act (g.bracket v.1 w.1) u.2)))
            (ω.toFun (vec2 u.1 (g.bracket v.1 w.1))))
          (M.V.add (M.V.add (M.act v.1 (M.V.add (M.V.add (M.act w.1 u.2) (M.V.neg (M.act u.1 w.2)))
              (ω.toFun (vec2 w.1 u.1))))
            (M.V.neg (M.act (g.bracket w.1 u.1) v.2)))
            (ω.toFun (vec2 v.1 (g.bracket w.1 u.1)))))
        (M.V.add (M.V.add (M.act w.1 (M.V.add (M.V.add (M.act u.1 v.2) (M.V.neg (M.act v.1 u.2)))
            (ω.toFun (vec2 u.1 v.1))))
          (M.V.neg (M.act (g.bracket u.1 v.1) w.2)))
          (ω.toFun (vec2 w.1 (g.bracket u.1 v.1)))) = M.V.zero
      simp only [M.act_add_right, mod_act_neg_right, M.act_bracket, qs_neg_add_distrib, qs_neg_neg]
      have hcoc := hω (vec3 u.1 v.1 w.1)
      rw [ceDiffFun_deg2] at hcoc
      have hw1 : ω.toFun (vec2 w.1 u.1) = M.V.neg (ω.toFun (vec2 u.1 w.1)) :=
        cochain2_antisymm ω w.1 u.1
      have hw2 : ω.toFun (vec2 u.1 (g.bracket v.1 w.1)) =
          M.V.neg (ω.toFun (vec2 (g.bracket v.1 w.1) u.1)) :=
        cochain2_antisymm ω u.1 (g.bracket v.1 w.1)
      have hw3 : ω.toFun (vec2 v.1 (g.bracket w.1 u.1)) =
          ω.toFun (vec2 (g.bracket u.1 w.1) v.1) := by
        rw [lie_bracket_antisymm g w.1 u.1, cochain2_antisymm ω v.1 _,
            ← qs_neg_one_smul g.V, cochain2_smul_left, qs_neg_one_smul M.V, qs_neg_neg]
      have hw4 : ω.toFun (vec2 w.1 (g.bracket u.1 v.1)) =
          M.V.neg (ω.toFun (vec2 (g.bracket u.1 v.1) w.1)) :=
        cochain2_antisymm ω w.1 (g.bracket u.1 v.1)
      rw [hw1, mod_act_neg_right, hw2, hw3, hw4]
      have hre :
          M.V.add
            (M.V.add
              (M.V.add (M.V.add
                  (M.V.add (M.V.add (M.act u.1 (M.act v.1 w.2)) (M.V.neg (M.act u.1 (M.act w.1 v.2))))
                    (M.act u.1 (ω.toFun (vec2 v.1 w.1))))
                  (M.V.add (M.V.neg (M.act v.1 (M.act w.1 u.2))) (M.act w.1 (M.act v.1 u.2))))
                (M.V.neg (ω.toFun (vec2 (g.bracket v.1 w.1) u.1))))
              (M.V.add (M.V.add
                  (M.V.add (M.V.add (M.act v.1 (M.act w.1 u.2)) (M.V.neg (M.act v.1 (M.act u.1 w.2))))
                    (M.V.neg (M.act v.1 (ω.toFun (vec2 u.1 w.1)))))
                  (M.V.add (M.V.neg (M.act w.1 (M.act u.1 v.2))) (M.act u.1 (M.act w.1 v.2))))
                (ω.toFun (vec2 (g.bracket u.1 w.1) v.1))))
            (M.V.add (M.V.add
                (M.V.add (M.V.add (M.act w.1 (M.act u.1 v.2)) (M.V.neg (M.act w.1 (M.act v.1 u.2))))
                  (M.act w.1 (ω.toFun (vec2 u.1 v.1))))
                (M.V.add (M.V.neg (M.act u.1 (M.act v.1 w.2))) (M.act v.1 (M.act u.1 w.2))))
              (M.V.neg (ω.toFun (vec2 (g.bracket u.1 v.1) w.1)))) =
          M.V.add
            (M.V.add
              (M.V.add
                (M.V.add (M.act u.1 (ω.toFun (vec2 v.1 w.1)))
                  (M.V.neg (M.act v.1 (ω.toFun (vec2 u.1 w.1)))))
                (M.act w.1 (ω.toFun (vec2 u.1 v.1))))
              (M.V.add
                (M.V.add (M.V.neg (ω.toFun (vec2 (g.bracket u.1 v.1) w.1)))
                  (ω.toFun (vec2 (g.bracket u.1 w.1) v.1)))
                (M.V.neg (ω.toFun (vec2 (g.bracket v.1 w.1) u.1)))))
            (M.V.add
              (M.V.add (M.act u.1 (M.act v.1 w.2)) (M.V.neg (M.act u.1 (M.act v.1 w.2))))
              (M.V.add
                (M.V.add (M.act u.1 (M.act w.1 v.2)) (M.V.neg (M.act u.1 (M.act w.1 v.2))))
                (M.V.add
                  (M.V.add (M.act v.1 (M.act w.1 u.2)) (M.V.neg (M.act v.1 (M.act w.1 u.2))))
                  (M.V.add
                    (M.V.add (M.act v.1 (M.act u.1 w.2)) (M.V.neg (M.act v.1 (M.act u.1 w.2))))
                    (M.V.add
                      (M.V.add (M.act w.1 (M.act u.1 v.2)) (M.V.neg (M.act w.1 (M.act u.1 v.2))))
                      (M.V.add (M.act w.1 (M.act v.1 u.2)) (M.V.neg (M.act w.1 (M.act v.1 u.2))))))))) := by
        ac_rfl
      rw [hre, hcoc]
      simp only [M.V.add_neg, M.V.add_zero]

private def semidirectExt {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 2) (hω : IsCECocycle ω) : AbelianLieExt g M where
  E := semidirectLieAlg ω hω
  iota := {
    toFun := fun v => (g.V.zero, v)
    map_add := fun u v => Prod.ext (g.V.add_zero g.V.zero).symm rfl
    map_smul := fun c v => Prod.ext (qs_smul_zero g.V c).symm rfl
  }
  pi := {
    toLin := {
      toFun := Prod.fst
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    map_bracket := fun _ _ => rfl
  }
  sec := {
    toFun := fun x => (x, M.V.zero)
    map_add := fun x y => Prod.ext rfl (M.V.add_zero M.V.zero).symm
    map_smul := fun c x => Prod.ext rfl (qs_smul_zero M.V c).symm
  }
  kerLift := fun e _ => e.2
  iota_inj := fun _ _ h => congrArg Prod.snd h
  pi_iota := fun _ => rfl
  kerLift_spec := fun e he => Prod.ext he.symm rfl
  pi_sec := fun _ => rfl
  abelian_ker := fun u v => by
    apply Prod.ext
    · exact g.bracket_self g.V.zero
    · change M.V.add (M.V.add (M.act g.V.zero v) (M.V.neg (M.act g.V.zero u)))
        (ω.toFun (vec2 g.V.zero g.V.zero)) = M.V.zero
      rw [mod_act_zero_left, mod_act_zero_left, qs_neg_zero, cochain2_self,
          M.V.add_zero, M.V.add_zero]
  act_compat := fun e v => by
    apply Prod.ext
    · exact lie_bracket_zero_right g e.1
    · change M.V.add (M.V.add (M.act e.1 v) (M.V.neg (M.act g.V.zero e.2)))
        (ω.toFun (vec2 e.1 g.V.zero)) = M.act e.1 v
      have hw0 : ω.toFun (vec2 e.1 g.V.zero) = M.V.zero := by
        rw [cochain2_antisymm, ← qs_zero_smul g.V g.V.zero, cochain2_smul_left,
            qs_zero_smul, qs_neg_zero]
      rw [mod_act_zero_left, qs_neg_zero, M.V.add_zero, hw0, M.V.add_zero]

private theorem part2_extensions :
    ∀ (g : LieAlg) (M : LieMod g),
      (∀ E : AbelianLieExt g M,
        ∃ ω : CECochain g M 2,
          (∀ xs, ω.toFun xs = extCurvature E (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) ∧
          IsCECocycle ω) ∧
      (∀ ω : CECochain g M 2, IsCECocycle ω →
        ∃ E : AbelianLieExt g M,
          ∀ xs : Fin 2 → g.V.Carrier,
            extCurvature E (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) = ω.toFun xs) ∧
      (∀ (E₁ E₂ : AbelianLieExt g M) (ω₁ ω₂ : CECochain g M 2),
        (∀ xs, ω₁.toFun xs = extCurvature E₁ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) →
        (∀ xs, ω₂.toFun xs = extCurvature E₂ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) →
        (Nonempty (AbelianLieExtEquiv E₁ E₂) ↔ Cohomologous ω₁ ω₂)) := by
  intro g M
  refine ⟨?_, ?_, ?_⟩
  · intro E
    exact ⟨extCochain E, fun _ => rfl, extCochain_cocycle E⟩
  · intro ω hω
    refine ⟨semidirectExt ω hω, ?_⟩
    intro xs
    change M.V.add
        (M.V.add (M.V.add (M.act (xs ⟨0, by decide⟩) M.V.zero)
            (M.V.neg (M.act (xs ⟨1, by decide⟩) M.V.zero)))
          (ω.toFun (vec2 (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩))))
        (M.V.neg M.V.zero) = ω.toFun xs
    rw [mod_act_zero_right, mod_act_zero_right, qs_neg_zero, M.V.add_zero, M.V.add_zero,
        M.V.zero_add, ← fin2_eq_vec2 xs]
  · intro E₁ E₂ ω₁ ω₂ hω₁ hω₂
    constructor
    · rintro ⟨φ⟩
      have hker : ∀ x : g.V.Carrier,
          E₂.pi.toLin.toFun (E₂.E.V.add (φ.toHom.toLin.toFun (E₁.sec.toFun x))
            (E₂.E.V.neg (E₂.sec.toFun x))) = g.V.zero := by
        intro x
        rw [E₂.pi.toLin.map_add, qlin_map_neg, φ.comm_pi, E₁.pi_sec, E₂.pi_sec, g.V.add_neg]
      let f : g.V.Carrier → M.V.Carrier := fun x => E₂.kerLift _ (hker x)
      have hf_spec : ∀ x, φ.toHom.toLin.toFun (E₁.sec.toFun x) =
          E₂.E.V.add (E₂.sec.toFun x) (E₂.iota.toFun (f x)) := by
        intro x
        have hs := E₂.kerLift_spec _ (hker x)
        change E₂.iota.toFun (f x) = _ at hs
        rw [hs, E₂.E.V.add_comm (E₂.sec.toFun x), qs_add_sub_cancel]
      let η : CECochain g M 1 := {
        toFun := fun xs => f (xs ⟨0, by decide⟩)
        map_add := fun i xs x y => by
          match i with
          | ⟨0, _⟩ =>
            simp only [finUpdate, ↓reduceIte]
            apply E₂.iota_inj
            rw [E₂.iota.map_add]
            have h1 := E₂.kerLift_spec _ (hker (g.V.add x y))
            have h2 := E₂.kerLift_spec _ (hker x)
            have h3 := E₂.kerLift_spec _ (hker y)
            change E₂.iota.toFun (f (g.V.add x y)) = _ at h1
            change E₂.iota.toFun (f x) = _ at h2
            change E₂.iota.toFun (f y) = _ at h3
            rw [h1, h2, h3, E₁.sec.map_add, φ.toHom.toLin.map_add, E₂.sec.map_add,
                qs_neg_add_distrib]
            ac_rfl
        map_smul := fun i xs c x => by
          match i with
          | ⟨0, _⟩ =>
            simp only [finUpdate, ↓reduceIte]
            apply E₂.iota_inj
            rw [E₂.iota.map_smul]
            have h1 := E₂.kerLift_spec _ (hker (g.V.smul c x))
            have h2 := E₂.kerLift_spec _ (hker x)
            change E₂.iota.toFun (f (g.V.smul c x)) = _ at h1
            change E₂.iota.toFun (f x) = _ at h2
            rw [h1, h2, E₁.sec.map_smul, φ.toHom.toLin.map_smul, E₂.sec.map_smul,
                ← qs_smul_neg, ← E₂.E.V.smul_add]
        map_alt := fun _ i j hij _ => by
          match i, j with | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      }
      refine ⟨η, ?_⟩
      intro xs
      rw [fin2_eq_vec2 xs]
      set x := xs ⟨0, by decide⟩
      set y := xs ⟨1, by decide⟩
      rw [hω₁, hω₂, ceDiffFun_deg1]
      change M.V.add (extCurvature E₁ x y) (M.V.neg (extCurvature E₂ x y)) =
        M.V.add (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x)))) (M.V.neg (f (g.bracket x y)))
      apply E₂.iota_inj
      simp only [E₂.iota.map_add, qlin_map_neg]
      have h1 : E₂.iota.toFun (extCurvature E₁ x y) =
          φ.toHom.toLin.toFun (E₁.iota.toFun (extCurvature E₁ x y)) := (φ.comm_iota _).symm
      rw [h1, extCurvature_spec E₁, φ.toHom.toLin.map_add, qlin_map_neg,
          φ.toHom.map_bracket, hf_spec x, hf_spec y, hf_spec (g.bracket x y)]
      rw [E₂.E.bracket_add_left, E₂.E.bracket_add_right, E₂.E.bracket_add_right,
          E₂.abelian_ker, E₂.E.V.add_zero]
      have ha1 : E₂.E.bracket (E₂.sec.toFun x) (E₂.iota.toFun (f y)) =
          E₂.iota.toFun (M.act x (f y)) := by
        rw [E₂.act_compat, E₂.pi_sec]
      have ha2 : E₂.E.bracket (E₂.iota.toFun (f x)) (E₂.sec.toFun y) =
          E₂.E.V.neg (E₂.iota.toFun (M.act y (f x))) := by
        rw [lie_bracket_antisymm E₂.E, E₂.act_compat, E₂.pi_sec]
      rw [ha1, ha2, extCurvature_spec E₂, qs_neg_add_distrib, qs_neg_add_distrib, qs_neg_neg]
      have hcancel :
          E₂.E.V.add
            (E₂.E.V.add
              (E₂.E.V.add
                (E₂.E.V.add (E₂.E.bracket (E₂.sec.toFun x) (E₂.sec.toFun y))
                  (E₂.iota.toFun (M.act x (f y))))
                (E₂.E.V.neg (E₂.iota.toFun (M.act y (f x)))))
              (E₂.E.V.add (E₂.E.V.neg (E₂.sec.toFun (g.bracket x y)))
                (E₂.E.V.neg (E₂.iota.toFun (f (g.bracket x y))))))
            (E₂.E.V.add (E₂.E.V.neg (E₂.E.bracket (E₂.sec.toFun x) (E₂.sec.toFun y)))
              (E₂.sec.toFun (g.bracket x y))) =
          E₂.E.V.add
            (E₂.E.V.add
              (E₂.E.V.add (E₂.iota.toFun (M.act x (f y))) (E₂.E.V.neg (E₂.iota.toFun (M.act y (f x)))))
              (E₂.E.V.neg (E₂.iota.toFun (f (g.bracket x y)))))
            (E₂.E.V.add
              (E₂.E.V.add (E₂.E.bracket (E₂.sec.toFun x) (E₂.sec.toFun y))
                (E₂.E.V.neg (E₂.E.bracket (E₂.sec.toFun x) (E₂.sec.toFun y))))
              (E₂.E.V.add (E₂.sec.toFun (g.bracket x y))
                (E₂.E.V.neg (E₂.sec.toFun (g.bracket x y))))) := by
        ac_rfl
      rw [hcancel, E₂.E.V.add_neg, E₂.E.V.add_neg, E₂.E.V.add_zero, E₂.E.V.add_zero]
    · rintro ⟨η, hη⟩
      let f : g.V.Carrier → M.V.Carrier := fun x => η.toFun (vec1 x)
      have hf_add : ∀ x y, f (g.V.add x y) = M.V.add (f x) (f y) := by
        intro x y
        have h0 := η.map_add ⟨0, by decide⟩ (vec1 x) x y
        have h1 : finUpdate (vec1 x) ⟨0, by decide⟩ (g.V.add x y) = vec1 (g.V.add x y) := by
          funext i; match i with | ⟨0, _⟩ => rfl
        have h2 : finUpdate (vec1 x) ⟨0, by decide⟩ x = vec1 x := by
          funext i; match i with | ⟨0, _⟩ => rfl
        have h3 : finUpdate (vec1 x) ⟨0, by decide⟩ y = vec1 y := by
          funext i; match i with | ⟨0, _⟩ => rfl
        rw [h1, h2, h3] at h0; exact h0
      have hf_smul : ∀ c x, f (g.V.smul c x) = M.V.smul c (f x) := by
        intro c x
        have h0 := η.map_smul ⟨0, by decide⟩ (vec1 x) c x
        have h1 : finUpdate (vec1 x) ⟨0, by decide⟩ (g.V.smul c x) = vec1 (g.V.smul c x) := by
          funext i; match i with | ⟨0, _⟩ => rfl
        have h2 : finUpdate (vec1 x) ⟨0, by decide⟩ x = vec1 x := by
          funext i; match i with | ⟨0, _⟩ => rfl
        rw [h1, h2] at h0; exact h0
      have hf_zero : f g.V.zero = M.V.zero := by
        have h := hf_smul 0 g.V.zero
        rw [qs_zero_smul, qs_zero_smul] at h; exact h
      have hcurv : ∀ x y,
          M.V.add (extCurvature E₁ x y) (M.V.neg (extCurvature E₂ x y)) =
          M.V.add (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x))))
            (M.V.neg (f (g.bracket x y))) := by
        intro x y
        have h := hη (vec2 x y)
        rw [hω₁, hω₂, ceDiffFun_deg1] at h
        exact h
      have hker1 : ∀ e : E₁.E.V.Carrier,
          E₁.pi.toLin.toFun (E₁.E.V.add e (E₁.E.V.neg (E₁.sec.toFun (E₁.pi.toLin.toFun e)))) =
          g.V.zero := by
        intro e
        rw [E₁.pi.toLin.map_add, qlin_map_neg, E₁.pi_sec, g.V.add_neg]
      have hker2 : ∀ e : E₂.E.V.Carrier,
          E₂.pi.toLin.toFun (E₂.E.V.add e (E₂.E.V.neg (E₂.sec.toFun (E₂.pi.toLin.toFun e)))) =
          g.V.zero := by
        intro e
        rw [E₂.pi.toLin.map_add, qlin_map_neg, E₂.pi_sec, g.V.add_neg]
      let p1 : E₁.E.V.Carrier → M.V.Carrier := fun e => E₁.kerLift _ (hker1 e)
      let p2 : E₂.E.V.Carrier → M.V.Carrier := fun e => E₂.kerLift _ (hker2 e)
      have hp1_spec : ∀ e, e = E₁.E.V.add (E₁.sec.toFun (E₁.pi.toLin.toFun e)) (E₁.iota.toFun (p1 e)) := by
        intro e
        have hs := E₁.kerLift_spec _ (hker1 e)
        change E₁.iota.toFun (p1 e) = _ at hs
        rw [hs, E₁.E.V.add_comm (E₁.sec.toFun _), qs_add_sub_cancel]
      have hp2_spec : ∀ e, e = E₂.E.V.add (E₂.sec.toFun (E₂.pi.toLin.toFun e)) (E₂.iota.toFun (p2 e)) := by
        intro e
        have hs := E₂.kerLift_spec _ (hker2 e)
        change E₂.iota.toFun (p2 e) = _ at hs
        rw [hs, E₂.E.V.add_comm (E₂.sec.toFun _), qs_add_sub_cancel]
      have hp1_add : ∀ e₁ e₂, p1 (E₁.E.V.add e₁ e₂) = M.V.add (p1 e₁) (p1 e₂) := by
        intro e₁ e₂
        apply E₁.iota_inj
        rw [E₁.iota.map_add]
        have h1 := E₁.kerLift_spec _ (hker1 (E₁.E.V.add e₁ e₂))
        have h2 := E₁.kerLift_spec _ (hker1 e₁)
        have h3 := E₁.kerLift_spec _ (hker1 e₂)
        change E₁.iota.toFun (p1 (E₁.E.V.add e₁ e₂)) = _ at h1
        change E₁.iota.toFun (p1 e₁) = _ at h2
        change E₁.iota.toFun (p1 e₂) = _ at h3
        rw [h1, h2, h3, E₁.pi.toLin.map_add, E₁.sec.map_add, qs_neg_add_distrib]
        ac_rfl
      have hp1_smul : ∀ c e, p1 (E₁.E.V.smul c e) = M.V.smul c (p1 e) := by
        intro c e
        apply E₁.iota_inj
        rw [E₁.iota.map_smul]
        have h1 := E₁.kerLift_spec _ (hker1 (E₁.E.V.smul c e))
        have h2 := E₁.kerLift_spec _ (hker1 e)
        change E₁.iota.toFun (p1 (E₁.E.V.smul c e)) = _ at h1
        change E₁.iota.toFun (p1 e) = _ at h2
        rw [h1, h2, E₁.pi.toLin.map_smul, E₁.sec.map_smul, ← qs_smul_neg, ← E₁.E.V.smul_add]
      have hp2_add : ∀ e₁ e₂, p2 (E₂.E.V.add e₁ e₂) = M.V.add (p2 e₁) (p2 e₂) := by
        intro e₁ e₂
        apply E₂.iota_inj
        rw [E₂.iota.map_add]
        have h1 := E₂.kerLift_spec _ (hker2 (E₂.E.V.add e₁ e₂))
        have h2 := E₂.kerLift_spec _ (hker2 e₁)
        have h3 := E₂.kerLift_spec _ (hker2 e₂)
        change E₂.iota.toFun (p2 (E₂.E.V.add e₁ e₂)) = _ at h1
        change E₂.iota.toFun (p2 e₁) = _ at h2
        change E₂.iota.toFun (p2 e₂) = _ at h3
        rw [h1, h2, h3, E₂.pi.toLin.map_add, E₂.sec.map_add, qs_neg_add_distrib]
        ac_rfl
      have hp2_smul : ∀ c e, p2 (E₂.E.V.smul c e) = M.V.smul c (p2 e) := by
        intro c e
        apply E₂.iota_inj
        rw [E₂.iota.map_smul]
        have h1 := E₂.kerLift_spec _ (hker2 (E₂.E.V.smul c e))
        have h2 := E₂.kerLift_spec _ (hker2 e)
        change E₂.iota.toFun (p2 (E₂.E.V.smul c e)) = _ at h1
        change E₂.iota.toFun (p2 e) = _ at h2
        rw [h1, h2, E₂.pi.toLin.map_smul, E₂.sec.map_smul, ← qs_smul_neg, ← E₂.E.V.smul_add]
      have hp1_iota : ∀ v, p1 (E₁.iota.toFun v) = v := by
        intro v
        apply E₁.iota_inj
        have hs := E₁.kerLift_spec _ (hker1 (E₁.iota.toFun v))
        change E₁.iota.toFun (p1 (E₁.iota.toFun v)) = _ at hs
        rw [hs, E₁.pi_iota, qlin_map_zero, qs_neg_zero, E₁.E.V.add_zero]
      have hp1_sec : ∀ x, p1 (E₁.sec.toFun x) = M.V.zero := by
        intro x
        apply E₁.iota_inj
        have hs := E₁.kerLift_spec _ (hker1 (E₁.sec.toFun x))
        change E₁.iota.toFun (p1 (E₁.sec.toFun x)) = _ at hs
        rw [hs, E₁.pi_sec, E₁.E.V.add_neg, qlin_map_zero]
      have hp2_iota : ∀ v, p2 (E₂.iota.toFun v) = v := by
        intro v
        apply E₂.iota_inj
        have hs := E₂.kerLift_spec _ (hker2 (E₂.iota.toFun v))
        change E₂.iota.toFun (p2 (E₂.iota.toFun v)) = _ at hs
        rw [hs, E₂.pi_iota, qlin_map_zero, qs_neg_zero, E₂.E.V.add_zero]
      have hp2_sec : ∀ x, p2 (E₂.sec.toFun x) = M.V.zero := by
        intro x
        apply E₂.iota_inj
        have hs := E₂.kerLift_spec _ (hker2 (E₂.sec.toFun x))
        change E₂.iota.toFun (p2 (E₂.sec.toFun x)) = _ at hs
        rw [hs, E₂.pi_sec, E₂.E.V.add_neg, qlin_map_zero]
      let toFun : E₁.E.V.Carrier → E₂.E.V.Carrier := fun e =>
        E₂.E.V.add (E₂.sec.toFun (E₁.pi.toLin.toFun e))
          (E₂.iota.toFun (M.V.add (f (E₁.pi.toLin.toFun e)) (p1 e)))
      let invFun : E₂.E.V.Carrier → E₁.E.V.Carrier := fun e =>
        E₁.E.V.add (E₁.sec.toFun (E₂.pi.toLin.toFun e))
          (E₁.iota.toFun (M.V.add (M.V.neg (f (E₂.pi.toLin.toFun e))) (p2 e)))
      have hto_add : ∀ a b, toFun (E₁.E.V.add a b) = E₂.E.V.add (toFun a) (toFun b) := by
        intro a b
        dsimp only [toFun]
        rw [E₁.pi.toLin.map_add, E₂.sec.map_add, hf_add, hp1_add]
        simp only [E₂.iota.map_add]
        ac_rfl
      have hto_smul : ∀ c a, toFun (E₁.E.V.smul c a) = E₂.E.V.smul c (toFun a) := by
        intro c a
        dsimp only [toFun]
        rw [E₁.pi.toLin.map_smul, E₂.sec.map_smul, hf_smul, hp1_smul,
            ← M.V.smul_add, E₂.iota.map_smul, ← E₂.E.V.smul_add]
      have hinv_add : ∀ a b, invFun (E₂.E.V.add a b) = E₁.E.V.add (invFun a) (invFun b) := by
        intro a b
        dsimp only [invFun]
        rw [E₂.pi.toLin.map_add, E₁.sec.map_add, hf_add, qs_neg_add_distrib, hp2_add]
        simp only [E₁.iota.map_add]
        ac_rfl
      have hinv_smul : ∀ c a, invFun (E₂.E.V.smul c a) = E₁.E.V.smul c (invFun a) := by
        intro c a
        dsimp only [invFun]
        rw [E₂.pi.toLin.map_smul, E₁.sec.map_smul, hf_smul, ← qs_smul_neg, hp2_smul,
            ← M.V.smul_add, E₁.iota.map_smul, ← E₁.E.V.smul_add]
      have hleft_inv : ∀ e, invFun (toFun e) = e := by
        intro e
        dsimp only [toFun, invFun]
        have hpi : E₂.pi.toLin.toFun (E₂.E.V.add (E₂.sec.toFun (E₁.pi.toLin.toFun e))
            (E₂.iota.toFun (M.V.add (f (E₁.pi.toLin.toFun e)) (p1 e)))) = E₁.pi.toLin.toFun e := by
          rw [E₂.pi.toLin.map_add, E₂.pi_sec, E₂.pi_iota, g.V.add_zero]
        rw [hpi, hp2_add, hp2_sec, hp2_iota, M.V.zero_add, ← M.V.add_assoc,
            qs_neg_add, M.V.zero_add]
        exact (hp1_spec e).symm
      have hright_inv : ∀ e, toFun (invFun e) = e := by
        intro e
        dsimp only [toFun, invFun]
        have hpi : E₁.pi.toLin.toFun (E₁.E.V.add (E₁.sec.toFun (E₂.pi.toLin.toFun e))
            (E₁.iota.toFun (M.V.add (M.V.neg (f (E₂.pi.toLin.toFun e))) (p2 e)))) = E₂.pi.toLin.toFun e := by
          rw [E₁.pi.toLin.map_add, E₁.pi_sec, E₁.pi_iota, g.V.add_zero]
        rw [hpi, hp1_add, hp1_sec, hp1_iota, M.V.zero_add, ← M.V.add_assoc,
            M.V.add_neg, M.V.zero_add]
        exact (hp2_spec e).symm
      have hto_brk : ∀ a b, toFun (E₁.E.bracket a b) = E₂.E.bracket (toFun a) (toFun b) := by
        intro a b
        set x := E₁.pi.toLin.toFun a
        set y := E₁.pi.toLin.toFun b
        set u := p1 a
        set v := p1 b
        have ha : a = E₁.E.V.add (E₁.sec.toFun x) (E₁.iota.toFun u) := hp1_spec a
        have hb : b = E₁.E.V.add (E₁.sec.toFun y) (E₁.iota.toFun v) := hp1_spec b
        have hbr1 : E₁.E.bracket a b =
            E₁.E.V.add (E₁.sec.toFun (g.bracket x y))
              (E₁.iota.toFun (M.V.add (M.V.add (extCurvature E₁ x y) (M.act x v))
                (M.V.neg (M.act y u)))) := by
          conv_lhs => rw [ha, hb]
          rw [E₁.E.bracket_add_left, E₁.E.bracket_add_right, E₁.E.bracket_add_right,
              E₁.abelian_ker, E₁.E.V.add_zero]
          have h1 : E₁.E.bracket (E₁.sec.toFun x) (E₁.sec.toFun y) =
              E₁.E.V.add (E₁.sec.toFun (g.bracket x y)) (E₁.iota.toFun (extCurvature E₁ x y)) := by
            rw [extCurvature_spec E₁, E₁.E.V.add_comm (E₁.sec.toFun _), qs_add_sub_cancel]
          have h2 : E₁.E.bracket (E₁.sec.toFun x) (E₁.iota.toFun v) = E₁.iota.toFun (M.act x v) := by
            rw [E₁.act_compat, E₁.pi_sec]
          have h3 : E₁.E.bracket (E₁.iota.toFun u) (E₁.sec.toFun y) =
              E₁.E.V.neg (E₁.iota.toFun (M.act y u)) := by
            rw [lie_bracket_antisymm E₁.E, E₁.act_compat, E₁.pi_sec]
          rw [h1, h2, h3, E₁.iota.map_add, E₁.iota.map_add, qlin_map_neg]
          ac_rfl
        have hto_lhs : toFun (E₁.E.bracket a b) =
            E₂.E.V.add (E₂.sec.toFun (g.bracket x y))
              (E₂.iota.toFun (M.V.add (f (g.bracket x y))
                (M.V.add (M.V.add (extCurvature E₁ x y) (M.act x v))
                  (M.V.neg (M.act y u))))) := by
          dsimp only [toFun]
          rw [E₁.pi.map_bracket, hbr1, hp1_add, hp1_sec, hp1_iota, M.V.zero_add]
        have hto_rhs : E₂.E.bracket (toFun a) (toFun b) =
            E₂.E.V.add (E₂.sec.toFun (g.bracket x y))
              (E₂.iota.toFun (M.V.add (M.V.add (extCurvature E₂ x y)
                  (M.act x (M.V.add (f y) v)))
                (M.V.neg (M.act y (M.V.add (f x) u))))) := by
          dsimp only [toFun]
          rw [E₂.E.bracket_add_left, E₂.E.bracket_add_right, E₂.E.bracket_add_right,
              E₂.abelian_ker, E₂.E.V.add_zero]
          have h1 : E₂.E.bracket (E₂.sec.toFun x) (E₂.sec.toFun y) =
              E₂.E.V.add (E₂.sec.toFun (g.bracket x y)) (E₂.iota.toFun (extCurvature E₂ x y)) := by
            rw [extCurvature_spec E₂, E₂.E.V.add_comm (E₂.sec.toFun _), qs_add_sub_cancel]
          have h2 : E₂.E.bracket (E₂.sec.toFun x) (E₂.iota.toFun (M.V.add (f y) v)) =
              E₂.iota.toFun (M.act x (M.V.add (f y) v)) := by
            rw [E₂.act_compat, E₂.pi_sec]
          have h3 : E₂.E.bracket (E₂.iota.toFun (M.V.add (f x) u)) (E₂.sec.toFun y) =
              E₂.E.V.neg (E₂.iota.toFun (M.act y (M.V.add (f x) u))) := by
            rw [lie_bracket_antisymm E₂.E, E₂.act_compat, E₂.pi_sec]
          rw [h1, h2, h3, E₂.iota.map_add, E₂.iota.map_add, qlin_map_neg]
          ac_rfl
        rw [hto_lhs, hto_rhs]
        congr 2
        have hc := hcurv x y
        have hce : M.V.add (f (g.bracket x y)) (extCurvature E₁ x y) =
            M.V.add (extCurvature E₂ x y) (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x)))) := by
          have h0 := congrArg (fun z => M.V.add (M.V.add z (extCurvature E₂ x y)) (f (g.bracket x y))) hc
          have hl : M.V.add (M.V.add (M.V.add (extCurvature E₁ x y) (M.V.neg (extCurvature E₂ x y)))
              (extCurvature E₂ x y)) (f (g.bracket x y)) =
              M.V.add (f (g.bracket x y)) (extCurvature E₁ x y) := by
            rw [qs_add_sub_cancel, M.V.add_comm]
          have hr : M.V.add (M.V.add (M.V.add (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x))))
              (M.V.neg (f (g.bracket x y)))) (extCurvature E₂ x y)) (f (g.bracket x y)) =
              M.V.add (extCurvature E₂ x y) (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x)))) := by
            have hre : M.V.add (M.V.add (M.V.add (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x))))
                (M.V.neg (f (g.bracket x y)))) (extCurvature E₂ x y)) (f (g.bracket x y)) =
                M.V.add (M.V.add (extCurvature E₂ x y) (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x)))))
                  (M.V.add (f (g.bracket x y)) (M.V.neg (f (g.bracket x y)))) := by ac_rfl
            rw [hre, M.V.add_neg, M.V.add_zero]
          rw [hl, hr] at h0
          exact h0
        rw [M.act_add_right, M.act_add_right, qs_neg_add_distrib]
        have hre1 : M.V.add (f (g.bracket x y))
            (M.V.add (M.V.add (extCurvature E₁ x y) (M.act x v)) (M.V.neg (M.act y u))) =
            M.V.add (M.V.add (f (g.bracket x y)) (extCurvature E₁ x y))
              (M.V.add (M.act x v) (M.V.neg (M.act y u))) := by ac_rfl
        have hre2 : M.V.add (M.V.add (extCurvature E₂ x y) (M.V.add (M.act x (f y)) (M.act x v)))
            (M.V.add (M.V.neg (M.act y (f x))) (M.V.neg (M.act y u))) =
            M.V.add (M.V.add (extCurvature E₂ x y) (M.V.add (M.act x (f y)) (M.V.neg (M.act y (f x)))))
              (M.V.add (M.act x v) (M.V.neg (M.act y u))) := by ac_rfl
        rw [hre1, hre2, hce]
      have hinv_brk : ∀ a b, invFun (E₂.E.bracket a b) = E₁.E.bracket (invFun a) (invFun b) := by
        intro a b
        have h1 := hto_brk (invFun a) (invFun b)
        rw [hright_inv a, hright_inv b] at h1
        have h2 := congrArg invFun h1
        rw [hleft_inv] at h2
        exact h2.symm
      refine ⟨{
        toHom := { toLin := { toFun := toFun, map_add := hto_add, map_smul := hto_smul },
                   map_bracket := hto_brk }
        invHom := { toLin := { toFun := invFun, map_add := hinv_add, map_smul := hinv_smul },
                    map_bracket := hinv_brk }
        left_inv := hleft_inv
        right_inv := hright_inv
        comm_iota := fun v => by
          dsimp only [toFun]
          rw [E₁.pi_iota, qlin_map_zero, hf_zero, hp1_iota, M.V.zero_add, E₂.E.V.zero_add]
        comm_pi := fun e => by
          dsimp only [toFun]
          rw [E₂.pi.toLin.map_add, E₂.pi_sec, E₂.pi_iota, g.V.add_zero]
      }⟩

/-! ## Section 4: Part 3 — Higher skeletal Lie `n`-algebras (`n ≥ 2`) -/

private def negCochain {g : LieAlg} {M : LieMod g} {k : Nat}
    (η : CECochain g M k) : CECochain g M k where
  toFun xs := M.V.neg (η.toFun xs)
  map_add i xs x y := by rw [η.map_add, qs_neg_add_distrib]
  map_smul i xs c x := by rw [η.map_smul, qs_smul_neg]
  map_alt xs i j hij hxy := by rw [η.map_alt xs i j hij hxy, qs_neg_zero]

private def addCochain {g : LieAlg} {M : LieMod g} {k : Nat}
    (η₁ η₂ : CECochain g M k) : CECochain g M k where
  toFun xs := M.V.add (η₁.toFun xs) (η₂.toFun xs)
  map_add i xs x y := by rw [η₁.map_add, η₂.map_add]; ac_rfl
  map_smul i xs c x := by rw [η₁.map_smul, η₂.map_smul, M.V.smul_add]
  map_alt xs i j hij hxy := by
    rw [η₁.map_alt xs i j hij hxy, η₂.map_alt xs i j hij hxy, M.V.add_zero]

private theorem ceDiffFun_zero {g : LieAlg} {M : LieMod g} (k : Nat)
    (xs : Fin (k + 1) → g.V.Carrier) :
    ceDiffFun (zeroCochain g M k) xs = M.V.zero := by
  unfold ceDiffFun ceDiffAct
  have h1 : finSum M.V (k + 1) (fun i =>
      M.V.smul (signQ i.1) (M.act (xs i) ((zeroCochain g M k).toFun (finDelete i xs)))) = M.V.zero := by
    rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun i => by
      change M.V.smul _ (M.act _ M.V.zero) = M.V.zero
      rw [mod_act_zero_right, qs_smul_zero])]
    exact finSum_zero M.V (k + 1)
  have h2 : ceDiffBrk (zeroCochain g M k) xs = M.V.zero := by
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [ceDiffBrk]
      rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun j => by
        rw [finSum_congr M.V (g := fun _ => M.V.zero) (fun i => by
          by_cases h : i.1 < j.1
          · simp only [h, ↓reduceIte]
            change M.V.smul _ M.V.zero = M.V.zero
            exact qs_smul_zero M.V _
          · simp only [h, ↓reduceIte])]
        exact finSum_zero M.V (k' + 1))]
      exact finSum_zero M.V (k' + 2)
  rw [h1, h2, M.V.add_zero]

private theorem ceDiffFun_neg {g : LieAlg} {M : LieMod g} {k : Nat}
    (η : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier) :
    ceDiffFun (negCochain η) xs = M.V.neg (ceDiffFun η xs) := by
  unfold ceDiffFun ceDiffAct
  rw [qs_neg_add_distrib]
  congr 1
  · rw [← finSum_neg]
    apply finSum_congr; intro i
    change M.V.smul (signQ i.1) (M.act (xs i) (M.V.neg (η.toFun (finDelete i xs)))) = _
    rw [mod_act_neg_right, qs_smul_neg]
  · cases k with
    | zero => exact (qs_neg_zero M.V).symm
    | succ k' =>
      unfold ceDiffBrk
      dsimp only
      rw [← finSum_neg]
      apply finSum_congr; intro j
      rw [← finSum_neg]
      apply finSum_congr; intro i
      by_cases h : i.1 < j.1
      · simp only [h, ↓reduceIte]
        change M.V.smul _ (M.V.neg _) = _
        rw [qs_smul_neg]
      · simp only [h, ↓reduceIte, qs_neg_zero]

private theorem ceDiffFun_add {g : LieAlg} {M : LieMod g} {k : Nat}
    (η₁ η₂ : CECochain g M k) (xs : Fin (k + 1) → g.V.Carrier) :
    ceDiffFun (addCochain η₁ η₂) xs = M.V.add (ceDiffFun η₁ xs) (ceDiffFun η₂ xs) := by
  unfold ceDiffFun ceDiffAct
  have h1 : finSum M.V (k + 1) (fun i =>
      M.V.smul (signQ i.1) (M.act (xs i) ((addCochain η₁ η₂).toFun (finDelete i xs)))) =
      M.V.add
        (finSum M.V (k + 1) (fun i => M.V.smul (signQ i.1) (M.act (xs i) (η₁.toFun (finDelete i xs)))))
        (finSum M.V (k + 1) (fun i => M.V.smul (signQ i.1) (M.act (xs i) (η₂.toFun (finDelete i xs))))) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    change M.V.smul _ (M.act _ (M.V.add _ _)) = _
    rw [M.act_add_right, M.V.smul_add]
  have h2 : ceDiffBrk (addCochain η₁ η₂) xs =
      M.V.add (ceDiffBrk η₁ xs) (ceDiffBrk η₂ xs) := by
    cases k with
    | zero => exact (M.V.add_zero M.V.zero).symm
    | succ k' =>
      unfold ceDiffBrk
      dsimp only
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [← finSum_add]
      apply finSum_congr; intro i
      by_cases h : i.1 < j.1
      · simp only [h, ↓reduceIte]
        change M.V.smul _ (M.V.add _ _) = _
        rw [M.V.smul_add]
      · simp only [h, ↓reduceIte, M.V.add_zero]
  rw [h1, h2]
  ac_rfl

private theorem part3_higher_lie_n :
    ∀ (g : LieAlg) (M : LieMod g) (n : Nat), n ≥ 2 →
      (∀ L : SkeletalLieNAlg g M n, Nonempty (LieNAlgIso L L)) ∧
      (∀ L₁ L₂ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) → Nonempty (LieNAlgIso L₂ L₁)) ∧
      (∀ L₁ L₂ L₃ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) → Nonempty (LieNAlgIso L₂ L₃) → Nonempty (LieNAlgIso L₁ L₃)) ∧
      (∀ ω : CECochain g M (n + 1), IsCECocycle ω →
        ∃ L : SkeletalLieNAlg g M n, L.bracket = ω) ∧
      (∀ L₁ L₂ : SkeletalLieNAlg g M n,
        Nonempty (LieNAlgIso L₁ L₂) ↔ Cohomologous L₁.bracket L₂.bracket) := by
  intro g M n _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L
    exact ⟨{ homotopy := zeroCochain g M n
             compat := fun xs => by rw [M.V.add_neg, ceDiffFun_zero] }⟩
  · rintro L₁ L₂ ⟨φ⟩
    refine ⟨{ homotopy := negCochain φ.homotopy, compat := ?_ }⟩
    intro xs
    rw [ceDiffFun_neg, ← φ.compat xs, qs_neg_add_distrib, qs_neg_neg, M.V.add_comm]
  · rintro L₁ L₂ L₃ ⟨φ⟩ ⟨ψ⟩
    refine ⟨{ homotopy := addCochain φ.homotopy ψ.homotopy, compat := ?_ }⟩
    intro xs
    rw [ceDiffFun_add, ← φ.compat xs, ← ψ.compat xs]
    have hre : M.V.add (M.V.add (L₁.bracket.toFun xs) (M.V.neg (L₂.bracket.toFun xs)))
        (M.V.add (L₂.bracket.toFun xs) (M.V.neg (L₃.bracket.toFun xs))) =
        M.V.add (M.V.add (L₁.bracket.toFun xs) (M.V.neg (L₃.bracket.toFun xs)))
          (M.V.add (L₂.bracket.toFun xs) (M.V.neg (L₂.bracket.toFun xs))) := by ac_rfl
    rw [hre, M.V.add_neg, M.V.add_zero]
  · intro ω hω
    exact ⟨{ bracket := ω, jacobi := hω }, rfl⟩
  · intro L₁ L₂
    constructor
    · rintro ⟨φ⟩; exact ⟨φ.homotopy, φ.compat⟩
    · rintro ⟨η, hη⟩; exact ⟨{ homotopy := η, compat := hη }⟩

/-! ## Section 5: Part 4 — Crossed module 2-fold extensions (`H³_CE(g, M)`) -/

private theorem cmGamma_del {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V)
    (hr : ∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r.toFun e) = e)
    (a b : g.V.Carrier) :
    C.del.toLin.toFun
      (r.toFun (C.E.V.add (C.E.bracket (C.sec.toFun a) (C.sec.toFun b))
        (C.E.V.neg (C.sec.toFun (g.bracket a b))))) =
      C.E.V.add (C.E.bracket (C.sec.toFun a) (C.sec.toFun b))
        (C.E.V.neg (C.sec.toFun (g.bracket a b))) := by
  apply hr
  rw [C.pi.toLin.map_add, qlin_map_neg, C.pi.map_bracket, C.pi_sec, C.pi_sec, C.pi_sec, g.V.add_neg]

private theorem cmTripleInH_ker {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V)
    (hr : ∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r.toFun e) = e)
    (x y z : g.V.Carrier) :
    C.del.toLin.toFun (cmTripleInH C r x y z) = C.E.V.zero := by
  unfold cmTripleInH
  dsimp only
  simp only [C.del.toLin.map_add, qlin_map_neg, C.equivar, cmGamma_del C r hr]
  simp only [C.E.bracket_add_right, lie_bracket_neg_right, qs_neg_add_distrib, qs_neg_neg]
  have hJ1 := C.E.jacobi (C.sec.toFun x) (C.sec.toFun y) (C.sec.toFun z)
  have hJ2 : C.sec.toFun (g.V.add (g.V.add (g.bracket x (g.bracket y z))
      (g.bracket y (g.bracket z x))) (g.bracket z (g.bracket x y))) = C.E.V.zero := by
    rw [g.jacobi, qlin_map_zero]
  rw [C.sec.map_add, C.sec.map_add] at hJ2
  have ha1 : C.E.V.neg (C.E.bracket (C.sec.toFun y) (C.E.bracket (C.sec.toFun x) (C.sec.toFun z))) =
      C.E.bracket (C.sec.toFun y) (C.E.bracket (C.sec.toFun z) (C.sec.toFun x)) := by
    rw [lie_bracket_antisymm C.E (C.sec.toFun x) (C.sec.toFun z), lie_bracket_neg_right, qs_neg_neg]
  have ha2 : C.E.V.neg (C.E.bracket (C.sec.toFun (g.bracket x y)) (C.sec.toFun z)) =
      C.E.bracket (C.sec.toFun z) (C.sec.toFun (g.bracket x y)) := by
    rw [lie_bracket_antisymm C.E (C.sec.toFun (g.bracket x y)) (C.sec.toFun z), qs_neg_neg]
  have ha3 : C.E.bracket (C.sec.toFun (g.bracket x z)) (C.sec.toFun y) =
      C.E.V.neg (C.E.bracket (C.sec.toFun y) (C.sec.toFun (g.bracket x z))) :=
    lie_bracket_antisymm C.E _ _
  have ha4 : C.E.V.neg (C.E.bracket (C.sec.toFun (g.bracket y z)) (C.sec.toFun x)) =
      C.E.bracket (C.sec.toFun x) (C.sec.toFun (g.bracket y z)) := by
    rw [lie_bracket_antisymm C.E (C.sec.toFun (g.bracket y z)) (C.sec.toFun x), qs_neg_neg]
  have hb1 : C.sec.toFun (g.bracket (g.bracket x y) z) =
      C.E.V.neg (C.sec.toFun (g.bracket z (g.bracket x y))) := by
    rw [lie_bracket_antisymm g (g.bracket x y) z, qlin_map_neg]
  have hb2 : C.E.V.neg (C.sec.toFun (g.bracket (g.bracket x z) y)) =
      C.E.V.neg (C.sec.toFun (g.bracket y (g.bracket z x))) := by
    rw [lie_bracket_antisymm g x z, lie_bracket_neg_left, lie_bracket_antisymm g (g.bracket z x) y,
        qs_neg_neg]
  have hb3 : C.sec.toFun (g.bracket (g.bracket y z) x) =
      C.E.V.neg (C.sec.toFun (g.bracket x (g.bracket y z))) := by
    rw [lie_bracket_antisymm g (g.bracket y z) x, qlin_map_neg]
  rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3]
  have hre :
      C.E.V.add
        (C.E.V.add
          (C.E.V.add
            (C.E.V.add (C.E.bracket (C.sec.toFun x) (C.E.bracket (C.sec.toFun y) (C.sec.toFun z)))
              (C.E.V.neg (C.E.bracket (C.sec.toFun x) (C.sec.toFun (g.bracket y z)))))
            (C.E.V.add (C.E.bracket (C.sec.toFun y) (C.E.bracket (C.sec.toFun z) (C.sec.toFun x)))
              (C.E.bracket (C.sec.toFun y) (C.sec.toFun (g.bracket x z)))))
          (C.E.V.add (C.E.bracket (C.sec.toFun z) (C.E.bracket (C.sec.toFun x) (C.sec.toFun y)))
            (C.E.V.neg (C.E.bracket (C.sec.toFun z) (C.sec.toFun (g.bracket x y))))))
        (C.E.V.add
          (C.E.V.add
            (C.E.V.add (C.E.bracket (C.sec.toFun z) (C.sec.toFun (g.bracket x y)))
              (C.E.V.neg (C.sec.toFun (g.bracket z (g.bracket x y)))))
            (C.E.V.add (C.E.V.neg (C.E.bracket (C.sec.toFun y) (C.sec.toFun (g.bracket x z))))
              (C.E.V.neg (C.sec.toFun (g.bracket y (g.bracket z x))))))
          (C.E.V.add (C.E.bracket (C.sec.toFun x) (C.sec.toFun (g.bracket y z)))
            (C.E.V.neg (C.sec.toFun (g.bracket x (g.bracket y z)))))) =
      C.E.V.add
        (C.E.V.add
          (C.E.V.add (C.E.bracket (C.sec.toFun x) (C.E.bracket (C.sec.toFun y) (C.sec.toFun z)))
            (C.E.bracket (C.sec.toFun y) (C.E.bracket (C.sec.toFun z) (C.sec.toFun x))))
          (C.E.bracket (C.sec.toFun z) (C.E.bracket (C.sec.toFun x) (C.sec.toFun y))))
        (C.E.V.add
          (C.E.V.neg
            (C.E.V.add
              (C.E.V.add (C.sec.toFun (g.bracket x (g.bracket y z)))
                (C.sec.toFun (g.bracket y (g.bracket z x))))
              (C.sec.toFun (g.bracket z (g.bracket x y)))))
          (C.E.V.add
            (C.E.V.add (C.E.bracket (C.sec.toFun x) (C.sec.toFun (g.bracket y z)))
              (C.E.V.neg (C.E.bracket (C.sec.toFun x) (C.sec.toFun (g.bracket y z)))))
            (C.E.V.add
              (C.E.V.add (C.E.bracket (C.sec.toFun y) (C.sec.toFun (g.bracket x z)))
                (C.E.V.neg (C.E.bracket (C.sec.toFun y) (C.sec.toFun (g.bracket x z)))))
              (C.E.V.add (C.E.bracket (C.sec.toFun z) (C.sec.toFun (g.bracket x y)))
                (C.E.V.neg (C.E.bracket (C.sec.toFun z) (C.sec.toFun (g.bracket x y)))))))) := by
    simp only [qs_neg_add_distrib]
    ac_rfl
  rw [hre, hJ1, hJ2, qs_neg_zero, C.E.V.add_neg, C.E.V.add_neg, C.E.V.add_neg,
      C.E.V.add_zero, C.E.V.add_zero, C.E.V.add_zero, C.E.V.add_zero]

private theorem cm_act_neg_right {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (e : C.E.V.Carrier) (h : C.H.V.Carrier) :
    C.act e (C.H.V.neg h) = C.H.V.neg (C.act e h) := by
  rw [← qs_neg_one_smul C.H.V, C.act_smul_right, qs_neg_one_smul C.H.V]

private theorem cm_act_zero_right {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (e : C.E.V.Carrier) :
    C.act e C.H.V.zero = C.H.V.zero := by
  have h := C.act_smul_right e 0 C.H.V.zero
  rw [qs_zero_smul, qs_zero_smul] at h; exact h

private def cmGamma {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a b : g.V.Carrier) : C.H.V.Carrier :=
  r.toFun (C.E.V.add (C.E.bracket (C.sec.toFun a) (C.sec.toFun b))
    (C.E.V.neg (C.sec.toFun (g.bracket a b))))

private theorem cmGamma_add_left {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a₁ a₂ b : g.V.Carrier) :
    cmGamma C r (g.V.add a₁ a₂) b = C.H.V.add (cmGamma C r a₁ b) (cmGamma C r a₂ b) := by
  unfold cmGamma
  rw [C.sec.map_add, C.E.bracket_add_left, g.bracket_add_left, C.sec.map_add,
      qs_neg_add_distrib, ← r.map_add]
  congr 1; ac_rfl

private theorem cmGamma_add_right {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a b₁ b₂ : g.V.Carrier) :
    cmGamma C r a (g.V.add b₁ b₂) = C.H.V.add (cmGamma C r a b₁) (cmGamma C r a b₂) := by
  unfold cmGamma
  rw [C.sec.map_add, C.E.bracket_add_right, g.bracket_add_right, C.sec.map_add,
      qs_neg_add_distrib, ← r.map_add]
  congr 1; ac_rfl

private theorem cmGamma_smul_left {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (c : ℚ) (a b : g.V.Carrier) :
    cmGamma C r (g.V.smul c a) b = C.H.V.smul c (cmGamma C r a b) := by
  unfold cmGamma
  rw [C.sec.map_smul, C.E.bracket_smul_left, g.bracket_smul_left, C.sec.map_smul,
      ← qs_smul_neg, ← C.E.V.smul_add, r.map_smul]

private theorem cmGamma_smul_right {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (c : ℚ) (a b : g.V.Carrier) :
    cmGamma C r a (g.V.smul c b) = C.H.V.smul c (cmGamma C r a b) := by
  unfold cmGamma
  rw [C.sec.map_smul, lie_bracket_smul_right, lie_bracket_smul_right, C.sec.map_smul,
      ← qs_smul_neg, ← C.E.V.smul_add, r.map_smul]

private theorem cmGamma_self {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a : g.V.Carrier) :
    cmGamma C r a a = C.H.V.zero := by
  unfold cmGamma
  rw [C.E.bracket_self, g.bracket_self, qlin_map_zero, qs_neg_zero, C.E.V.add_zero, qlin_map_zero]

private theorem cmGamma_antisymm {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a b : g.V.Carrier) :
    cmGamma C r a b = C.H.V.neg (cmGamma C r b a) := by
  have h0 := cmGamma_self C r (g.V.add a b)
  rw [cmGamma_add_left, cmGamma_add_right, cmGamma_add_right,
      cmGamma_self, cmGamma_self, C.H.V.zero_add, C.H.V.add_zero, C.H.V.add_comm] at h0
  exact qs_neg_eq_of_add_eq_zero C.H.V h0

private theorem cmGamma_zero_left {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (b : g.V.Carrier) :
    cmGamma C r g.V.zero b = C.H.V.zero := by
  have h := cmGamma_smul_left C r 0 g.V.zero b
  rw [qs_zero_smul, qs_zero_smul] at h; exact h

private theorem cmGamma_neg_left {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (r : QLin C.E.V C.H.V) (a b : g.V.Carrier) :
    cmGamma C r (g.V.neg a) b = C.H.V.neg (cmGamma C r a b) := by
  rw [← qs_neg_one_smul g.V, cmGamma_smul_left, qs_neg_one_smul C.H.V]

private def cmCochain {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) : CECochain g M 3 where
  toFun xs :=
    C.kerLift (cmTripleInH C C.lift (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩))
      (cmTripleInH_ker C C.lift C.del_lift _ _ _)
  map_add i xs a b := by
    apply C.iota_inj
    rw [C.iota.map_add, C.kerLift_spec, C.kerLift_spec, C.kerLift_spec]
    have hcm : ∀ x y z, cmTripleInH C C.lift x y z =
        C.H.V.add
          (C.H.V.add
            (C.H.V.add (C.act (C.sec.toFun x) (cmGamma C C.lift y z))
              (C.H.V.neg (C.act (C.sec.toFun y) (cmGamma C C.lift x z))))
            (C.act (C.sec.toFun z) (cmGamma C C.lift x y)))
          (C.H.V.add
            (C.H.V.add (C.H.V.neg (cmGamma C C.lift (g.bracket x y) z))
              (cmGamma C C.lift (g.bracket x z) y))
            (C.H.V.neg (cmGamma C C.lift (g.bracket y z) x))) := fun _ _ _ => rfl
    match i with
    | ⟨0, _⟩ =>
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simp only [finUpdate, h1, h2, ↓reduceIte, hcm]
      rw [C.sec.map_add, C.act_add_left, cmGamma_add_left, cmGamma_add_left,
          C.act_add_right, C.act_add_right, g.bracket_add_left, g.bracket_add_left,
          cmGamma_add_left, cmGamma_add_left, cmGamma_add_right]
      simp only [qs_neg_add_distrib]
      ac_rfl
    | ⟨1, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, h0, h2, ↓reduceIte, hcm]
      rw [C.sec.map_add, C.act_add_left, cmGamma_add_left, cmGamma_add_right,
          C.act_add_right, C.act_add_right, g.bracket_add_right, g.bracket_add_left,
          cmGamma_add_left, cmGamma_add_right, cmGamma_add_left]
      simp only [qs_neg_add_distrib]
      ac_rfl
    | ⟨2, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      simp only [finUpdate, h0, h1, ↓reduceIte, hcm]
      rw [C.sec.map_add, C.act_add_left, cmGamma_add_right, cmGamma_add_right,
          C.act_add_right, C.act_add_right, g.bracket_add_right, g.bracket_add_right,
          cmGamma_add_right, cmGamma_add_left, cmGamma_add_left]
      simp only [qs_neg_add_distrib]
      ac_rfl
  map_smul i xs c a := by
    apply C.iota_inj
    rw [C.iota.map_smul, C.kerLift_spec, C.kerLift_spec]
    have hcm : ∀ x y z, cmTripleInH C C.lift x y z =
        C.H.V.add
          (C.H.V.add
            (C.H.V.add (C.act (C.sec.toFun x) (cmGamma C C.lift y z))
              (C.H.V.neg (C.act (C.sec.toFun y) (cmGamma C C.lift x z))))
            (C.act (C.sec.toFun z) (cmGamma C C.lift x y)))
          (C.H.V.add
            (C.H.V.add (C.H.V.neg (cmGamma C C.lift (g.bracket x y) z))
              (cmGamma C C.lift (g.bracket x z) y))
            (C.H.V.neg (cmGamma C C.lift (g.bracket y z) x))) := fun _ _ _ => rfl
    match i with
    | ⟨0, _⟩ =>
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simp only [finUpdate, h1, h2, ↓reduceIte, hcm]
      rw [C.sec.map_smul, C.act_smul_left, cmGamma_smul_left, cmGamma_smul_left,
          C.act_smul_right, C.act_smul_right, g.bracket_smul_left, g.bracket_smul_left,
          cmGamma_smul_left, cmGamma_smul_left, cmGamma_smul_right]
      simp only [← qs_smul_neg, ← C.H.V.smul_add]
    | ⟨1, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, h0, h2, ↓reduceIte, hcm]
      rw [C.sec.map_smul, C.act_smul_left, cmGamma_smul_left, cmGamma_smul_right,
          C.act_smul_right, C.act_smul_right, lie_bracket_smul_right, g.bracket_smul_left,
          cmGamma_smul_left, cmGamma_smul_right, cmGamma_smul_left]
      simp only [← qs_smul_neg, ← C.H.V.smul_add]
    | ⟨2, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      simp only [finUpdate, h0, h1, ↓reduceIte, hcm]
      rw [C.sec.map_smul, C.act_smul_left, cmGamma_smul_right, cmGamma_smul_right,
          C.act_smul_right, C.act_smul_right, lie_bracket_smul_right, lie_bracket_smul_right,
          cmGamma_smul_right, cmGamma_smul_left, cmGamma_smul_left]
      simp only [← qs_smul_neg, ← C.H.V.smul_add]
  map_alt xs i j hij hxy := by
    apply C.iota_inj
    rw [qlin_map_zero, C.kerLift_spec]
    have hcases : xs ⟨0, by decide⟩ = xs ⟨1, by decide⟩ ∨
        xs ⟨0, by decide⟩ = xs ⟨2, by decide⟩ ∨
        xs ⟨1, by decide⟩ = xs ⟨2, by decide⟩ := by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl hxy
      | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inl hxy)
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inl hxy.symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inr hxy)
      | ⟨2, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl hxy.symm)
      | ⟨2, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr hxy.symm)
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    unfold cmTripleInH
    rcases hcases with h01 | h02 | h12
    · rw [h01]
      change C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))
            (C.H.V.neg (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))))
          (C.act (C.sec.toFun _) (cmGamma C C.lift _ _)))
        (C.H.V.add
          (C.H.V.add (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))
            (cmGamma C C.lift (g.bracket _ _) _))
          (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))) = C.H.V.zero
      rw [C.H.V.add_neg, C.H.V.zero_add, cmGamma_self, cm_act_zero_right, C.H.V.zero_add,
          g.bracket_self, cmGamma_zero_left, qs_neg_zero, C.H.V.zero_add, C.H.V.add_neg]
    · rw [h02]
      change C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))
            (C.H.V.neg (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))))
          (C.act (C.sec.toFun _) (cmGamma C C.lift _ _)))
        (C.H.V.add
          (C.H.V.add (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))
            (cmGamma C C.lift (g.bracket _ _) _))
          (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))) = C.H.V.zero
      rw [cmGamma_self, cm_act_zero_right, qs_neg_zero, C.H.V.add_zero,
          g.bracket_self, cmGamma_zero_left, C.H.V.add_zero]
      rw [cmGamma_antisymm C C.lift (xs ⟨2, by decide⟩) (xs ⟨1, by decide⟩),
          cm_act_neg_right, C.H.V.add_neg, C.H.V.zero_add]
      rw [lie_bracket_antisymm g (xs ⟨2, by decide⟩) (xs ⟨1, by decide⟩),
          cmGamma_neg_left, qs_neg_neg, C.H.V.add_neg]
    · rw [h12]
      change C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))
            (C.H.V.neg (C.act (C.sec.toFun _) (cmGamma C C.lift _ _))))
          (C.act (C.sec.toFun _) (cmGamma C C.lift _ _)))
        (C.H.V.add
          (C.H.V.add (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))
            (cmGamma C C.lift (g.bracket _ _) _))
          (C.H.V.neg (cmGamma C C.lift (g.bracket _ _) _))) = C.H.V.zero
      rw [cmGamma_self, cm_act_zero_right, C.H.V.zero_add, qs_neg_add, C.H.V.zero_add,
          g.bracket_self, cmGamma_zero_left, qs_neg_zero, C.H.V.add_zero, qs_neg_add]

private theorem ceDiffFun_deg3 {g : LieAlg} {M : LieMod g}
    (ω : CECochain g M 3) (a b c d : g.V.Carrier) :
    ceDiffFun ω (vec4 a b c d) =
      M.V.add
        (M.V.add
          (M.V.add
            (M.V.add (M.act a (ω.toFun (vec3 b c d))) (M.V.neg (M.act b (ω.toFun (vec3 a c d)))))
            (M.act c (ω.toFun (vec3 a b d))))
          (M.V.neg (M.act d (ω.toFun (vec3 a b c)))))
        (M.V.add
          (M.V.add
            (M.V.neg (ω.toFun (vec3 (g.bracket a b) c d)))
            (M.V.add (ω.toFun (vec3 (g.bracket a c) b d))
              (M.V.neg (ω.toFun (vec3 (g.bracket b c) a d)))))
          (M.V.add
            (M.V.add (M.V.neg (ω.toFun (vec3 (g.bracket a d) b c)))
              (ω.toFun (vec3 (g.bracket b d) a c)))
            (M.V.neg (ω.toFun (vec3 (g.bracket c d) a b))))) := by
  unfold ceDiffFun ceDiffAct ceDiffBrk
  simp only [finSum, M.V.zero_add]
  have hs0 : signQ 0 = 1 := rfl
  have hs1 : signQ 1 = -1 := rfl
  have hs2 : signQ 2 = 1 := rfl
  have hs3 : signQ 3 = -1 := rfl
  have hs13 : signQ (1 + 3) = 1 := rfl
  have hs23 : signQ (2 + 3) = -1 := rfl
  have hv0 : vec4 a b c d ⟨0, by decide⟩ = a := rfl
  have hv1 : vec4 a b c d ⟨1, by decide⟩ = b := rfl
  have hv2 : vec4 a b c d ⟨2, by decide⟩ = c := rfl
  have hv3 : vec4 a b c d ⟨3, by decide⟩ = d := rfl
  have hc01 : finCons (g.bracket (vec4 a b c d ⟨0, by decide⟩) (vec4 a b c d ⟨1, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨1, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket a b) c d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hc02 : finCons (g.bracket (vec4 a b c d ⟨0, by decide⟩) (vec4 a b c d ⟨2, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨2, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket a c) b d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hc12 : finCons (g.bracket (vec4 a b c d ⟨1, by decide⟩) (vec4 a b c d ⟨2, by decide⟩))
      (finDelete ⟨1, by decide⟩ (finDelete ⟨2, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket b c) a d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hc03 : finCons (g.bracket (vec4 a b c d ⟨0, by decide⟩) (vec4 a b c d ⟨3, by decide⟩))
      (finDelete ⟨0, by decide⟩ (finDelete ⟨3, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket a d) b c := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hc13 : finCons (g.bracket (vec4 a b c d ⟨1, by decide⟩) (vec4 a b c d ⟨3, by decide⟩))
      (finDelete ⟨1, by decide⟩ (finDelete ⟨3, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket b d) a c := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hc23 : finCons (g.bracket (vec4 a b c d ⟨2, by decide⟩) (vec4 a b c d ⟨3, by decide⟩))
      (finDelete ⟨2, by decide⟩ (finDelete ⟨3, by decide⟩ (vec4 a b c d))) =
      vec3 (g.bracket c d) a b := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hd0 : finDelete (⟨0, by decide⟩ : Fin 4) (vec4 a b c d) = vec3 b c d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hd1 : finDelete (⟨1, by decide⟩ : Fin 4) (vec4 a b c d) = vec3 a c d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hd2 : finDelete (⟨2, by decide⟩ : Fin 4) (vec4 a b c d) = vec3 a b d := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hd3 : finDelete (⟨3, by decide⟩ : Fin 4) (vec4 a b c d) = vec3 a b c := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  have hlt00 : ¬((0 : Nat) < 0) := by decide
  have hlt10 : ¬((1 : Nat) < 0) := by decide
  have hlt20 : ¬((2 : Nat) < 0) := by decide
  have hlt11 : ¬((1 : Nat) < 1) := by decide
  have hlt21 : ¬((2 : Nat) < 1) := by decide
  have hlt22 : ¬((2 : Nat) < 2) := by decide
  have hlt01 : (0 : Nat) < 1 := by decide
  have hlt02 : (0 : Nat) < 2 := by decide
  have hlt12 : (1 : Nat) < 2 := by decide
  have hlt03 : (0 : Nat) < 3 := by decide
  have hlt13 : (1 : Nat) < 3 := by decide
  have hlt23 : (2 : Nat) < 3 := by decide
  simp only [hlt00, hlt10, hlt20, hlt11, hlt21, hlt22,
             hlt01, hlt02, hlt12, hlt03, hlt13, hlt23, ↓reduceIte, M.V.zero_add, M.V.add_zero]
  rw [hc01, hc02, hc12, hc03, hc13, hc23, hd0, hd1, hd2, hd3, hv0, hv1, hv2, hv3]
  rw [hs0, hs1, hs2, hs3, hs13, hs23]
  simp only [M.V.one_smul, qs_neg_one_smul]

private theorem cm_act_comm_gamma {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) (u v p q : g.V.Carrier) :
    C.H.V.add
      (C.act (C.sec.toFun u) (C.act (C.sec.toFun v) (cmGamma C C.lift p q)))
      (C.H.V.neg (C.act (C.sec.toFun v) (C.act (C.sec.toFun u) (cmGamma C C.lift p q)))) =
    C.H.V.add
      (C.H.bracket (cmGamma C C.lift u v) (cmGamma C C.lift p q))
      (C.act (C.sec.toFun (g.bracket u v)) (cmGamma C C.lift p q)) := by
  rw [← C.act_bracket]
  have h1 : C.E.bracket (C.sec.toFun u) (C.sec.toFun v) =
      C.E.V.add (C.del.toLin.toFun (cmGamma C C.lift u v)) (C.sec.toFun (g.bracket u v)) := by
    unfold cmGamma
    rw [cmGamma_del C C.lift C.del_lift, qs_add_sub_cancel]
  rw [h1, C.act_add_left, C.peiffer]

private theorem cmCochain_cocycle {g : LieAlg} {M : LieMod g}
    (C : CrossedModuleExt g M) : IsCECocycle (cmCochain C) := by
  intro xs
  rw [fin4_eq_vec4 xs]
  set a := xs ⟨0, by decide⟩
  set b := xs ⟨1, by decide⟩
  set c := xs ⟨2, by decide⟩
  set d := xs ⟨3, by decide⟩
  rw [ceDiffFun_deg3]
  apply C.iota_inj
  rw [qlin_map_zero]
  simp only [C.iota.map_add, qlin_map_neg]
  have hiota_act : ∀ x y z w : g.V.Carrier,
      C.iota.toFun (M.act x ((cmCochain C).toFun (vec3 y z w))) =
      C.act (C.sec.toFun x) (cmTripleInH C C.lift y z w) := by
    intro x y z w
    have h1 := C.act_compat (C.sec.toFun x) ((cmCochain C).toFun (vec3 y z w))
    rw [C.pi_sec] at h1
    rw [← h1]
    change C.act (C.sec.toFun x) (C.iota.toFun (C.kerLift (cmTripleInH C C.lift y z w) _)) = _
    congr 1
    exact C.kerLift_spec _ _
  have hiota_val : ∀ x y z : g.V.Carrier,
      C.iota.toFun ((cmCochain C).toFun (vec3 x y z)) = cmTripleInH C C.lift x y z := by
    intro x y z
    exact C.kerLift_spec _ _
  rw [hiota_act a b c d, hiota_act b a c d, hiota_act c a b d, hiota_act d a b c,
      hiota_val (g.bracket a b) c d, hiota_val (g.bracket a c) b d, hiota_val (g.bracket b c) a d,
      hiota_val (g.bracket a d) b c, hiota_val (g.bracket b d) a c, hiota_val (g.bracket c d) a b]
  let γ := cmGamma C C.lift
  let sa := C.sec.toFun a
  let sb := C.sec.toFun b
  let sc := C.sec.toFun c
  let sd := C.sec.toFun d
  let sab := C.sec.toFun (g.bracket a b)
  let sac := C.sec.toFun (g.bracket a c)
  let sbc := C.sec.toFun (g.bracket b c)
  let sad := C.sec.toFun (g.bracket a d)
  let sbd := C.sec.toFun (g.bracket b d)
  let scd := C.sec.toFun (g.bracket c d)
  change C.H.V.add
      (C.H.V.add
        (C.H.V.add
          (C.H.V.add
            (C.act sa (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sb (γ c d)) (C.H.V.neg (C.act sc (γ b d)))) (C.act sd (γ b c)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket b c) d)) (γ (g.bracket b d) c)) (C.H.V.neg (γ (g.bracket c d) b)))))
            (C.H.V.neg (C.act sb (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sa (γ c d)) (C.H.V.neg (C.act sc (γ a d)))) (C.act sd (γ a c)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket a c) d)) (γ (g.bracket a d) c)) (C.H.V.neg (γ (g.bracket c d) a)))))))
          (C.act sc (C.H.V.add
            (C.H.V.add (C.H.V.add (C.act sa (γ b d)) (C.H.V.neg (C.act sb (γ a d)))) (C.act sd (γ a b)))
            (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket a b) d)) (γ (g.bracket a d) b)) (C.H.V.neg (γ (g.bracket b d) a))))))
        (C.H.V.neg (C.act sd (C.H.V.add
          (C.H.V.add (C.H.V.add (C.act sa (γ b c)) (C.H.V.neg (C.act sb (γ a c)))) (C.act sc (γ a b)))
          (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket a b) c)) (γ (g.bracket a c) b)) (C.H.V.neg (γ (g.bracket b c) a)))))))
      (C.H.V.add
        (C.H.V.add
          (C.H.V.neg (C.H.V.add
            (C.H.V.add (C.H.V.add (C.act sab (γ c d)) (C.H.V.neg (C.act sc (γ (g.bracket a b) d)))) (C.act sd (γ (g.bracket a b) c)))
            (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a b) c) d)) (γ (g.bracket (g.bracket a b) d) c)) (C.H.V.neg (γ (g.bracket c d) (g.bracket a b))))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sac (γ b d)) (C.H.V.neg (C.act sb (γ (g.bracket a c) d)))) (C.act sd (γ (g.bracket a c) b)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a c) b) d)) (γ (g.bracket (g.bracket a c) d) b)) (C.H.V.neg (γ (g.bracket b d) (g.bracket a c)))))
            (C.H.V.neg (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sbc (γ a d)) (C.H.V.neg (C.act sa (γ (g.bracket b c) d)))) (C.act sd (γ (g.bracket b c) a)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b c) a) d)) (γ (g.bracket (g.bracket b c) d) a)) (C.H.V.neg (γ (g.bracket a d) (g.bracket b c))))))))
        (C.H.V.add
          (C.H.V.add
            (C.H.V.neg (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sad (γ b c)) (C.H.V.neg (C.act sb (γ (g.bracket a d) c)))) (C.act sc (γ (g.bracket a d) b)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a d) b) c)) (γ (g.bracket (g.bracket a d) c) b)) (C.H.V.neg (γ (g.bracket b c) (g.bracket a d))))))
            (C.H.V.add
              (C.H.V.add (C.H.V.add (C.act sbd (γ a c)) (C.H.V.neg (C.act sa (γ (g.bracket b d) c)))) (C.act sc (γ (g.bracket b d) a)))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b d) a) c)) (γ (g.bracket (g.bracket b d) c) a)) (C.H.V.neg (γ (g.bracket a c) (g.bracket b d))))))
          (C.H.V.neg (C.H.V.add
            (C.H.V.add (C.H.V.add (C.act scd (γ a b)) (C.H.V.neg (C.act sa (γ (g.bracket c d) b)))) (C.act sb (γ (g.bracket c d) a)))
            (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket c d) a) b)) (γ (g.bracket (g.bracket c d) b) a)) (C.H.V.neg (γ (g.bracket a b) (g.bracket c d))))))))
      = C.H.V.zero
  simp only [C.act_add_right, cm_act_neg_right, qs_neg_add_distrib, qs_neg_neg]
  have hG1 :
      C.H.V.add
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add (C.act sa (C.act sb (γ c d))) (C.H.V.neg (C.act sb (C.act sa (γ c d)))))
            (C.H.V.neg (C.act sab (γ c d))))
          (C.H.V.add
            (C.H.V.add (C.act sc (C.act sd (γ a b))) (C.H.V.neg (C.act sd (C.act sc (γ a b)))))
            (C.H.V.neg (C.act scd (γ a b)))))
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.act sc (C.act sa (γ b d))) (C.H.V.neg (C.act sa (C.act sc (γ b d)))))
              (C.act sac (γ b d)))
            (C.H.V.add
              (C.H.V.add (C.act sd (C.act sb (γ a c))) (C.H.V.neg (C.act sb (C.act sd (γ a c)))))
              (C.act sbd (γ a c))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.act sa (C.act sd (γ b c))) (C.H.V.neg (C.act sd (C.act sa (γ b c)))))
              (C.H.V.neg (C.act sad (γ b c))))
            (C.H.V.add
              (C.H.V.add (C.act sb (C.act sc (γ a d))) (C.H.V.neg (C.act sc (C.act sb (γ a d)))))
              (C.H.V.neg (C.act sbc (γ a d)))))) = C.H.V.zero := by
    have hp1 : C.H.V.add (C.H.V.add (C.act sa (C.act sb (γ c d))) (C.H.V.neg (C.act sb (C.act sa (γ c d)))))
        (C.H.V.neg (C.act sab (γ c d))) = C.H.bracket (γ a b) (γ c d) := by
      rw [cm_act_comm_gamma C a b c d, qs_add_cancel_mid]
    have hp2 : C.H.V.add (C.H.V.add (C.act sc (C.act sd (γ a b))) (C.H.V.neg (C.act sd (C.act sc (γ a b)))))
        (C.H.V.neg (C.act scd (γ a b))) = C.H.bracket (γ c d) (γ a b) := by
      rw [cm_act_comm_gamma C c d a b, qs_add_cancel_mid]
    have hp3 : C.H.V.add (C.H.V.add (C.act sc (C.act sa (γ b d))) (C.H.V.neg (C.act sa (C.act sc (γ b d)))))
        (C.act sac (γ b d)) = C.H.bracket (γ c a) (γ b d) := by
      rw [cm_act_comm_gamma C c a b d]
      have hs : C.act (C.sec.toFun (g.bracket c a)) (γ b d) = C.H.V.neg (C.act sac (γ b d)) := by
        rw [lie_bracket_antisymm g c a, qlin_map_neg, ← qs_neg_one_smul C.E.V, C.act_smul_left,
            qs_neg_one_smul C.H.V]
      rw [hs, C.H.V.add_assoc, qs_neg_add, C.H.V.add_zero]
    have hp4 : C.H.V.add (C.H.V.add (C.act sd (C.act sb (γ a c))) (C.H.V.neg (C.act sb (C.act sd (γ a c)))))
        (C.act sbd (γ a c)) = C.H.bracket (γ d b) (γ a c) := by
      rw [cm_act_comm_gamma C d b a c]
      have hs : C.act (C.sec.toFun (g.bracket d b)) (γ a c) = C.H.V.neg (C.act sbd (γ a c)) := by
        rw [lie_bracket_antisymm g d b, qlin_map_neg, ← qs_neg_one_smul C.E.V, C.act_smul_left,
            qs_neg_one_smul C.H.V]
      rw [hs, C.H.V.add_assoc, qs_neg_add, C.H.V.add_zero]
    have hp5 : C.H.V.add (C.H.V.add (C.act sa (C.act sd (γ b c))) (C.H.V.neg (C.act sd (C.act sa (γ b c)))))
        (C.H.V.neg (C.act sad (γ b c))) = C.H.bracket (γ a d) (γ b c) := by
      rw [cm_act_comm_gamma C a d b c, qs_add_cancel_mid]
    have hp6 : C.H.V.add (C.H.V.add (C.act sb (C.act sc (γ a d))) (C.H.V.neg (C.act sc (C.act sb (γ a d)))))
        (C.H.V.neg (C.act sbc (γ a d))) = C.H.bracket (γ b c) (γ a d) := by
      rw [cm_act_comm_gamma C b c a d, qs_add_cancel_mid]
    rw [hp1, hp2, hp3, hp4, hp5, hp6]
    have h12 : C.H.V.add (C.H.bracket (γ a b) (γ c d)) (C.H.bracket (γ c d) (γ a b)) = C.H.V.zero := by
      rw [lie_bracket_antisymm C.H (γ c d) (γ a b), C.H.V.add_neg]
    have h34 : C.H.V.add (C.H.bracket (γ c a) (γ b d)) (C.H.bracket (γ d b) (γ a c)) = C.H.V.zero := by
      have ha : γ c a = C.H.V.neg (γ a c) := cmGamma_antisymm C C.lift c a
      have hb : γ d b = C.H.V.neg (γ b d) := cmGamma_antisymm C C.lift d b
      rw [ha, hb, lie_bracket_neg_left, lie_bracket_neg_left,
          lie_bracket_antisymm C.H (γ b d) (γ a c), qs_neg_neg, qs_neg_add]
    have h56 : C.H.V.add (C.H.bracket (γ a d) (γ b c)) (C.H.bracket (γ b c) (γ a d)) = C.H.V.zero := by
      rw [lie_bracket_antisymm C.H (γ b c) (γ a d), C.H.V.add_neg]
    rw [h12, h34, h56, C.H.V.add_zero, C.H.V.add_zero]
  have hJ_trip : ∀ x y z w : g.V.Carrier,
      C.H.V.add (C.H.V.add (γ (g.bracket (g.bracket x y) z) w)
        (C.H.V.neg (γ (g.bracket (g.bracket x z) y) w)))
        (γ (g.bracket (g.bracket y z) x) w) = C.H.V.zero := by
    intro x y z w
    have h1 : γ (g.bracket (g.bracket x y) z) w = C.H.V.neg (γ (g.bracket z (g.bracket x y)) w) := by
      dsimp only [γ]; rw [lie_bracket_antisymm g (g.bracket x y) z, cmGamma_neg_left]
    have h2 : C.H.V.neg (γ (g.bracket (g.bracket x z) y) w) =
        C.H.V.neg (γ (g.bracket y (g.bracket z x)) w) := by
      rw [lie_bracket_antisymm g x z, lie_bracket_neg_left,
          lie_bracket_antisymm g (g.bracket z x) y, qs_neg_neg]
    have h3 : γ (g.bracket (g.bracket y z) x) w = C.H.V.neg (γ (g.bracket x (g.bracket y z)) w) := by
      dsimp only [γ]; rw [lie_bracket_antisymm g (g.bracket y z) x, cmGamma_neg_left]
    rw [h1, h2, h3, ← qs_neg_add_distrib, ← qs_neg_add_distrib]
    dsimp only [γ]
    rw [← cmGamma_add_left, ← cmGamma_add_left]
    have hjac : g.V.add (g.V.add (g.bracket z (g.bracket x y)) (g.bracket y (g.bracket z x)))
        (g.bracket x (g.bracket y z)) = g.V.zero := by
      have hj := g.jacobi x y z
      have hr : g.V.add (g.V.add (g.bracket z (g.bracket x y)) (g.bracket y (g.bracket z x)))
          (g.bracket x (g.bracket y z)) =
          g.V.add (g.V.add (g.bracket x (g.bracket y z)) (g.bracket y (g.bracket z x)))
            (g.bracket z (g.bracket x y)) := by ac_rfl
      rw [hr, hj]
    rw [hjac, cmGamma_zero_left, qs_neg_zero]
  have hG2 :
      C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.H.V.add (γ (g.bracket (g.bracket a b) c) d)
            (C.H.V.neg (γ (g.bracket (g.bracket a c) b) d)))
            (γ (g.bracket (g.bracket b c) a) d))
          (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a b) d) c))
            (γ (g.bracket (g.bracket a d) b) c))
            (C.H.V.neg (γ (g.bracket (g.bracket b d) a) c))))
        (C.H.V.add
          (C.H.V.add (C.H.V.add (γ (g.bracket (g.bracket a c) d) b)
            (C.H.V.neg (γ (g.bracket (g.bracket a d) c) b)))
            (γ (g.bracket (g.bracket c d) a) b))
          (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b c) d) a))
            (γ (g.bracket (g.bracket b d) c) a))
            (C.H.V.neg (γ (g.bracket (g.bracket c d) b) a)))) = C.H.V.zero := by
    have hj1 := hJ_trip a b c d
    have hj2 : C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a b) d) c))
        (γ (g.bracket (g.bracket a d) b) c))
        (C.H.V.neg (γ (g.bracket (g.bracket b d) a) c)) = C.H.V.zero := by
      have h := congrArg C.H.V.neg (hJ_trip a b d c)
      simp only [qs_neg_add_distrib, qs_neg_neg, qs_neg_zero] at h
      exact h
    have hj3 := hJ_trip a c d b
    have hj4 : C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b c) d) a))
        (γ (g.bracket (g.bracket b d) c) a))
        (C.H.V.neg (γ (g.bracket (g.bracket c d) b) a)) = C.H.V.zero := by
      have h := congrArg C.H.V.neg (hJ_trip b c d a)
      simp only [qs_neg_add_distrib, qs_neg_neg, qs_neg_zero] at h
      exact h
    rw [hj1, hj2, hj3, hj4, C.H.V.add_zero, C.H.V.add_zero]
  have hG3 :
      C.H.V.add
        (C.H.V.add (γ (g.bracket c d) (g.bracket a b)) (γ (g.bracket a b) (g.bracket c d)))
        (C.H.V.add
          (C.H.V.add (C.H.V.neg (γ (g.bracket b d) (g.bracket a c)))
            (C.H.V.neg (γ (g.bracket a c) (g.bracket b d))))
          (C.H.V.add (γ (g.bracket a d) (g.bracket b c)) (γ (g.bracket b c) (g.bracket a d)))) =
      C.H.V.zero := by
    have hp1 : C.H.V.add (γ (g.bracket c d) (g.bracket a b)) (γ (g.bracket a b) (g.bracket c d)) = C.H.V.zero := by
      dsimp only [γ]; rw [cmGamma_antisymm C C.lift (g.bracket c d) (g.bracket a b), qs_neg_add]
    have hp2 : C.H.V.add (C.H.V.neg (γ (g.bracket b d) (g.bracket a c)))
        (C.H.V.neg (γ (g.bracket a c) (g.bracket b d))) = C.H.V.zero := by
      dsimp only [γ]; rw [cmGamma_antisymm C C.lift (g.bracket b d) (g.bracket a c), qs_neg_neg, C.H.V.add_neg]
    have hp3 : C.H.V.add (γ (g.bracket a d) (g.bracket b c)) (γ (g.bracket b c) (g.bracket a d)) = C.H.V.zero := by
      dsimp only [γ]; rw [cmGamma_antisymm C C.lift (g.bracket a d) (g.bracket b c), qs_neg_add]
    rw [hp1, hp2, hp3, C.H.V.add_zero, C.H.V.add_zero]
  have hG4 :
      C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.act sa (γ (g.bracket b c) d)) (C.H.V.neg (C.act sa (γ (g.bracket b c) d))))
          (C.H.V.add (C.act sa (γ (g.bracket b d) c)) (C.H.V.neg (C.act sa (γ (g.bracket b d) c)))))
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add (C.act sa (γ (g.bracket c d) b)) (C.H.V.neg (C.act sa (γ (g.bracket c d) b))))
            (C.H.V.add (C.act sb (γ (g.bracket a c) d)) (C.H.V.neg (C.act sb (γ (g.bracket a c) d)))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.act sb (γ (g.bracket a d) c)) (C.H.V.neg (C.act sb (γ (g.bracket a d) c))))
              (C.H.V.add (C.act sb (γ (g.bracket c d) a)) (C.H.V.neg (C.act sb (γ (g.bracket c d) a)))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.act sc (γ (g.bracket a b) d)) (C.H.V.neg (C.act sc (γ (g.bracket a b) d))))
                (C.H.V.add (C.act sc (γ (g.bracket a d) b)) (C.H.V.neg (C.act sc (γ (g.bracket a d) b)))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sc (γ (g.bracket b d) a)) (C.H.V.neg (C.act sc (γ (g.bracket b d) a))))
                  (C.H.V.add (C.act sd (γ (g.bracket a b) c)) (C.H.V.neg (C.act sd (γ (g.bracket a b) c)))))
                (C.H.V.add
                  (C.H.V.add (C.act sd (γ (g.bracket a c) b)) (C.H.V.neg (C.act sd (γ (g.bracket a c) b))))
                  (C.H.V.add (C.act sd (γ (g.bracket b c) a)) (C.H.V.neg (C.act sd (γ (g.bracket b c) a))))))))) =
      C.H.V.zero := by
    simp only [C.H.V.add_neg, C.H.V.add_zero]
  have hre :
      C.H.V.add
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sa (C.act sb (γ c d))) (C.H.V.neg (C.act sa (C.act sc (γ b d)))))
                  (C.act sa (C.act sd (γ b c))))
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (C.act sa (γ (g.bracket b c) d))) (C.act sa (γ (g.bracket b d) c)))
                  (C.H.V.neg (C.act sa (γ (g.bracket c d) b)))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (C.act sb (C.act sa (γ c d)))) (C.act sb (C.act sc (γ a d))))
                  (C.H.V.neg (C.act sb (C.act sd (γ a c)))))
                (C.H.V.add
                  (C.H.V.add (C.act sb (γ (g.bracket a c) d)) (C.H.V.neg (C.act sb (γ (g.bracket a d) c))))
                  (C.act sb (γ (g.bracket c d) a)))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.act sc (C.act sa (γ b d))) (C.H.V.neg (C.act sc (C.act sb (γ a d)))))
                (C.act sc (C.act sd (γ a b))))
              (C.H.V.add
                (C.H.V.add (C.H.V.neg (C.act sc (γ (g.bracket a b) d))) (C.act sc (γ (g.bracket a d) b)))
                (C.H.V.neg (C.act sc (γ (g.bracket b d) a))))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.H.V.neg (C.act sd (C.act sa (γ b c)))) (C.act sd (C.act sb (γ a c))))
              (C.H.V.neg (C.act sd (C.act sc (γ a b)))))
            (C.H.V.add
              (C.H.V.add (C.act sd (γ (g.bracket a b) c)) (C.H.V.neg (C.act sd (γ (g.bracket a c) b))))
              (C.act sd (γ (g.bracket b c) a)))))
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.H.V.neg (C.act sab (γ c d))) (C.act sc (γ (g.bracket a b) d)))
                (C.H.V.neg (C.act sd (γ (g.bracket a b) c))))
              (C.H.V.add
                (C.H.V.add (γ (g.bracket (g.bracket a b) c) d) (C.H.V.neg (γ (g.bracket (g.bracket a b) d) c)))
                (γ (g.bracket c d) (g.bracket a b))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sac (γ b d)) (C.H.V.neg (C.act sb (γ (g.bracket a c) d))))
                  (C.act sd (γ (g.bracket a c) b)))
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a c) b) d)) (γ (g.bracket (g.bracket a c) d) b))
                  (C.H.V.neg (γ (g.bracket b d) (g.bracket a c)))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (C.act sbc (γ a d))) (C.act sa (γ (g.bracket b c) d)))
                  (C.H.V.neg (C.act sd (γ (g.bracket b c) a))))
                (C.H.V.add
                  (C.H.V.add (γ (g.bracket (g.bracket b c) a) d) (C.H.V.neg (γ (g.bracket (g.bracket b c) d) a)))
                  (γ (g.bracket a d) (g.bracket b c))))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (C.act sad (γ b c))) (C.act sb (γ (g.bracket a d) c)))
                  (C.H.V.neg (C.act sc (γ (g.bracket a d) b))))
                (C.H.V.add
                  (C.H.V.add (γ (g.bracket (g.bracket a d) b) c) (C.H.V.neg (γ (g.bracket (g.bracket a d) c) b)))
                  (γ (g.bracket b c) (g.bracket a d))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sbd (γ a c)) (C.H.V.neg (C.act sa (γ (g.bracket b d) c))))
                  (C.act sc (γ (g.bracket b d) a)))
                (C.H.V.add
                  (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b d) a) c)) (γ (g.bracket (g.bracket b d) c) a))
                  (C.H.V.neg (γ (g.bracket a c) (g.bracket b d))))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.H.V.neg (C.act scd (γ a b))) (C.act sa (γ (g.bracket c d) b)))
                (C.H.V.neg (C.act sb (γ (g.bracket c d) a))))
              (C.H.V.add
                (C.H.V.add (γ (g.bracket (g.bracket c d) a) b) (C.H.V.neg (γ (g.bracket (g.bracket c d) b) a)))
                (γ (g.bracket a b) (g.bracket c d)))))) =
      C.H.V.add
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.act sa (C.act sb (γ c d))) (C.H.V.neg (C.act sb (C.act sa (γ c d)))))
                (C.H.V.neg (C.act sab (γ c d))))
              (C.H.V.add
                (C.H.V.add (C.act sc (C.act sd (γ a b))) (C.H.V.neg (C.act sd (C.act sc (γ a b)))))
                (C.H.V.neg (C.act scd (γ a b)))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sc (C.act sa (γ b d))) (C.H.V.neg (C.act sa (C.act sc (γ b d)))))
                  (C.act sac (γ b d)))
                (C.H.V.add
                  (C.H.V.add (C.act sd (C.act sb (γ a c))) (C.H.V.neg (C.act sb (C.act sd (γ a c)))))
                  (C.act sbd (γ a c))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sa (C.act sd (γ b c))) (C.H.V.neg (C.act sd (C.act sa (γ b c)))))
                  (C.H.V.neg (C.act sad (γ b c))))
                (C.H.V.add
                  (C.H.V.add (C.act sb (C.act sc (γ a d))) (C.H.V.neg (C.act sc (C.act sb (γ a d)))))
                  (C.H.V.neg (C.act sbc (γ a d)))))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.H.V.add (γ (g.bracket (g.bracket a b) c) d)
                (C.H.V.neg (γ (g.bracket (g.bracket a c) b) d)))
                (γ (g.bracket (g.bracket b c) a) d))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket a b) d) c))
                (γ (g.bracket (g.bracket a d) b) c))
                (C.H.V.neg (γ (g.bracket (g.bracket b d) a) c))))
            (C.H.V.add
              (C.H.V.add (C.H.V.add (γ (g.bracket (g.bracket a c) d) b)
                (C.H.V.neg (γ (g.bracket (g.bracket a d) c) b)))
                (γ (g.bracket (g.bracket c d) a) b))
              (C.H.V.add (C.H.V.add (C.H.V.neg (γ (g.bracket (g.bracket b c) d) a))
                (γ (g.bracket (g.bracket b d) c) a))
                (C.H.V.neg (γ (g.bracket (g.bracket c d) b) a))))))
        (C.H.V.add
          (C.H.V.add
            (C.H.V.add (γ (g.bracket c d) (g.bracket a b)) (γ (g.bracket a b) (g.bracket c d)))
            (C.H.V.add
              (C.H.V.add (C.H.V.neg (γ (g.bracket b d) (g.bracket a c)))
                (C.H.V.neg (γ (g.bracket a c) (g.bracket b d))))
              (C.H.V.add (γ (g.bracket a d) (g.bracket b c)) (γ (g.bracket b c) (g.bracket a d)))))
          (C.H.V.add
            (C.H.V.add
              (C.H.V.add (C.act sa (γ (g.bracket b c) d)) (C.H.V.neg (C.act sa (γ (g.bracket b c) d))))
              (C.H.V.add (C.act sa (γ (g.bracket b d) c)) (C.H.V.neg (C.act sa (γ (g.bracket b d) c)))))
            (C.H.V.add
              (C.H.V.add
                (C.H.V.add (C.act sa (γ (g.bracket c d) b)) (C.H.V.neg (C.act sa (γ (g.bracket c d) b))))
                (C.H.V.add (C.act sb (γ (g.bracket a c) d)) (C.H.V.neg (C.act sb (γ (g.bracket a c) d)))))
              (C.H.V.add
                (C.H.V.add
                  (C.H.V.add (C.act sb (γ (g.bracket a d) c)) (C.H.V.neg (C.act sb (γ (g.bracket a d) c))))
                  (C.H.V.add (C.act sb (γ (g.bracket c d) a)) (C.H.V.neg (C.act sb (γ (g.bracket c d) a)))))
                (C.H.V.add
                  (C.H.V.add
                    (C.H.V.add (C.act sc (γ (g.bracket a b) d)) (C.H.V.neg (C.act sc (γ (g.bracket a b) d))))
                    (C.H.V.add (C.act sc (γ (g.bracket a d) b)) (C.H.V.neg (C.act sc (γ (g.bracket a d) b)))))
                  (C.H.V.add
                    (C.H.V.add
                      (C.H.V.add (C.act sc (γ (g.bracket b d) a)) (C.H.V.neg (C.act sc (γ (g.bracket b d) a))))
                      (C.H.V.add (C.act sd (γ (g.bracket a b) c)) (C.H.V.neg (C.act sd (γ (g.bracket a b) c)))))
                    (C.H.V.add
                      (C.H.V.add (C.act sd (γ (g.bracket a c) b)) (C.H.V.neg (C.act sd (γ (g.bracket a c) b))))
                      (C.H.V.add (C.act sd (γ (g.bracket b c) a)) (C.H.V.neg (C.act sd (γ (g.bracket b c) a))))))))))) := by
    ac_rfl
  rw [hre, hG1, hG2, hG3, hG4, C.H.V.add_zero, C.H.V.add_zero]

private theorem part4_crossed_modules :
    ∀ (g : LieAlg) (M : LieMod g) (C : CrossedModuleExt g M),
      (∃ L : SkeletalLieNAlg g M 2,
        ∀ xs : Fin 3 → g.V.Carrier,
          C.iota.toFun (L.bracket.toFun xs) =
            cmTripleInH C C.lift (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) ∧
      (∀ (r₁ r₂ : QLin C.E.V C.H.V) (L₁ L₂ : SkeletalLieNAlg g M 2),
        (∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r₁.toFun e) = e) →
        (∀ e, C.pi.toLin.toFun e = g.V.zero → C.del.toLin.toFun (r₂.toFun e) = e) →
        (∀ xs, C.iota.toFun (L₁.bracket.toFun xs) =
          cmTripleInH C r₁ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) →
        (∀ xs, C.iota.toFun (L₂.bracket.toFun xs) =
          cmTripleInH C r₂ (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩) (xs ⟨2, by decide⟩)) →
        Nonempty (LieNAlgIso L₁ L₂)) := by
  intro g M C
  constructor
  · refine ⟨{ bracket := cmCochain C, jacobi := cmCochain_cocycle C }, ?_⟩
    intro xs
    exact C.kerLift_spec _ _
  · intro r₁ r₂ L₁ L₂ hr₁ hr₂ hL₁ hL₂
    have hdiff_ker : ∀ a b : g.V.Carrier,
        C.del.toLin.toFun (C.H.V.add (cmGamma C r₁ a b) (C.H.V.neg (cmGamma C r₂ a b))) = C.E.V.zero := by
      intro a b
      unfold cmGamma; rw [C.del.toLin.map_add, qlin_map_neg, cmGamma_del C r₁ hr₁, cmGamma_del C r₂ hr₂, C.E.V.add_neg]
    let δfun : g.V.Carrier → g.V.Carrier → M.V.Carrier :=
      fun a b => C.kerLift _ (hdiff_ker a b)
    have hδ_spec : ∀ a b, C.iota.toFun (δfun a b) =
        C.H.V.add (cmGamma C r₁ a b) (C.H.V.neg (cmGamma C r₂ a b)) :=
      fun a b => C.kerLift_spec _ _
    let δ : CECochain g M 2 := {
      toFun := fun xs => δfun (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)
      map_add := fun i xs a b => by
        apply C.iota_inj
        rw [C.iota.map_add, hδ_spec, hδ_spec, hδ_spec]
        match i with
        | ⟨0, _⟩ =>
          have h1 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
          simp only [finUpdate, h1, ↓reduceIte]
          rw [cmGamma_add_left, cmGamma_add_left, qs_neg_add_distrib]
          ac_rfl
        | ⟨1, _⟩ =>
          have h0 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
          simp only [finUpdate, h0, ↓reduceIte]
          rw [cmGamma_add_right, cmGamma_add_right, qs_neg_add_distrib]
          ac_rfl
      map_smul := fun i xs c a => by
        apply C.iota_inj
        rw [C.iota.map_smul, hδ_spec, hδ_spec]
        match i with
        | ⟨0, _⟩ =>
          have h1 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
          simp only [finUpdate, h1, ↓reduceIte]
          rw [cmGamma_smul_left, cmGamma_smul_left, ← qs_smul_neg, ← C.H.V.smul_add]
        | ⟨1, _⟩ =>
          have h0 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
          simp only [finUpdate, h0, ↓reduceIte]
          rw [cmGamma_smul_right, cmGamma_smul_right, ← qs_smul_neg, ← C.H.V.smul_add]
      map_alt := fun xs i j hij hxy => by
        apply C.iota_inj
        rw [qlin_map_zero, hδ_spec]
        have h01 : xs ⟨0, by decide⟩ = xs ⟨1, by decide⟩ := by
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
          | ⟨0, _⟩, ⟨1, _⟩ => exact hxy
          | ⟨1, _⟩, ⟨0, _⟩ => exact hxy.symm
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
        rw [h01, cmGamma_self, cmGamma_self, qs_neg_zero, C.H.V.add_zero]
    }
    refine ⟨{ homotopy := δ, compat := ?_ }⟩
    intro xs
    rw [fin3_eq_vec3 xs]
    set x := xs ⟨0, by decide⟩
    set y := xs ⟨1, by decide⟩
    set z := xs ⟨2, by decide⟩
    apply C.iota_inj
    rw [C.iota.map_add, qlin_map_neg, hL₁, hL₂, ceDiffFun_deg2]
    simp only [C.iota.map_add, qlin_map_neg]
    have hact : ∀ u v w : g.V.Carrier,
        C.iota.toFun (M.act u (δ.toFun (vec2 v w))) =
        C.H.V.add (C.act (C.sec.toFun u) (cmGamma C r₁ v w))
          (C.H.V.neg (C.act (C.sec.toFun u) (cmGamma C r₂ v w))) := by
      intro u v w
      have h1 := C.act_compat (C.sec.toFun u) (δ.toFun (vec2 v w))
      rw [C.pi_sec] at h1
      rw [← h1]
      change C.act (C.sec.toFun u) (C.iota.toFun (δfun v w)) = _
      rw [hδ_spec, C.act_add_right, cm_act_neg_right]
    have hval : ∀ u v : g.V.Carrier,
        C.iota.toFun (δ.toFun (vec2 u v)) =
        C.H.V.add (cmGamma C r₁ u v) (C.H.V.neg (cmGamma C r₂ u v)) :=
      fun u v => hδ_spec u v
    rw [hact x y z, hact y x z, hact z x y,
        hval (g.bracket x y) z, hval (g.bracket x z) y, hval (g.bracket y z) x]
    unfold cmTripleInH
    change C.H.V.add
        (C.H.V.add
          (C.H.V.add (C.H.V.add (C.act (C.sec.toFun x) (cmGamma C r₁ y z))
              (C.H.V.neg (C.act (C.sec.toFun y) (cmGamma C r₁ x z))))
            (C.act (C.sec.toFun z) (cmGamma C r₁ x y)))
          (C.H.V.add (C.H.V.add (C.H.V.neg (cmGamma C r₁ (g.bracket x y) z))
              (cmGamma C r₁ (g.bracket x z) y))
            (C.H.V.neg (cmGamma C r₁ (g.bracket y z) x))))
        (C.H.V.neg (C.H.V.add
          (C.H.V.add (C.H.V.add (C.act (C.sec.toFun x) (cmGamma C r₂ y z))
              (C.H.V.neg (C.act (C.sec.toFun y) (cmGamma C r₂ x z))))
            (C.act (C.sec.toFun z) (cmGamma C r₂ x y)))
          (C.H.V.add (C.H.V.add (C.H.V.neg (cmGamma C r₂ (g.bracket x y) z))
              (cmGamma C r₂ (g.bracket x z) y))
            (C.H.V.neg (cmGamma C r₂ (g.bracket y z) x))))) = _
    simp only [qs_neg_add_distrib, qs_neg_neg]
    ac_rfl

/-! ## Section 6: Parts 5 & 6 — `sl_2(ℚ)` witness and general Lie 3-algebra obstruction -/

private def sl2B (x y : rat3Space.Carrier) : rat3Space.Carrier := sl2Bracket x y
private def sl2K (x y : rat3Space.Carrier) : ℚ := sl2TraceForm x y

private theorem sl2B_add_left (x y z : rat3Space.Carrier) :
    sl2B (rat3Space.add x y) z = rat3Space.add (sl2B x z) (sl2B y z) := by
  unfold sl2B sl2Bracket rat3Space
  dsimp only
  apply Prod.ext
  · simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (2 * (y.2.2 * z.1)), Rat.add_comm (2 * (y.2.2 * z.1)),
        Rat.add_assoc, ← Rat.add_assoc]
  · apply Prod.ext
    · simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (2 * (y.2.1 * z.2.2)), Rat.add_comm (2 * (y.2.1 * z.2.2)),
          Rat.add_assoc, ← Rat.add_assoc]
    · simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (y.1 * z.2.1), Rat.add_comm (y.1 * z.2.1),
          Rat.add_assoc, ← Rat.add_assoc]

private theorem sl2B_add_right (x y z : rat3Space.Carrier) :
    sl2B x (rat3Space.add y z) = rat3Space.add (sl2B x y) (sl2B x z) := by
  unfold sl2B sl2Bracket rat3Space
  dsimp only
  apply Prod.ext
  · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (2 * (x.2.2 * z.1)), Rat.add_comm (2 * (x.2.2 * z.1)),
        Rat.add_assoc, ← Rat.add_assoc]
  · apply Prod.ext
    · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (2 * (x.2.1 * z.2.2)), Rat.add_comm (2 * (x.2.1 * z.2.2)),
          Rat.add_assoc, ← Rat.add_assoc]
    · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (x.1 * z.2.1), Rat.add_comm (x.1 * z.2.1),
          Rat.add_assoc, ← Rat.add_assoc]

private theorem sl2B_smul_left (c : ℚ) (x y : rat3Space.Carrier) :
    sl2B (rat3Space.smul c x) y = rat3Space.smul c (sl2B x y) := by
  unfold sl2B sl2Bracket rat3Space
  dsimp only
  apply Prod.ext
  · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
    have h1 : 2 * (c * x.2.2 * y.1) = c * (2 * (x.2.2 * y.1)) := by
      rw [Rat.mul_assoc c x.2.2 y.1, ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
    have h2 : 2 * (c * x.1 * y.2.2) = c * (2 * (x.1 * y.2.2)) := by
      rw [Rat.mul_assoc c x.1 y.2.2, ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
    rw [h1, h2]
  · apply Prod.ext
    · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
      have h1 : 2 * (c * x.2.1 * y.2.2) = c * (2 * (x.2.1 * y.2.2)) := by
        rw [Rat.mul_assoc c x.2.1 y.2.2, ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
      have h2 : 2 * (c * x.2.2 * y.2.1) = c * (2 * (x.2.2 * y.2.1)) := by
        rw [Rat.mul_assoc c x.2.2 y.2.1, ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
      rw [h1, h2]
    · simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_assoc]

private theorem sl2B_self (x : rat3Space.Carrier) : sl2B x x = rat3Space.zero := by
  unfold sl2B sl2Bracket rat3Space
  dsimp only
  apply Prod.ext
  · rw [Rat.mul_comm x.2.2 x.1, Rat.sub_self, Rat.mul_zero]
  · apply Prod.ext
    · rw [Rat.mul_comm x.2.1 x.2.2, Rat.sub_self, Rat.mul_zero]
    · rw [Rat.mul_comm x.1 x.2.1, Rat.sub_self]

private theorem sl2B_antisymm (u v : rat3Space.Carrier) :
    sl2B u v = rat3Space.neg (sl2B v u) := by
  have h0 := sl2B_self (rat3Space.add u v)
  rw [sl2B_add_left, sl2B_add_right, sl2B_add_right, sl2B_self, sl2B_self,
      rat3Space.zero_add, rat3Space.add_zero, rat3Space.add_comm] at h0
  exact qs_neg_eq_of_add_eq_zero rat3Space h0

private theorem sl2B_smul_right (c : ℚ) (x y : rat3Space.Carrier) :
    sl2B x (rat3Space.smul c y) = rat3Space.smul c (sl2B x y) := by
  rw [sl2B_antisymm x (rat3Space.smul c y), sl2B_smul_left, ← qs_smul_neg rat3Space,
      ← sl2B_antisymm x y]

private def sl2E : rat3Space.Carrier := (1, 0, 0)
private def sl2F : rat3Space.Carrier := (0, 1, 0)
private def sl2H : rat3Space.Carrier := (0, 0, 1)

private def sl2Basis (i : Fin 3) : rat3Space.Carrier :=
  if i.1 = 0 then sl2E else if i.1 = 1 then sl2F else sl2H

private theorem sl2_decomp (u : rat3Space.Carrier) :
    u = rat3Space.add (rat3Space.add (rat3Space.smul u.1 sl2E) (rat3Space.smul u.2.1 sl2F))
      (rat3Space.smul u.2.2 sl2H) := by
  apply Prod.ext
  · change u.1 = u.1 * 1 + u.2.1 * 0 + u.2.2 * 0
    rw [Rat.mul_one, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
  · apply Prod.ext
    · change u.2.1 = u.1 * 0 + u.2.1 * 1 + u.2.2 * 0
      rw [Rat.mul_zero, Rat.mul_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
    · change u.2.2 = u.1 * 0 + u.2.1 * 0 + u.2.2 * 1
      rw [Rat.mul_zero, Rat.mul_zero, Rat.mul_one, Rat.add_zero, Rat.zero_add]

private theorem sl2B_EF : sl2B sl2E sl2F = sl2H := by
  unfold sl2B sl2Bracket sl2E sl2F sl2H
  apply Prod.ext
  · dsimp only; rw [Rat.zero_mul, Rat.mul_zero, Rat.sub_self, Rat.mul_zero]
  · apply Prod.ext
    · dsimp only; rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.mul_zero]
    · dsimp only; rw [Rat.one_mul, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

private theorem sl2B_EH : sl2B sl2E sl2H = rat3Space.smul (-2) sl2E := by
  unfold sl2B sl2Bracket sl2E sl2H rat3Space
  dsimp only
  apply Prod.ext
  · dsimp only
    rw [Rat.zero_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.zero_add, Rat.mul_neg,
        Rat.mul_one, Rat.mul_one]
  · apply Prod.ext
    · dsimp only; rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.mul_zero, Rat.mul_zero]
    · dsimp only; rw [Rat.mul_zero, Rat.zero_mul, Rat.sub_self, Rat.mul_zero]

private theorem sl2B_FH : sl2B sl2F sl2H = rat3Space.smul 2 sl2F := by
  unfold sl2B sl2Bracket sl2F sl2H rat3Space
  dsimp only
  apply Prod.ext
  · dsimp only; rw [Rat.zero_mul, Rat.zero_mul, Rat.sub_self, Rat.mul_zero]
  · apply Prod.ext
    · dsimp only
      rw [Rat.one_mul, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
    · dsimp only; rw [Rat.zero_mul, Rat.mul_zero, Rat.sub_self, Rat.mul_zero]

private theorem sl2B_jacobi_basis (i j k : Fin 3) :
    rat3Space.add
      (rat3Space.add (sl2B (sl2Basis i) (sl2B (sl2Basis j) (sl2Basis k)))
        (sl2B (sl2Basis j) (sl2B (sl2Basis k) (sl2Basis i))))
      (sl2B (sl2Basis k) (sl2B (sl2Basis i) (sl2Basis j))) = rat3Space.zero := by
  have h0 : sl2Basis ⟨0, by decide⟩ = sl2E := rfl
  have h1 : sl2Basis ⟨1, by decide⟩ = sl2F := rfl
  have h2 : sl2Basis ⟨2, by decide⟩ = sl2H := rfl
  have hFE : sl2B sl2F sl2E = rat3Space.neg sl2H := by rw [sl2B_antisymm, sl2B_EF]
  have hHE : sl2B sl2H sl2E = rat3Space.smul 2 sl2E := by
    rw [sl2B_antisymm, sl2B_EH, ← qs_neg_smul rat3Space, Rat.neg_neg]
  have hHF : sl2B sl2H sl2F = rat3Space.smul (-2) sl2F := by
    rw [sl2B_antisymm, sl2B_FH, ← qs_neg_smul rat3Space]
  have hzero_l : ∀ x, sl2B rat3Space.zero x = rat3Space.zero := by
    intro x; have h := sl2B_smul_left 0 rat3Space.zero x; rw [qs_zero_smul, qs_zero_smul] at h; exact h
  have hzero_r : ∀ x, sl2B x rat3Space.zero = rat3Space.zero := by
    intro x; rw [sl2B_antisymm, hzero_l, qs_neg_zero]
  have hneg_r : ∀ x y, sl2B x (rat3Space.neg y) = rat3Space.neg (sl2B x y) := by
    intro x y; rw [← qs_neg_one_smul rat3Space, sl2B_smul_right, qs_neg_one_smul rat3Space]
  have hEFH : rat3Space.add (rat3Space.add (sl2B sl2E (sl2B sl2F sl2H)) (sl2B sl2F (sl2B sl2H sl2E)))
      (sl2B sl2H (sl2B sl2E sl2F)) = rat3Space.zero := by
    rw [sl2B_FH, hHE, sl2B_EF, sl2B_smul_right, sl2B_smul_right, sl2B_EF, hFE, sl2B_self,
        rat3Space.add_zero, qs_smul_neg, rat3Space.add_neg]
  have hcyc : ∀ a b c,
      rat3Space.add (rat3Space.add (sl2B a (sl2B b c)) (sl2B b (sl2B c a))) (sl2B c (sl2B a b)) = rat3Space.zero →
      rat3Space.add (rat3Space.add (sl2B b (sl2B c a)) (sl2B c (sl2B a b))) (sl2B a (sl2B b c)) = rat3Space.zero := by
    intro a b c h; rw [← h]; ac_rfl
  have hswap : ∀ a b c,
      rat3Space.add (rat3Space.add (sl2B a (sl2B b c)) (sl2B b (sl2B c a))) (sl2B c (sl2B a b)) = rat3Space.zero →
      rat3Space.add (rat3Space.add (sl2B b (sl2B a c)) (sl2B a (sl2B c b))) (sl2B c (sl2B b a)) = rat3Space.zero := by
    intro a b c h
    have h1 : sl2B b (sl2B a c) = rat3Space.neg (sl2B b (sl2B c a)) := by rw [sl2B_antisymm a c, hneg_r]
    have h2 : sl2B a (sl2B c b) = rat3Space.neg (sl2B a (sl2B b c)) := by rw [sl2B_antisymm c b, hneg_r]
    have h3 : sl2B c (sl2B b a) = rat3Space.neg (sl2B c (sl2B a b)) := by rw [sl2B_antisymm b a, hneg_r]
    rw [h1, h2, h3, ← qs_neg_add_distrib, ← qs_neg_add_distrib]
    have hr : rat3Space.add (rat3Space.add (sl2B b (sl2B c a)) (sl2B a (sl2B b c))) (sl2B c (sl2B a b)) =
        rat3Space.add (rat3Space.add (sl2B a (sl2B b c)) (sl2B b (sl2B c a))) (sl2B c (sl2B a b)) := by ac_rfl
    rw [hr, h, qs_neg_zero]
  have hrep : ∀ a b,
      rat3Space.add (rat3Space.add (sl2B a (sl2B a b)) (sl2B a (sl2B b a))) (sl2B b (sl2B a a)) = rat3Space.zero := by
    intro a b
    rw [sl2B_self, hzero_r, rat3Space.add_zero, sl2B_antisymm b a, hneg_r, rat3Space.add_neg]
  match i, j, k with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact hrep sl2E sl2E
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact hrep sl2E sl2F
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact hrep sl2E sl2H
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact hcyc _ _ _ (hrep sl2E sl2F)
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2F sl2E))
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact hEFH
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact hcyc _ _ _ (hrep sl2E sl2H)
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact hswap _ _ _ (hcyc _ _ _ (hcyc _ _ _ hEFH))
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2H sl2E))
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2E sl2F))
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact hcyc _ _ _ (hrep sl2F sl2E)
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact hswap _ _ _ hEFH
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact hrep sl2F sl2E
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact hrep sl2F sl2F
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact hrep sl2F sl2H
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact hcyc _ _ _ hEFH
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact hcyc _ _ _ (hrep sl2F sl2H)
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2H sl2F))
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2E sl2H))
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ hEFH)
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact hcyc _ _ _ (hrep sl2H sl2E)
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact hswap _ _ _ (hcyc _ _ _ hEFH)
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact hcyc _ _ _ (hcyc _ _ _ (hrep sl2F sl2H))
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact hcyc _ _ _ (hrep sl2H sl2F)
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => exact hrep sl2H sl2E
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => exact hrep sl2H sl2F
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => exact hrep sl2H sl2H

private theorem sl2B_jacobi (x y z : rat3Space.Carrier) :
    rat3Space.add
      (rat3Space.add (sl2B x (sl2B y z)) (sl2B y (sl2B z x)))
      (sl2B z (sl2B x y)) = rat3Space.zero := by
  let J (a b c : rat3Space.Carrier) : rat3Space.Carrier :=
    rat3Space.add (rat3Space.add (sl2B a (sl2B b c)) (sl2B b (sl2B c a))) (sl2B c (sl2B a b))
  have hJ_add1 : ∀ a₁ a₂ b c, J (rat3Space.add a₁ a₂) b c = rat3Space.add (J a₁ b c) (J a₂ b c) := by
    intro a₁ a₂ b c; dsimp only [J]
    rw [sl2B_add_left, sl2B_add_right, sl2B_add_right, sl2B_add_left, sl2B_add_right]; ac_rfl
  have hJ_smul1 : ∀ s a b c, J (rat3Space.smul s a) b c = rat3Space.smul s (J a b c) := by
    intro s a b c; dsimp only [J]
    rw [sl2B_smul_left, sl2B_smul_right, sl2B_smul_right, sl2B_smul_left, sl2B_smul_right,
        ← rat3Space.smul_add, ← rat3Space.smul_add]
  have hJ_add2 : ∀ a b₁ b₂ c, J a (rat3Space.add b₁ b₂) c = rat3Space.add (J a b₁ c) (J a b₂ c) := by
    intro a b₁ b₂ c; dsimp only [J]
    rw [sl2B_add_left, sl2B_add_right, sl2B_add_left, sl2B_add_right, sl2B_add_right]; ac_rfl
  have hJ_smul2 : ∀ s a b c, J a (rat3Space.smul s b) c = rat3Space.smul s (J a b c) := by
    intro s a b c; dsimp only [J]
    rw [sl2B_smul_left, sl2B_smul_right, sl2B_smul_left, sl2B_smul_right, sl2B_smul_right,
        ← rat3Space.smul_add, ← rat3Space.smul_add]
  have hJ_add3 : ∀ a b c₁ c₂, J a b (rat3Space.add c₁ c₂) = rat3Space.add (J a b c₁) (J a b c₂) := by
    intro a b c₁ c₂; dsimp only [J]
    rw [sl2B_add_right, sl2B_add_right, sl2B_add_left, sl2B_add_right, sl2B_add_left]; ac_rfl
  have hJ_smul3 : ∀ s a b c, J a b (rat3Space.smul s c) = rat3Space.smul s (J a b c) := by
    intro s a b c; dsimp only [J]
    rw [sl2B_smul_right, sl2B_smul_right, sl2B_smul_left, sl2B_smul_right, sl2B_smul_left,
        ← rat3Space.smul_add, ← rat3Space.smul_add]
  have hJ_b3 : ∀ i j : Fin 3, ∀ c, J (sl2Basis i) (sl2Basis j) c = rat3Space.zero := by
    intro i j c
    conv_lhs => rw [sl2_decomp c]
    rw [hJ_add3, hJ_add3, hJ_smul3, hJ_smul3, hJ_smul3]
    change rat3Space.add (rat3Space.add
        (rat3Space.smul c.1 (J (sl2Basis i) (sl2Basis j) (sl2Basis ⟨0, by decide⟩)))
        (rat3Space.smul c.2.1 (J (sl2Basis i) (sl2Basis j) (sl2Basis ⟨1, by decide⟩))))
      (rat3Space.smul c.2.2 (J (sl2Basis i) (sl2Basis j) (sl2Basis ⟨2, by decide⟩))) = rat3Space.zero
    have hJb : ∀ a b d : Fin 3, J (sl2Basis a) (sl2Basis b) (sl2Basis d) = rat3Space.zero :=
      sl2B_jacobi_basis
    rw [hJb, hJb, hJb,
        qs_smul_zero, qs_smul_zero, qs_smul_zero, rat3Space.add_zero, rat3Space.add_zero]
  have hJ_b2 : ∀ i : Fin 3, ∀ b c, J (sl2Basis i) b c = rat3Space.zero := by
    intro i b c
    conv_lhs => rw [sl2_decomp b]
    rw [hJ_add2, hJ_add2, hJ_smul2, hJ_smul2, hJ_smul2]
    change rat3Space.add (rat3Space.add
        (rat3Space.smul b.1 (J (sl2Basis i) (sl2Basis ⟨0, by decide⟩) c))
        (rat3Space.smul b.2.1 (J (sl2Basis i) (sl2Basis ⟨1, by decide⟩) c)))
      (rat3Space.smul b.2.2 (J (sl2Basis i) (sl2Basis ⟨2, by decide⟩) c)) = rat3Space.zero
    rw [hJ_b3, hJ_b3, hJ_b3, qs_smul_zero, qs_smul_zero, qs_smul_zero,
        rat3Space.add_zero, rat3Space.add_zero]
  change J x y z = rat3Space.zero
  conv_lhs => rw [sl2_decomp x]
  rw [hJ_add1, hJ_add1, hJ_smul1, hJ_smul1, hJ_smul1]
  change rat3Space.add (rat3Space.add
      (rat3Space.smul x.1 (J (sl2Basis ⟨0, by decide⟩) y z))
      (rat3Space.smul x.2.1 (J (sl2Basis ⟨1, by decide⟩) y z)))
    (rat3Space.smul x.2.2 (J (sl2Basis ⟨2, by decide⟩) y z)) = rat3Space.zero
  rw [hJ_b2, hJ_b2, hJ_b2, qs_smul_zero, qs_smul_zero, qs_smul_zero,
      rat3Space.add_zero, rat3Space.add_zero]

private def sl2Alg : LieAlg where
  V := rat3Space
  bracket := sl2Bracket
  bracket_add_left := sl2B_add_left
  bracket_add_right := sl2B_add_right
  bracket_smul_left := sl2B_smul_left
  bracket_self := sl2B_self
  jacobi := sl2B_jacobi

private theorem fin4_to_fin3_collision (f : Fin 4 → Fin 3) :
    ∃ i j : Fin 4, i ≠ j ∧ f i = f j := by
  have h0 := (f ⟨0, by decide⟩).2
  have h1 := (f ⟨1, by decide⟩).2
  have h2 := (f ⟨2, by decide⟩).2
  have h3 := (f ⟨3, by decide⟩).2
  by_cases e01 : (f ⟨0, by decide⟩).1 = (f ⟨1, by decide⟩).1
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, Fin.ext e01⟩
  by_cases e02 : (f ⟨0, by decide⟩).1 = (f ⟨2, by decide⟩).1
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, Fin.ext e02⟩
  by_cases e03 : (f ⟨0, by decide⟩).1 = (f ⟨3, by decide⟩).1
  · exact ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide, Fin.ext e03⟩
  by_cases e12 : (f ⟨1, by decide⟩).1 = (f ⟨2, by decide⟩).1
  · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, Fin.ext e12⟩
  by_cases e13 : (f ⟨1, by decide⟩).1 = (f ⟨3, by decide⟩).1
  · exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide, Fin.ext e13⟩
  by_cases e23 : (f ⟨2, by decide⟩).1 = (f ⟨3, by decide⟩).1
  · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, Fin.ext e23⟩
  omega

/-- Every 4-cochain on the 3-dimensional Lie algebra `sl_2(ℚ)` vanishes identically. -/
private theorem ce4_sl2_eq_zero {M : LieMod sl2Alg} (η : CECochain sl2Alg M 4)
    (xs : Fin 4 → sl2Alg.V.Carrier) : η.toFun xs = M.V.zero := by
  let bS : Fin 3 → sl2Alg.V.Carrier := sl2Basis
  have hbasis : ∀ f : Fin 4 → Fin 3, η.toFun (fun i => bS (f i)) = M.V.zero := by
    intro f
    rcases fin4_to_fin3_collision f with ⟨i, j, hij, hfeq⟩
    exact η.map_alt (fun r => bS (f r)) i j hij (congrArg bS hfeq)
  have hstep : ∀ (i : Fin 4) (ys : Fin 4 → sl2Alg.V.Carrier),
      (∀ b : Fin 3, η.toFun (finUpdate ys i (bS b)) = M.V.zero) →
      η.toFun ys = M.V.zero := by
    intro i ys hb
    have hupd : finUpdate ys i (ys i) = ys := by
      funext r; unfold finUpdate; by_cases hr : r = i <;> simp [hr]
    rw [← hupd]
    have hdec : ys i = sl2Alg.V.add (sl2Alg.V.add
        (sl2Alg.V.smul (ys i).1 (bS ⟨0, by decide⟩))
        (sl2Alg.V.smul (ys i).2.1 (bS ⟨1, by decide⟩)))
        (sl2Alg.V.smul (ys i).2.2 (bS ⟨2, by decide⟩)) := sl2_decomp (ys i)
    rw [hdec, η.map_add, η.map_add, η.map_smul, η.map_smul, η.map_smul,
        hb ⟨0, by decide⟩, hb ⟨1, by decide⟩, hb ⟨2, by decide⟩,
        qs_smul_zero, qs_smul_zero, qs_smul_zero, M.V.add_zero, M.V.add_zero]
  apply hstep ⟨0, by decide⟩; intro b0
  apply hstep ⟨1, by decide⟩; intro b1
  apply hstep ⟨2, by decide⟩; intro b2
  apply hstep ⟨3, by decide⟩; intro b3
  have heq : finUpdate (finUpdate (finUpdate (finUpdate xs ⟨0, by decide⟩ (bS b0))
      ⟨1, by decide⟩ (bS b1)) ⟨2, by decide⟩ (bS b2)) ⟨3, by decide⟩ (bS b3) =
      fun i => bS (vec4 b0 b1 b2 b3 i) := by
    funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  rw [heq]
  exact hbasis (vec4 b0 b1 b2 b3)

private theorem sl2K_add_left (x y z : rat3Space.Carrier) :
    sl2K (rat3Space.add x y) z = sl2K x z + sl2K y z := by
  unfold sl2K sl2TraceForm rat3Space
  dsimp only
  simp only [Rat.add_mul, Rat.mul_add]
  ac_rfl

private theorem sl2K_add_right (x y z : rat3Space.Carrier) :
    sl2K x (rat3Space.add y z) = sl2K x y + sl2K x z := by
  unfold sl2K sl2TraceForm rat3Space
  dsimp only
  simp only [Rat.mul_add]
  ac_rfl

private theorem sl2K_smul_left (c : ℚ) (x y : rat3Space.Carrier) :
    sl2K (rat3Space.smul c x) y = c * sl2K x y := by
  unfold sl2K sl2TraceForm rat3Space
  dsimp only
  simp only [Rat.mul_add]
  have h1 : c * x.1 * y.2.1 = c * (x.1 * y.2.1) := Rat.mul_assoc _ _ _
  have h2 : c * x.2.1 * y.1 = c * (x.2.1 * y.1) := Rat.mul_assoc _ _ _
  have h3 : 2 * (c * x.2.2 * y.2.2) = c * (2 * (x.2.2 * y.2.2)) := by
    rw [Rat.mul_assoc c x.2.2 y.2.2, ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
  rw [h1, h2, h3]

private theorem sl2K_smul_right (c : ℚ) (x y : rat3Space.Carrier) :
    sl2K x (rat3Space.smul c y) = c * sl2K x y := by
  unfold sl2K sl2TraceForm rat3Space
  dsimp only
  simp only [Rat.mul_add]
  have h1 : x.1 * (c * y.2.1) = c * (x.1 * y.2.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm x.1 c, Rat.mul_assoc]
  have h2 : x.2.1 * (c * y.1) = c * (x.2.1 * y.1) := by
    rw [← Rat.mul_assoc, Rat.mul_comm x.2.1 c, Rat.mul_assoc]
  have h3 : 2 * (x.2.2 * (c * y.2.2)) = c * (2 * (x.2.2 * y.2.2)) := by
    rw [← Rat.mul_assoc x.2.2 c, Rat.mul_comm x.2.2 c, Rat.mul_assoc c,
        ← Rat.mul_assoc 2 c, Rat.mul_comm 2 c, Rat.mul_assoc]
  rw [h1, h2, h3]

private theorem sl2K_zero_left (y : rat3Space.Carrier) : sl2K rat3Space.zero y = 0 := by
  have h := sl2K_smul_left 0 rat3Space.zero y
  rw [qs_zero_smul, Rat.zero_mul] at h; exact h

private theorem sl2K_neg_left (x y : rat3Space.Carrier) :
    sl2K (rat3Space.neg x) y = -(sl2K x y) := by
  rw [← qs_neg_one_smul rat3Space, sl2K_smul_left, Rat.neg_mul, Rat.one_mul]

private theorem sl2K_sym_basis (i j k : Fin 3) :
    sl2K (sl2B (sl2Basis i) (sl2Basis j)) (sl2Basis k) +
    sl2K (sl2B (sl2Basis k) (sl2Basis j)) (sl2Basis i) = 0 := by
  have hFE : sl2B sl2F sl2E = rat3Space.neg sl2H := by rw [sl2B_antisymm, sl2B_EF]
  have hHE : sl2B sl2H sl2E = rat3Space.smul 2 sl2E := by
    rw [sl2B_antisymm, sl2B_EH, ← qs_neg_smul rat3Space, Rat.neg_neg]
  have hHF : sl2B sl2H sl2F = rat3Space.smul (-2) sl2F := by
    rw [sl2B_antisymm, sl2B_FH, ← qs_neg_smul rat3Space]
  have hKEE : sl2K sl2E sl2E = 0 := by
    unfold sl2K sl2TraceForm sl2E; dsimp only
    rw [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
  have hKFF : sl2K sl2F sl2F = 0 := by
    unfold sl2K sl2TraceForm sl2F; dsimp only
    rw [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
  have hKEH : sl2K sl2E sl2H = 0 := by
    unfold sl2K sl2TraceForm sl2E sl2H; dsimp only
    rw [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  have hKHE : sl2K sl2H sl2E = 0 := by
    unfold sl2K sl2TraceForm sl2E sl2H; dsimp only
    rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
  have hKFH : sl2K sl2F sl2H = 0 := by
    unfold sl2K sl2TraceForm sl2F sl2H; dsimp only
    rw [Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
  have hKHF : sl2K sl2H sl2F = 0 := by
    unfold sl2K sl2TraceForm sl2F sl2H; dsimp only
    rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero]
  have hKEF : sl2K sl2E sl2F = 1 := by
    unfold sl2K sl2TraceForm sl2E sl2F; dsimp only
    rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.mul_zero, Rat.add_zero]
  have hKFE : sl2K sl2F sl2E = 1 := by
    unfold sl2K sl2TraceForm sl2E sl2F; dsimp only
    rw [Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero]
  have hKHH : sl2K sl2H sl2H = 2 := by
    unfold sl2K sl2TraceForm sl2H; dsimp only
    rw [Rat.zero_mul, Rat.add_zero, Rat.one_mul, Rat.mul_one, Rat.zero_add]
  have hcomm : ∀ a b c,
      sl2K (sl2B a b) c + sl2K (sl2B c b) a = 0 →
      sl2K (sl2B c b) a + sl2K (sl2B a b) c = 0 := by
    intro a b c h; rw [Rat.add_comm]; exact h
  match i, j, k with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2E sl2E) sl2E + sl2K (sl2B sl2E sl2E) sl2E = 0
    rw [sl2B_self, sl2K_zero_left, Rat.add_zero]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2E sl2E) sl2F + sl2K (sl2B sl2F sl2E) sl2E = 0
    rw [sl2B_self, sl2K_zero_left, hFE, sl2K_neg_left, hKHE, Rat.neg_zero, Rat.add_zero]
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2E sl2E) sl2H + sl2K (sl2B sl2H sl2E) sl2E = 0
    rw [sl2B_self, sl2K_zero_left, hHE, sl2K_smul_left, hKEE, Rat.mul_zero, Rat.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2E sl2F) sl2E + sl2K (sl2B sl2E sl2F) sl2E = 0
    rw [sl2B_EF, hKHE, Rat.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2E sl2F) sl2F + sl2K (sl2B sl2F sl2F) sl2E = 0
    rw [sl2B_EF, sl2B_self, sl2K_zero_left, hKHF, Rat.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2E sl2F) sl2H + sl2K (sl2B sl2H sl2F) sl2E = 0
    rw [sl2B_EF, hHF, sl2K_smul_left, hKHH, hKFE, Rat.mul_one]
    exact Rat.add_neg_cancel 2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2E sl2H) sl2E + sl2K (sl2B sl2E sl2H) sl2E = 0
    rw [sl2B_EH, sl2K_smul_left, hKEE, Rat.mul_zero, Rat.add_zero]
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2E sl2H) sl2F + sl2K (sl2B sl2F sl2H) sl2E = 0
    rw [sl2B_EH, sl2B_FH, sl2K_smul_left, sl2K_smul_left, hKEF, hKFE, Rat.mul_one, Rat.mul_one]
    exact Rat.neg_add_cancel 2
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2E sl2H) sl2H + sl2K (sl2B sl2H sl2H) sl2E = 0
    rw [sl2B_EH, sl2B_self, sl2K_zero_left, sl2K_smul_left, hKEH, Rat.mul_zero, Rat.add_zero]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2F sl2E) sl2E + sl2K (sl2B sl2E sl2E) sl2F = 0
    rw [hFE, sl2B_self, sl2K_zero_left, sl2K_neg_left, hKHE, Rat.neg_zero, Rat.add_zero]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2F sl2E) sl2F + sl2K (sl2B sl2F sl2E) sl2F = 0
    rw [hFE, sl2K_neg_left, hKHF, Rat.neg_zero, Rat.add_zero]
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2F sl2E) sl2H + sl2K (sl2B sl2H sl2E) sl2F = 0
    rw [hFE, hHE, sl2K_neg_left, sl2K_smul_left, hKHH, hKEF, Rat.mul_one]
    exact Rat.neg_add_cancel 2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2F sl2F) sl2E + sl2K (sl2B sl2E sl2F) sl2F = 0
    rw [sl2B_self, sl2B_EF, sl2K_zero_left, hKHF, Rat.add_zero]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2F sl2F) sl2F + sl2K (sl2B sl2F sl2F) sl2F = 0
    rw [sl2B_self, sl2K_zero_left, Rat.add_zero]
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2F sl2F) sl2H + sl2K (sl2B sl2H sl2F) sl2F = 0
    rw [sl2B_self, hHF, sl2K_zero_left, sl2K_smul_left, hKFF, Rat.mul_zero, Rat.add_zero]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2F sl2H) sl2E + sl2K (sl2B sl2E sl2H) sl2F = 0
    rw [sl2B_FH, sl2B_EH, sl2K_smul_left, sl2K_smul_left, hKFE, hKEF, Rat.mul_one, Rat.mul_one]
    exact Rat.add_neg_cancel 2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2F sl2H) sl2F + sl2K (sl2B sl2F sl2H) sl2F = 0
    rw [sl2B_FH, sl2K_smul_left, hKFF, Rat.mul_zero, Rat.add_zero]
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2F sl2H) sl2H + sl2K (sl2B sl2H sl2H) sl2F = 0
    rw [sl2B_FH, sl2B_self, sl2K_zero_left, sl2K_smul_left, hKFH, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2H sl2E) sl2E + sl2K (sl2B sl2E sl2E) sl2H = 0
    rw [hHE, sl2B_self, sl2K_zero_left, sl2K_smul_left, hKEE, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2H sl2E) sl2F + sl2K (sl2B sl2F sl2E) sl2H = 0
    rw [hHE, hFE, sl2K_smul_left, sl2K_neg_left, hKEF, hKHH, Rat.mul_one]
    exact Rat.add_neg_cancel 2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2H sl2E) sl2H + sl2K (sl2B sl2H sl2E) sl2H = 0
    rw [hHE, sl2K_smul_left, hKEH, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2H sl2F) sl2E + sl2K (sl2B sl2E sl2F) sl2H = 0
    rw [hHF, sl2B_EF, sl2K_smul_left, hKFE, hKHH, Rat.mul_one]
    exact Rat.neg_add_cancel 2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2H sl2F) sl2F + sl2K (sl2B sl2F sl2F) sl2H = 0
    rw [hHF, sl2B_self, sl2K_zero_left, sl2K_smul_left, hKFF, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2H sl2F) sl2H + sl2K (sl2B sl2H sl2F) sl2H = 0
    rw [hHF, sl2K_smul_left, hKFH, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    change sl2K (sl2B sl2H sl2H) sl2E + sl2K (sl2B sl2E sl2H) sl2H = 0
    rw [sl2B_self, sl2B_EH, sl2K_zero_left, sl2K_smul_left, hKEH, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    change sl2K (sl2B sl2H sl2H) sl2F + sl2K (sl2B sl2F sl2H) sl2H = 0
    rw [sl2B_self, sl2B_FH, sl2K_zero_left, sl2K_smul_left, hKFH, Rat.mul_zero, Rat.add_zero]
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ =>
    change sl2K (sl2B sl2H sl2H) sl2H + sl2K (sl2B sl2H sl2H) sl2H = 0
    rw [sl2B_self, sl2K_zero_left, Rat.add_zero]

private theorem sl2K_invar_zero (x y : rat3Space.Carrier) :
    sl2K (sl2B x y) x = 0 := by
  have h_alt : ∀ u v w : rat3Space.Carrier,
      sl2K (sl2B u v) w + sl2K (sl2B w v) u = 0 := by
    let T (u v w : rat3Space.Carrier) : ℚ := sl2K (sl2B u v) w + sl2K (sl2B w v) u
    have hT_add1 : ∀ u₁ u₂ v w, T (rat3Space.add u₁ u₂) v w = T u₁ v w + T u₂ v w := by
      intro u₁ u₂ v w; dsimp only [T]
      rw [sl2B_add_left, sl2K_add_left, sl2K_add_right]; ac_rfl
    have hT_smul1 : ∀ c u v w, T (rat3Space.smul c u) v w = c * T u v w := by
      intro c u v w; dsimp only [T]
      rw [sl2B_smul_left, sl2K_smul_left, sl2K_smul_right, Rat.mul_add]
    have hT_add2 : ∀ u v₁ v₂ w, T u (rat3Space.add v₁ v₂) w = T u v₁ w + T u v₂ w := by
      intro u v₁ v₂ w; dsimp only [T]
      rw [sl2B_add_right, sl2B_add_right, sl2K_add_left, sl2K_add_left]; ac_rfl
    have hT_smul2 : ∀ c u v w, T u (rat3Space.smul c v) w = c * T u v w := by
      intro c u v w; dsimp only [T]
      rw [sl2B_smul_right, sl2B_smul_right, sl2K_smul_left, sl2K_smul_left, Rat.mul_add]
    have hT_add3 : ∀ u v w₁ w₂, T u v (rat3Space.add w₁ w₂) = T u v w₁ + T u v w₂ := by
      intro u v w₁ w₂; dsimp only [T]
      rw [sl2B_add_left, sl2K_add_right, sl2K_add_left]; ac_rfl
    have hT_smul3 : ∀ c u v w, T u v (rat3Space.smul c w) = c * T u v w := by
      intro c u v w; dsimp only [T]
      rw [sl2B_smul_left, sl2K_smul_right, sl2K_smul_left, Rat.mul_add]
    have hT3 : ∀ i j : Fin 3, ∀ w, T (sl2Basis i) (sl2Basis j) w = 0 := by
      intro i j w
      conv_lhs => rw [sl2_decomp w]
      rw [hT_add3, hT_add3, hT_smul3, hT_smul3, hT_smul3]
      change w.1 * T (sl2Basis i) (sl2Basis j) (sl2Basis ⟨0, by decide⟩) +
          w.2.1 * T (sl2Basis i) (sl2Basis j) (sl2Basis ⟨1, by decide⟩) +
          w.2.2 * T (sl2Basis i) (sl2Basis j) (sl2Basis ⟨2, by decide⟩) = 0
      have hTb : ∀ a b d : Fin 3, T (sl2Basis a) (sl2Basis b) (sl2Basis d) = 0 := sl2K_sym_basis
      rw [hTb, hTb, hTb,
          Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
    have hT2 : ∀ i : Fin 3, ∀ v w, T (sl2Basis i) v w = 0 := by
      intro i v w
      conv_lhs => rw [sl2_decomp v]
      rw [hT_add2, hT_add2, hT_smul2, hT_smul2, hT_smul2]
      change v.1 * T (sl2Basis i) (sl2Basis ⟨0, by decide⟩) w +
          v.2.1 * T (sl2Basis i) (sl2Basis ⟨1, by decide⟩) w +
          v.2.2 * T (sl2Basis i) (sl2Basis ⟨2, by decide⟩) w = 0
      rw [hT3, hT3, hT3, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
    intro u v w
    change T u v w = 0
    conv_lhs => rw [sl2_decomp u]
    rw [hT_add1, hT_add1, hT_smul1, hT_smul1, hT_smul1]
    change u.1 * T (sl2Basis ⟨0, by decide⟩) v w +
        u.2.1 * T (sl2Basis ⟨1, by decide⟩) v w +
        u.2.2 * T (sl2Basis ⟨2, by decide⟩) v w = 0
    rw [hT2, hT2, hT2, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
  have h2 := h_alt x y x
  have hmul : ((1 : ℚ) + 1) * sl2K (sl2B x y) x = 0 := by
    rw [Rat.add_mul, Rat.one_mul]; exact h2
  have h11 : (1 : ℚ) + 1 = 2 := by rw [Rat.add_def]; rfl
  have h2ne : ((1 : ℚ) + 1) ≠ 0 := by
    intro h; rw [h11] at h
    exact absurd (congrArg Rat.num h) (by decide)
  have hhalf := congrArg (((1 : ℚ) + 1)⁻¹ * ·) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul, Rat.mul_zero] at hhalf
  exact hhalf

private def cartan3Cochain : CECochain sl2Alg (trivialMod sl2Alg ratSpace) 3 where
  toFun xs :=
    sl2TraceForm (sl2Bracket (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)) (xs ⟨2, by decide⟩)
  map_add i xs a b := by
    match i with
    | ⟨0, _⟩ =>
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simp only [finUpdate, h1, h2, ↓reduceIte]
      exact (congrArg (fun u => sl2K u _) (sl2B_add_left a b _)).trans
        (sl2K_add_left _ _ _)
    | ⟨1, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, h0, h2, ↓reduceIte]
      exact (congrArg (fun u => sl2K u _) (sl2B_add_right _ a b)).trans
        (sl2K_add_left _ _ _)
    | ⟨2, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      simp only [finUpdate, h0, h1, ↓reduceIte]
      exact sl2K_add_right _ a b
  map_smul i xs c a := by
    match i with
    | ⟨0, _⟩ =>
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩ := by decide
      simp only [finUpdate, h1, h2, ↓reduceIte]
      exact (congrArg (fun u => sl2K u _) (sl2B_smul_left c a _)).trans
        (sl2K_smul_left c _ _)
    | ⟨1, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      have h2 : (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide
      simp only [finUpdate, h0, h2, ↓reduceIte]
      exact (congrArg (fun u => sl2K u _) (sl2B_smul_right c _ a)).trans
        (sl2K_smul_left c _ _)
    | ⟨2, _⟩ =>
      have h0 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      have h1 : (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
      simp only [finUpdate, h0, h1, ↓reduceIte]
      exact sl2K_smul_right c _ a
  map_alt xs i j hij hxy := by
    have hcases : xs ⟨0, by decide⟩ = xs ⟨1, by decide⟩ ∨
        xs ⟨0, by decide⟩ = xs ⟨2, by decide⟩ ∨
        xs ⟨1, by decide⟩ = xs ⟨2, by decide⟩ := by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl hxy
      | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inl hxy)
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inl hxy.symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inr hxy)
      | ⟨2, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl hxy.symm)
      | ⟨2, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr hxy.symm)
      | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
    let x0 : rat3Space.Carrier := xs ⟨0, by decide⟩
    let x1 : rat3Space.Carrier := xs ⟨1, by decide⟩
    let x2 : rat3Space.Carrier := xs ⟨2, by decide⟩
    change sl2K (sl2B x0 x1) x2 = 0
    rcases hcases with h01 | h02 | h12
    · have h01' : x0 = x1 := h01
      rw [h01', sl2B_self, sl2K_zero_left]
    · have h02' : x0 = x2 := h02
      rw [h02']
      exact sl2K_invar_zero x2 x1
    · have h12' : x1 = x2 := h12
      rw [h12', sl2B_antisymm x0 x2, sl2K_neg_left, sl2K_invar_zero, Rat.neg_zero]

private theorem cartan3Cochain_cocycle : IsCECocycle cartan3Cochain := by
  intro xs
  exact ce4_sl2_eq_zero (ceDiff cartan3Cochain) xs

private theorem cartan3Cochain_not_coboundary :
    ¬ Cohomologous cartan3Cochain (zeroCochain sl2Alg (trivialMod sl2Alg ratSpace) 3) := by
  rintro ⟨η, hη⟩
  let e : sl2Alg.V.Carrier := sl2E
  let f : sl2Alg.V.Carrier := sl2F
  let h_ : sl2Alg.V.Carrier := sl2H
  have h := hη (vec3 e f h_)
  rw [ceDiffFun_deg2] at h
  let etaQ (u v : rat3Space.Carrier) : ℚ := η.toFun (vec2 u v)
  change sl2K (sl2B sl2E sl2F) sl2H + -(0 : ℚ) =
    (0 + -(0 : ℚ) + 0) + (-(etaQ (sl2B sl2E sl2F) sl2H) +
      etaQ (sl2B sl2E sl2H) sl2F +
      -(etaQ (sl2B sl2F sl2H) sl2E)) at h
  have hval : sl2K (sl2B sl2E sl2F) sl2H = 2 := by
    rw [sl2B_EF]; unfold sl2K sl2TraceForm sl2H
    rw [Rat.zero_mul, Rat.add_zero, Rat.one_mul, Rat.mul_one, Rat.zero_add]
  rw [hval, sl2B_EF, sl2B_EH, sl2B_FH] at h
  have h1 : etaQ sl2H sl2H = 0 := cochain2_self η h_
  have h2 : etaQ (rat3Space.smul (-2) sl2E) sl2F = (-2 : ℚ) * etaQ sl2E sl2F :=
    cochain2_smul_left η (-2) e f
  have h3 : etaQ (rat3Space.smul 2 sl2F) sl2E = (2 : ℚ) * etaQ sl2F sl2E :=
    cochain2_smul_left η 2 f e
  have h4 : etaQ sl2F sl2E = -(etaQ sl2E sl2F) :=
    cochain2_antisymm η f e
  rw [h1, h2, h3, h4] at h
  have hrhs : (0 + -(0 : ℚ) + 0) + (-(0 : ℚ) + (-2 : ℚ) * etaQ sl2E sl2F +
      -((2 : ℚ) * -(etaQ sl2E sl2F))) = 0 := by
    have ha : -((2 : ℚ) * -(etaQ sl2E sl2F)) = (2 : ℚ) * etaQ sl2E sl2F := by
      rw [Rat.mul_neg, Rat.neg_neg]
    have hb : (-2 : ℚ) * etaQ sl2E sl2F + (2 : ℚ) * etaQ sl2E sl2F = 0 := by
      rw [← Rat.add_mul, Rat.neg_add_cancel, Rat.zero_mul]
    rw [ha]
    simp only [Rat.neg_zero, Rat.add_zero, Rat.zero_add]
    exact hb
  rw [hrhs, Rat.neg_zero, Rat.add_zero] at h
  exact absurd (congrArg Rat.num h) (by decide)

private theorem part56_sl2_witness :
    ∃ (h_add : ∀ x y z, sl2Bracket (rat3Space.add x y) z =
          rat3Space.add (sl2Bracket x z) (sl2Bracket y z))
      (h_add_r : ∀ x y z, sl2Bracket x (rat3Space.add y z) =
          rat3Space.add (sl2Bracket x y) (sl2Bracket x z))
      (h_smul : ∀ c x y, sl2Bracket (rat3Space.smul c x) y =
          rat3Space.smul c (sl2Bracket x y))
      (h_self : ∀ x, sl2Bracket x x = rat3Space.zero)
      (h_jac : ∀ x y z,
          rat3Space.add (rat3Space.add (sl2Bracket x (sl2Bracket y z))
            (sl2Bracket y (sl2Bracket z x))) (sl2Bracket z (sl2Bracket x y)) =
          rat3Space.zero),
      let sl2 : LieAlg := {
        V := rat3Space
        bracket := sl2Bracket
        bracket_add_left := h_add
        bracket_add_right := h_add_r
        bracket_smul_left := h_smul
        bracket_self := h_self
        jacobi := h_jac
      }
      (∃ L : SkeletalLieNAlg sl2 (trivialMod sl2 ratSpace) 2,
        (∀ xs : Fin 3 → ℚ × ℚ × ℚ,
          L.bracket.toFun xs =
            sl2TraceForm (sl2Bracket (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩))
              (xs ⟨2, by decide⟩)) ∧
        ¬ Cohomologous L.bracket (zeroCochain sl2 (trivialMod sl2 ratSpace) 3)) ∧
      (∀ ω : CECochain sl2 (trivialMod sl2 zeroSpace) 4,
        Cohomologous ω (zeroCochain sl2 (trivialMod sl2 zeroSpace) 4)) ∧
      (∃ L₁ L₂ : GeneralSkeletalLie3Alg sl2 (trivialMod sl2 ratSpace) (trivialMod sl2 zeroSpace),
        ¬ Nonempty (GeneralLie3Iso L₁ L₂)) := by
  refine ⟨sl2B_add_left, sl2B_add_right, sl2B_smul_left, sl2B_self, sl2B_jacobi, ?_, ?_, ?_⟩
  · refine ⟨{ bracket := cartan3Cochain, jacobi := cartan3Cochain_cocycle },
            fun _ => rfl, cartan3Cochain_not_coboundary⟩
  · intro ω
    refine ⟨zeroCochain sl2Alg (trivialMod sl2Alg zeroSpace) 3, ?_⟩
    intro xs
    rfl
  · let L₁ : GeneralSkeletalLie3Alg sl2Alg (trivialMod sl2Alg ratSpace)
        (trivialMod sl2Alg zeroSpace) := {
      ell3 := cartan3Cochain
      ell3_cocycle := cartan3Cochain_cocycle
      ell4 := zeroCochain sl2Alg (trivialMod sl2Alg zeroSpace) 4
    }
    let L₂ : GeneralSkeletalLie3Alg sl2Alg (trivialMod sl2Alg ratSpace)
        (trivialMod sl2Alg zeroSpace) := {
      ell3 := zeroCochain sl2Alg (trivialMod sl2Alg ratSpace) 3
      ell3_cocycle := fun xs => ceDiffFun_zero 3 xs
      ell4 := zeroCochain sl2Alg (trivialMod sl2Alg zeroSpace) 4
    }
    refine ⟨L₁, L₂, ?_⟩
    rintro ⟨φ⟩
    exact cartan3Cochain_not_coboundary ⟨φ.f2, φ.compat3⟩

end OMA.P_mo_360643

theorem OMA.solution : type_of% @OMA.S_mo_360643.main :=
  ⟨OMA.P_mo_360643.part1_ce_complex,
   OMA.P_mo_360643.part2_extensions,
   OMA.P_mo_360643.part3_higher_lie_n,
   OMA.P_mo_360643.part4_crossed_modules,
   OMA.P_mo_360643.part56_sl2_witness⟩
