import OMAStatements.S_mo_299211
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_299211

namespace OMA.P_mo_299211

/-! ## Part 1: Graded Rational Cohomology Algebras & Lefschetz Theory -/

lemma qga_add_zero (A : QGradedAlg) {k : Nat} (x : A.H k) :
    A.add x (A.zero k) = x := by
  rw [A.add_comm, A.zero_add]

lemma qga_add_right_neg (A : QGradedAlg) {k : Nat} (x : A.H k) :
    A.add x (A.neg x) = A.zero k := by
  rw [A.add_comm, A.add_left_neg]

lemma qga_add_sub_cancel (A : QGradedAlg) {k : Nat} (x y : A.H k) :
    A.add (A.add x (A.neg y)) y = x := by
  rw [A.add_assoc, A.add_left_neg, qga_add_zero]

lemma qga_add_cancel_right (A : QGradedAlg) {k : Nat} {x y z : A.H k}
    (h : A.add x z = A.add y z) : x = y := by
  have h1 := congrArg (fun t => A.add t (A.neg z)) h
  rw [A.add_assoc, A.add_assoc, qga_add_right_neg, qga_add_zero, qga_add_zero] at h1
  exact h1

lemma qga_zero_cup (A : QGradedAlg) {p q : Nat} (z : A.H q) :
    A.cup (A.zero p) z = A.zero (p + q) := by
  have h : A.add (A.cup (A.zero p) z) (A.cup (A.zero p) z) =
      A.add (A.zero (p + q)) (A.cup (A.zero p) z) := by
    rw [← A.cup_add_left, A.zero_add, A.zero_add]
  exact qga_add_cancel_right A h

lemma qga_cast_add (A : QGradedAlg) {k1 k2 : Nat} (h : k1 = k2) (x y : A.H k1) :
    cast (congrArg A.H h) (A.add x y) =
      A.add (cast (congrArg A.H h) x) (cast (congrArg A.H h) y) := by
  subst h
  rfl

lemma qga_cast_zero (A : QGradedAlg) {k1 k2 : Nat} (h : k1 = k2) :
    cast (congrArg A.H h) (A.zero k1) = A.zero k2 := by
  subst h
  rfl

lemma qga_cast_cast (A : QGradedAlg) {k1 k2 k3 : Nat} (h1 : k1 = k2) (h2 : k2 = k3)
    (x : A.H k1) :
    cast (congrArg A.H h2) (cast (congrArg A.H h1) x) =
      cast (congrArg A.H (h1.trans h2)) x := by
  subst h1
  subst h2
  rfl

lemma qga_cast_rfl (A : QGradedAlg) {k : Nat} (h : k = k) (x : A.H k) :
    cast (congrArg A.H h) x = x := rfl

lemma qga_cast_inj (A : QGradedAlg) {k1 k2 : Nat} (h : k1 = k2) {x y : A.H k1}
    (hxy : cast (congrArg A.H h) x = cast (congrArg A.H h) y) : x = y := by
  subst h
  exact hxy

lemma qga_cup_cast_left (A : QGradedAlg) {p1 p2 q : Nat} (h : p1 = p2)
    (x : A.H p1) (z : A.H q) :
    A.cup (cast (congrArg A.H h) x) z =
      cast (congrArg A.H (congrArg (· + q) h)) (A.cup x z) := by
  subst h
  rfl

lemma lefschetzPow_add (A : QGradedAlg) (L : A.H 2) (m : Nat) {k : Nat}
    (x y : A.H k) :
    lefschetzPow A L m (A.add x y) =
      A.add (lefschetzPow A L m x) (lefschetzPow A L m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [lefschetzPow]
    rw [ih, A.cup_add_left, qga_cast_add A (by omega)]

lemma lefschetzPow_zero_elem (A : QGradedAlg) (L : A.H 2) (m : Nat) (k : Nat) :
    lefschetzPow A L m (A.zero k) = A.zero (k + 2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [lefschetzPow]
    rw [ih, qga_zero_cup, qga_cast_zero A (by omega)]

lemma lefschetzPow_neg (A : QGradedAlg) (L : A.H 2) (m : Nat) {k : Nat}
    (x : A.H k) :
    lefschetzPow A L m (A.neg x) = A.neg (lefschetzPow A L m x) := by
  apply qga_add_cancel_right A (z := lefschetzPow A L m x)
  rw [← lefschetzPow_add, A.add_left_neg, lefschetzPow_zero_elem, A.add_left_neg]

lemma lefschetzPow_congr (A : QGradedAlg) (L : A.H 2) {m1 m2 k : Nat} (hm : m1 = m2)
    (a : A.H k) :
    cast (congrArg A.H (by rw [hm])) (lefschetzPow A L m1 a) = lefschetzPow A L m2 a := by
  subst hm
  rfl

lemma lefschetzPow_cup_L (A : QGradedAlg) (L : A.H 2) (m : Nat) {k : Nat}
    (a : A.H k) :
    lefschetzPow A L m (A.cup a L) =
      cast (congrArg A.H (by omega : k + 2 * (m + 1) = (k + 2) + 2 * m))
        (lefschetzPow A L (m + 1) a) := by
  induction m with
  | zero =>
    dsimp only [lefschetzPow]
    rw [qga_cast_cast, qga_cast_rfl] <;> omega
  | succ m ih =>
    dsimp only [lefschetzPow]
    rw [ih, qga_cup_cast_left, qga_cast_cast, qga_cast_cast]
    · rfl
    all_goals omega

lemma part1a (A : QGradedAlg) (N : Nat) (L : A.H 2)
    (hHL : SatisfiesHardLefschetz A N L) :
    ∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
      ∃ b : A.H (k + 2), ∃ a : A.H k,
        IsPrimitive A N L (k + 2) b ∧
        x = A.add b (A.cup a L) ∧
        ∀ b' : A.H (k + 2), ∀ a' : A.H k,
          IsPrimitive A N L (k + 2) b' →
          x = A.add b' (A.cup a' L) →
          b' = b ∧ a' = a := by
  intro k hk x
  have hkN : k ≤ N := by omega
  obtain ⟨hInj, hSurj⟩ := hHL k hkN
  set m := N - (k + 2) + 1
  have hm1 : m + 1 = N - k := by omega
  have hdim : (k + 2) + 2 * m = k + 2 * (N - k) := by omega
  set z : A.H (k + 2 * (N - k)) :=
    cast (congrArg A.H hdim) (lefschetzPow A L m x)
  obtain ⟨a, ha⟩ := hSurj z
  set b : A.H (k + 2) := A.add x (A.neg (A.cup a L))
  have h_cup_eq : lefschetzPow A L m (A.cup a L) = lefschetzPow A L m x := by
    have h1 := lefschetzPow_cup_L A L m a
    have ha' : cast (congrArg A.H (by rw [hm1] : k + 2 * (N - k) = k + 2 * (m + 1)))
        (lefschetzPow A L (N - k) a) = lefschetzPow A L (m + 1) a :=
      lefschetzPow_congr A L hm1.symm a
    have h2 : cast (congrArg A.H (by omega : k + 2 * (N - k) = (k + 2) + 2 * m))
        (lefschetzPow A L (N - k) a) = lefschetzPow A L m (A.cup a L) := by
      rw [h1, ← ha', qga_cast_cast] <;> omega
    rw [← h2, ha]
    dsimp only [z]
    rw [qga_cast_cast A hdim hdim.symm, qga_cast_rfl A (hdim.trans hdim.symm)]
  have hb_prim : IsPrimitive A N L (k + 2) b := by
    refine ⟨hk, ?_⟩
    dsimp only [b, m]
    rw [lefschetzPow_add, lefschetzPow_neg, h_cup_eq, qga_add_right_neg]
  have hx_eq : x = A.add b (A.cup a L) := by
    dsimp only [b]
    rw [qga_add_sub_cancel]
  refine ⟨b, a, hb_prim, hx_eq, ?_⟩
  intro b' a' hb'_prim hx'
  have h_apply : lefschetzPow A L m (A.cup a' L) = lefschetzPow A L m x := by
    have htmp := congrArg (lefschetzPow A L m) hx'
    rw [lefschetzPow_add, hb'_prim.2, A.zero_add] at htmp
    exact htmp.symm
  have h_cup_a' : lefschetzPow A L m (A.cup a' L) = lefschetzPow A L m (A.cup a L) :=
    h_apply.trans h_cup_eq.symm
  have h_pow_a' : lefschetzPow A L (N - k) a' = lefschetzPow A L (N - k) a := by
    have h1 := lefschetzPow_cup_L A L m a'
    have h2 := lefschetzPow_cup_L A L m a
    rw [h1, h2] at h_cup_a'
    have h_eq1 := qga_cast_inj A (by omega : k + 2 * (m + 1) = (k + 2) + 2 * m) h_cup_a'
    have h_eq2 : cast (congrArg A.H (by rw [hm1] : k + 2 * (N - k) = k + 2 * (m + 1)))
        (lefschetzPow A L (N - k) a') =
      cast (congrArg A.H (by rw [hm1] : k + 2 * (N - k) = k + 2 * (m + 1)))
        (lefschetzPow A L (N - k) a) := by
      rw [lefschetzPow_congr A L hm1.symm a', lefschetzPow_congr A L hm1.symm a]
      exact h_eq1
    exact qga_cast_inj A (by rw [hm1] : k + 2 * (N - k) = k + 2 * (m + 1)) h_eq2
  have ha'_eq : a' = a := hInj a' a h_pow_a'
  have hb'_eq : b' = b := by
    apply qga_add_cancel_right A (z := A.cup a L)
    rw [← hx_eq]
    rw [ha'_eq] at hx'
    exact hx'.symm
  exact ⟨hb'_eq, ha'_eq⟩

lemma part1b (A : QGradedAlg) (N : Nat) (L : A.H 2)
    (hHL : SatisfiesHardLefschetz A N L)
    (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
    (iPull : ∀ k, A.H k → Y_H k)
    (iPush : ∀ k, Y_H k → A.H (k + 2))
    (jPull : ∀ k, A.H k → U_H k)
    (h_low : ∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k)
    (h_exact : ∀ k (x : A.H (k + 2)),
      jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x)
    (h_proj : ∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L)
    (h_weak : ∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) :
    ∀ k, k ≤ N → ∀ b : A.H k,
      IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k := by
  intro k hk b hb_prim hb_ker
  cases k with
  | zero => exact h_low 0 (by omega) b hb_ker
  | succ k1 =>
    cases k1 with
    | zero => exact h_low 1 (by omega) b hb_ker
    | succ k' =>
      obtain ⟨y, hy⟩ := (h_exact k' b).1 hb_ker
      obtain ⟨a, ha⟩ := h_weak k' hk y
      have hb_cup : b = A.cup a L := by
        rw [← hy, ← ha, h_proj]
      have h0_prim : IsPrimitive A N L (k' + 2) (A.zero (k' + 2)) := by
        refine ⟨hk, ?_⟩
        exact lefschetzPow_zero_elem A L (N - (k' + 2) + 1) (k' + 2)
      obtain ⟨_, _, _, _, huniq⟩ := part1a A N L hHL k' hk b
      have h1 := huniq b (A.zero k') hb_prim (by rw [qga_zero_cup, qga_add_zero])
      have h2 := huniq (A.zero (k' + 2)) a h0_prim (by rw [A.zero_add, hb_cup])
      rw [h1.1, ← h2.1]

/-! ## Part 2a, 2b, 2d, 2e: Geometry of `Q_4` and `Y` -/

lemma part2a : ∀ x : Fin 6 → Rat, onQ4 x → ∃ i : Fin 6, q4Grad x i ≠ 0 := by
  rintro x ⟨⟨i, hi⟩, _⟩
  fin_cases i
  · exact ⟨5, hi⟩
  · exact ⟨4, hi⟩
  · exact ⟨3, hi⟩
  · exact ⟨2, hi⟩
  · exact ⟨1, hi⟩
  · exact ⟨0, hi⟩

lemma part2b : onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0 := by
  refine ⟨⟨⟨⟨(0 : Fin 6), by norm_num [ySingPt]⟩, by norm_num [q4Form, ySingPt]⟩, rfl⟩, ?_⟩
  intro i
  fin_cases i <;> rfl

lemma part2d :
    (∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧ uToAffine (affineToU u) = u) ∧
    (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x) := by
  constructor
  · intro u
    refine ⟨⟨⟨⟨(5 : Fin 6), ?_⟩, ?_⟩, ?_⟩, rfl, ?_⟩
    · norm_num [affineToU]
    · dsimp only [q4Form, affineToU]
      ring
    · norm_num [affineToU]
    · funext i
      fin_cases i <;> simp [uToAffine, affineToU]
  · intro x ⟨⟨_, hq⟩, _⟩ hx5
    have h0 : x 0 = -(x 1 * x 4 + x 2 * x 3) := by
      dsimp only [q4Form] at hq
      rw [hx5, mul_one] at hq
      linarith
    funext i
    fin_cases i <;> simp [affineToU, uToAffine, hx5, h0]

lemma part2e :
    (∀ x, onP1 x → onY x) ∧
    (∀ x, onP2 x → onY x) ∧
    (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
    (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
    (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
    (∀ x, ¬ (onP2 x ∧ onP1Dual x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x ⟨hq, _, _, hx5⟩; exact ⟨hq, hx5⟩
  · intro x ⟨hq, _, _, hx5⟩; exact ⟨hq, hx5⟩
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx2, hx5⟩, ⟨_, hx0, hx2', hx4⟩⟩
      have hx3 : x 3 ≠ 0 := by
        fin_cases i
        · exact absurd hx0 hi
        · exact absurd hx1 hi
        · exact absurd hx2 hi
        · exact hi
        · exact absurd hx4 hi
        · exact absurd hx5 hi
      refine ⟨x 3, hx3, ?_⟩
      funext j
      fin_cases j <;> simp [hx0, hx1, hx2, hx4, hx5]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨⟨⟨(3 : Fin 6), ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨(3 : Fin 6), ?_⟩, ?_⟩, ?_⟩⟩ <;>
        simp [q4Form, ht]
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx3, hx5⟩, ⟨_, hx0, hx3', hx4⟩⟩
      have hx2 : x 2 ≠ 0 := by
        fin_cases i
        · exact absurd hx0 hi
        · exact absurd hx1 hi
        · exact hi
        · exact absurd hx3 hi
        · exact absurd hx4 hi
        · exact absurd hx5 hi
      refine ⟨x 2, hx2, ?_⟩
      funext j
      fin_cases j <;> simp [hx0, hx1, hx3, hx4, hx5]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨⟨⟨(2 : Fin 6), ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨(2 : Fin 6), ?_⟩, ?_⟩, ?_⟩⟩ <;>
        simp [q4Form, ht]
  · rintro x ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx2, hx5⟩, ⟨_, hx0, hx3, hx4⟩⟩
    fin_cases i
    · exact hi hx0
    · exact hi hx1
    · exact hi hx2
    · exact hi hx3
    · exact hi hx4
    · exact hi hx5
  · rintro x ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx3, hx5⟩, ⟨_, hx0, hx2, hx4⟩⟩
    fin_cases i
    · exact hi hx0
    · exact hi hx1
    · exact hi hx2
    · exact hi hx3
    · exact hi hx4
    · exact hi hx5

/-! ## Part 2c: Irreducibility of `poly5Y` in `ℚ[x_0, x_1, x_2, x_3, x_4]` -/

structure Mon5 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq

def Mon5.add (m1 m2 : Mon5) : Mon5 :=
  ⟨m1.a + m2.a, m1.b + m2.b, m1.c + m2.c, m1.d + m2.d, m1.e + m2.e⟩

def Mon5.deg (m : Mon5) : Nat := m.a + m.b + m.c + m.d + m.e

def coeffM (P : Poly5) (m : Mon5) : Rat :=
  P.coeff m.a m.b m.c m.d m.e

def Mon5.rank (w : Mon5) (B : Nat) (m : Mon5) : Nat :=
  let wm := w.a * m.a + w.b * m.b + w.c * m.c + w.d * m.d + w.e * m.e
  ((((wm * B + m.a) * B + m.b) * B + m.c) * B + m.d) * B + m.e

lemma mon5_rank_add (w : Mon5) (B : Nat) (m1 m2 : Mon5) :
    Mon5.rank w B (Mon5.add m1 m2) = Mon5.rank w B m1 + Mon5.rank w B m2 := by
  dsimp only [Mon5.rank, Mon5.add]
  ring

lemma mon5_rank_inj (w : Mon5) (B : Nat) (m1 m2 : Mon5)
    (h1 : m1.deg < B) (h2 : m2.deg < B)
    (hr : Mon5.rank w B m1 = Mon5.rank w B m2) : m1 = m2 := by
  dsimp only [Mon5.deg] at h1 h2
  dsimp only [Mon5.rank] at hr
  have ha1 : m1.a < B := by omega
  have hb1 : m1.b < B := by omega
  have hc1 : m1.c < B := by omega
  have hd1 : m1.d < B := by omega
  have he1 : m1.e < B := by omega
  have ha2 : m2.a < B := by omega
  have hb2 : m2.b < B := by omega
  have hc2 : m2.c < B := by omega
  have hd2 : m2.d < B := by omega
  have he2 : m2.e < B := by omega
  have step : ∀ x y r1 r2 : Nat, r1 < B → r2 < B → x * B + r1 = y * B + r2 →
      x = y ∧ r1 = r2 := by
    intro x y r1 r2 hr1 hr2 hxy
    have hmod : (x * B + r1) % B = (y * B + r2) % B := congrArg (· % B) hxy
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
    have hdiv : (x * B + r1) / B = (y * B + r2) / B := congrArg (· / B) hxy
    have hB0 : 0 < B := by omega
    rw [Nat.add_comm (x * B) r1, Nat.add_comm (y * B) r2,
        Nat.add_mul_div_right _ _ hB0, Nat.add_mul_div_right _ _ hB0,
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, Nat.zero_add, Nat.zero_add] at hdiv
    exact ⟨hdiv, hmod⟩
  obtain ⟨hr4, he⟩ := step _ _ m1.e m2.e he1 he2 hr
  obtain ⟨hr3, hd⟩ := step _ _ m1.d m2.d hd1 hd2 hr4
  obtain ⟨hr2, hc⟩ := step _ _ m1.c m2.c hc1 hc2 hr3
  obtain ⟨hr1, hb⟩ := step _ _ m1.b m2.b hb1 hb2 hr2
  obtain ⟨_, ha⟩ := step _ _ m1.a m2.a ha1 ha2 hr1
  cases m1; cases m2
  simp only at ha hb hc hd he
  subst ha hb hc hd he
  rfl

lemma mon5_rank_weight_le (w : Mon5) (B : Nat) (m1 m2 : Mon5)
    (h1 : m1.deg < B) (h2 : m2.deg < B)
    (hr : Mon5.rank w B m1 ≤ Mon5.rank w B m2) :
    w.a * m1.a + w.b * m1.b + w.c * m1.c + w.d * m1.d + w.e * m1.e ≤
      w.a * m2.a + w.b * m2.b + w.c * m2.c + w.d * m2.d + w.e * m2.e := by
  dsimp only [Mon5.deg] at h1 h2
  dsimp only [Mon5.rank] at hr
  set w1 := w.a * m1.a + w.b * m1.b + w.c * m1.c + w.d * m1.d + w.e * m1.e
  set w2 := w.a * m2.a + w.b * m2.b + w.c * m2.c + w.d * m2.d + w.e * m2.e
  by_contra hgt
  have hw : w2 + 1 ≤ w1 := by omega
  have ha2' : m2.a < B := by omega
  have hb2' : m2.b < B := by omega
  have hc2' : m2.c < B := by omega
  have hd2' : m2.d < B := by omega
  have he2' : m2.e < B := by omega
  have step_lt : ∀ x y r : Nat, r < B → x < y → x * B + r < y * B := by
    intro x y r hr hxy
    have hmul : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B hxy
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have l1 : w2 * B + m2.a < (w2 + 1) * B := step_lt w2 (w2 + 1) m2.a ha2' (Nat.lt_succ_self w2)
  have l2 : (w2 * B + m2.a) * B + m2.b < (w2 + 1) * B * B := step_lt _ _ m2.b hb2' l1
  have l3 : ((w2 * B + m2.a) * B + m2.b) * B + m2.c < (w2 + 1) * B * B * B := step_lt _ _ m2.c hc2' l2
  have l4 : (((w2 * B + m2.a) * B + m2.b) * B + m2.c) * B + m2.d < (w2 + 1) * B * B * B * B :=
    step_lt _ _ m2.d hd2' l3
  have hlow : ((((w2 * B + m2.a) * B + m2.b) * B + m2.c) * B + m2.d) * B + m2.e <
      (w2 + 1) * B * B * B * B * B :=
    step_lt _ _ m2.e he2' l4
  have h1' : (w2 + 1) * B ≤ w1 * B := Nat.mul_le_mul_right B hw
  have h2' : (w2 + 1) * B * B ≤ (w1 * B + m1.a) * B :=
    Nat.mul_le_mul_right B (Nat.le_trans h1' (Nat.le_add_right _ _))
  have h3' : (w2 + 1) * B * B * B ≤ ((w1 * B + m1.a) * B + m1.b) * B :=
    Nat.mul_le_mul_right B (Nat.le_trans h2' (Nat.le_add_right _ _))
  have h4' : (w2 + 1) * B * B * B * B ≤ (((w1 * B + m1.a) * B + m1.b) * B + m1.c) * B :=
    Nat.mul_le_mul_right B (Nat.le_trans h3' (Nat.le_add_right _ _))
  have h5' : (w2 + 1) * B * B * B * B * B ≤
      ((((w1 * B + m1.a) * B + m1.b) * B + m1.c) * B + m1.d) * B :=
    Nat.mul_le_mul_right B (Nat.le_trans h4' (Nat.le_add_right _ _))
  have hhigh : (w2 + 1) * B * B * B * B * B ≤
      ((((w1 * B + m1.a) * B + m1.b) * B + m1.c) * B + m1.d) * B + m1.e :=
    Nat.le_trans h5' (Nat.le_add_right _ _)
  omega

lemma nat_max_exists (P : Nat → Prop) (R : Nat) (hbound : ∀ k, P k → k ≤ R)
    (hne : ∃ k, P k) : ∃ k0, P k0 ∧ ∀ k, P k → k ≤ k0 := by
  induction R with
  | zero =>
    obtain ⟨k, hk⟩ := hne
    have hk0 : k = 0 := by have := hbound k hk; omega
    subst hk0
    exact ⟨0, hk, fun j hj => by have := hbound j hj; omega⟩
  | succ R ih =>
    by_cases hR : P (R + 1)
    · exact ⟨R + 1, hR, hbound⟩
    · apply ih
      intro k hk
      have hle := hbound k hk
      by_cases heq : k = R + 1
      · subst heq; exact absurd hk hR
      · omega

lemma poly5_max_mon (P : Poly5) (w : Mon5) (B : Nat) (hB : P.degBound < B)
    (hne : ∃ m : Mon5, coeffM P m ≠ 0) :
    ∃ m0 : Mon5, coeffM P m0 ≠ 0 ∧
      ∀ m : Mon5, coeffM P m ≠ 0 → Mon5.rank w B m ≤ Mon5.rank w B m0 := by
  set mMax : Mon5 := ⟨P.degBound, P.degBound, P.degBound, P.degBound, P.degBound⟩
  set R : Nat := Mon5.rank w B mMax
  have hbound : ∀ r, (∃ m : Mon5, coeffM P m ≠ 0 ∧ Mon5.rank w B m = r) → r ≤ R := by
    rintro r ⟨m, hm, rfl⟩
    have hmdeg : m.deg ≤ P.degBound := by
      by_contra hgt
      exact hm (P.vanish m.a m.b m.c m.d m.e (by dsimp only [Mon5.deg] at hgt; omega))
    dsimp only [Mon5.deg] at hmdeg
    dsimp only [R, Mon5.rank, mMax]
    have ha : m.a ≤ P.degBound := by omega
    have hb : m.b ≤ P.degBound := by omega
    have hc : m.c ≤ P.degBound := by omega
    have hd : m.d ≤ P.degBound := by omega
    have he : m.e ≤ P.degBound := by omega
    have hw : w.a * m.a + w.b * m.b + w.c * m.c + w.d * m.d + w.e * m.e ≤
        w.a * P.degBound + w.b * P.degBound + w.c * P.degBound + w.d * P.degBound + w.e * P.degBound := by
      nlinarith
    have s2 := Nat.add_le_add (Nat.mul_le_mul_right B hw) ha
    have s3 := Nat.add_le_add (Nat.mul_le_mul_right B s2) hb
    have s4 := Nat.add_le_add (Nat.mul_le_mul_right B s3) hc
    have s5 := Nat.add_le_add (Nat.mul_le_mul_right B s4) hd
    exact Nat.add_le_add (Nat.mul_le_mul_right B s5) he
  obtain ⟨m1, hm1⟩ := hne
  obtain ⟨r0, ⟨m0, hm0, hr0⟩, hmax⟩ := nat_max_exists
    (fun r => ∃ m : Mon5, coeffM P m ≠ 0 ∧ Mon5.rank w B m = r)
    R hbound ⟨Mon5.rank w B m1, m1, hm1, rfl⟩
  refine ⟨m0, hm0, fun m hm => ?_⟩
  rw [hr0]
  exact hmax (Mon5.rank w B m) ⟨m, hm, rfl⟩

lemma sumRange_congr {f g : Nat → Rat} (n : Nat)
    (h : ∀ k, k ≤ n → f k = g k) : sumRange f n = sumRange g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]

lemma sumRange_zero {f : Nat → Rat} (n : Nat)
    (h : ∀ k, k ≤ n → f k = 0) : sumRange f n = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    dsimp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _), Rat.zero_add]

lemma sumRange_shift (g : Nat → Rat) (n : Nat) :
    sumRange (fun i => g (i + 1)) n + g 0 = sumRange g (n + 1) := by
  induction n with
  | zero =>
    dsimp only [sumRange]
    ring
  | succ n ih =>
    dsimp only [sumRange]
    have h1 : sumRange g n + g (n + 1) = sumRange g (n + 1) := rfl
    rw [h1, ← ih]
    ring

lemma sumRange_rev (f : Nat → Rat) (n : Nat) :
    sumRange f n = sumRange (fun i => f (n - i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift := sumRange_shift (fun i => f (n + 1 - i)) n
    have h1 : (fun i => f (n + 1 - (i + 1))) = (fun i => f (n - i)) := by
      funext i
      congr 1
      omega
    rw [h1, ← ih, Nat.sub_zero] at hshift
    exact hshift

lemma sumRange_swap_sub (f : Nat → Nat → Rat) (n : Nat) :
    sumRange (fun i => f i (n - i)) n = sumRange (fun j => f (n - j) j) n := by
  rw [sumRange_rev (fun i => f i (n - i)) n]
  apply sumRange_congr
  intro j hj
  have h : n - (n - j) = j := by omega
  rw [h]

lemma sumRange_single (f : Nat → Rat) (n k0 : Nat) (hk0 : k0 ≤ n)
    (hf : ∀ k, k ≤ n → k ≠ k0 → f k = 0) :
    sumRange f n = f k0 := by
  induction n with
  | zero =>
    have h0 : k0 = 0 := by omega
    subst h0
    rfl
  | succ n ih =>
    dsimp only [sumRange]
    by_cases hkn : k0 = n + 1
    · subst hkn
      rw [sumRange_zero n (fun k hk => hf k (by omega) (by omega)), Rat.zero_add]
    · rw [ih (by omega) (fun k hk hne => hf k (by omega) hne),
          hf (n + 1) (Nat.le_refl _) (Ne.symm hkn), Rat.add_zero]

lemma sumRange5_single (F : Nat → Nat → Nat → Nat → Nat → Rat) (mP m : Mon5)
    (ha : mP.a ≤ m.a) (hb : mP.b ≤ m.b) (hc : mP.c ≤ m.c) (hd : mP.d ≤ m.d) (he : mP.e ≤ m.e)
    (hF : ∀ a1 b1 c1 d1 e1,
      a1 ≤ m.a → b1 ≤ m.b → c1 ≤ m.c → d1 ≤ m.d → e1 ≤ m.e →
      (a1 ≠ mP.a ∨ b1 ≠ mP.b ∨ c1 ≠ mP.c ∨ d1 ≠ mP.d ∨ e1 ≠ mP.e) →
      F a1 b1 c1 d1 e1 = 0) :
    sumRange (fun a1 =>
      sumRange (fun b1 =>
        sumRange (fun c1 =>
          sumRange (fun d1 =>
            sumRange (fun e1 => F a1 b1 c1 d1 e1) m.e) m.d) m.c) m.b) m.a =
      F mP.a mP.b mP.c mP.d mP.e := by
  rw [sumRange_single _ m.a mP.a ha]
  · rw [sumRange_single _ m.b mP.b hb]
    · rw [sumRange_single _ m.c mP.c hc]
      · rw [sumRange_single _ m.d mP.d hd]
        · rw [sumRange_single _ m.e mP.e he]
          intro e1 he1 hne
          exact hF _ _ _ _ _ ha hb hc hd he1 (Or.inr (Or.inr (Or.inr (Or.inr hne))))
        · intro d1 hd1 hne
          apply sumRange_zero; intro e1 he1
          exact hF _ _ _ _ _ ha hb hc hd1 he1 (Or.inr (Or.inr (Or.inr (Or.inl hne))))
      · intro c1 hc1 hne
        apply sumRange_zero; intro d1 hd1
        apply sumRange_zero; intro e1 he1
        exact hF _ _ _ _ _ ha hb hc1 hd1 he1 (Or.inr (Or.inr (Or.inl hne)))
    · intro b1 hb1 hne
      apply sumRange_zero; intro c1 hc1
      apply sumRange_zero; intro d1 hd1
      apply sumRange_zero; intro e1 he1
      exact hF _ _ _ _ _ ha hb1 hc1 hd1 he1 (Or.inr (Or.inl hne))
  · intro a1 ha1 hne
    apply sumRange_zero; intro b1 hb1
    apply sumRange_zero; intro c1 hc1
    apply sumRange_zero; intro d1 hd1
    apply sumRange_zero; intro e1 he1
    exact hF _ _ _ _ _ ha1 hb1 hc1 hd1 he1 (Or.inl hne)

lemma poly5Mul_comm (P Q : Poly5) : poly5Eq (poly5Mul P Q) (poly5Mul Q P) := by
  intro a b c d e
  dsimp only [poly5Mul]
  rw [sumRange_swap_sub (fun a1 a2 =>
    sumRange (fun b1 => sumRange (fun c1 => sumRange (fun d1 => sumRange (fun e1 =>
      P.coeff a1 b1 c1 d1 e1 * Q.coeff a2 (b - b1) (c - c1) (d - d1) (e - e1)) e) d) c) b) a]
  apply sumRange_congr; intro a2 _
  rw [sumRange_swap_sub (fun b1 b2 =>
    sumRange (fun c1 => sumRange (fun d1 => sumRange (fun e1 =>
      P.coeff (a - a2) b1 c1 d1 e1 * Q.coeff a2 b2 (c - c1) (d - d1) (e - e1)) e) d) c) b]
  apply sumRange_congr; intro b2 _
  rw [sumRange_swap_sub (fun c1 c2 =>
    sumRange (fun d1 => sumRange (fun e1 =>
      P.coeff (a - a2) (b - b2) c1 d1 e1 * Q.coeff a2 b2 c2 (d - d1) (e - e1)) e) d) c]
  apply sumRange_congr; intro c2 _
  rw [sumRange_swap_sub (fun d1 d2 =>
    sumRange (fun e1 =>
      P.coeff (a - a2) (b - b2) (c - c2) d1 e1 * Q.coeff a2 b2 c2 d2 (e - e1)) e) d]
  apply sumRange_congr; intro d2 _
  rw [sumRange_swap_sub (fun e1 e2 =>
    P.coeff (a - a2) (b - b2) (c - c2) (d - d2) e1 * Q.coeff a2 b2 c2 d2 e2) e]
  apply sumRange_congr; intro e2 _
  exact Rat.mul_comm _ _

lemma poly5_deg_lt {P : Poly5} {B : Nat} (hB : P.degBound < B) {m : Mon5}
    (hm : coeffM P m ≠ 0) : m.deg < B := by
  by_contra hgt
  exact hm (P.vanish m.a m.b m.c m.d m.e (by dsimp only [Mon5.deg] at hgt; omega))

lemma poly5Mul_max_monomial (P Q : Poly5) (w : Mon5)
    (hP : ∃ m : Mon5, coeffM P m ≠ 0) (hQ : ∃ m : Mon5, coeffM Q m ≠ 0) :
    ∃ mP mQ : Mon5,
      coeffM P mP ≠ 0 ∧ coeffM Q mQ ≠ 0 ∧
      (∀ m : Mon5, coeffM P m ≠ 0 →
        w.a * m.a + w.b * m.b + w.c * m.c + w.d * m.d + w.e * m.e ≤
          w.a * mP.a + w.b * mP.b + w.c * mP.c + w.d * mP.d + w.e * mP.e) ∧
      (∀ m : Mon5, coeffM Q m ≠ 0 →
        w.a * m.a + w.b * m.b + w.c * m.c + w.d * m.d + w.e * m.e ≤
          w.a * mQ.a + w.b * mQ.b + w.c * mQ.c + w.d * mQ.d + w.e * mQ.e) ∧
      coeffM (poly5Mul P Q) (Mon5.add mP mQ) = coeffM P mP * coeffM Q mQ ∧
      coeffM (poly5Mul P Q) (Mon5.add mP mQ) ≠ 0 := by
  set B := P.degBound + Q.degBound + 1
  obtain ⟨mP, hmP, hmaxP⟩ := poly5_max_mon P w B (by omega) hP
  obtain ⟨mQ, hmQ, hmaxQ⟩ := poly5_max_mon Q w B (by omega) hQ
  have hmPdeg : mP.deg < B := poly5_deg_lt (by omega) hmP
  have hmQdeg : mQ.deg < B := poly5_deg_lt (by omega) hmQ
  have hmul : coeffM (poly5Mul P Q) (Mon5.add mP mQ) = coeffM P mP * coeffM Q mQ := by
    dsimp only [coeffM, poly5Mul, Mon5.add]
    rw [sumRange5_single _ mP ⟨mP.a + mQ.a, mP.b + mQ.b, mP.c + mQ.c, mP.d + mQ.d, mP.e + mQ.e⟩
      (Nat.le_add_right mP.a mQ.a) (Nat.le_add_right mP.b mQ.b)
      (Nat.le_add_right mP.c mQ.c) (Nat.le_add_right mP.d mQ.d)
      (Nat.le_add_right mP.e mQ.e)]
    · have hsub : (mP.a + mQ.a - mP.a = mQ.a) ∧ (mP.b + mQ.b - mP.b = mQ.b) ∧
          (mP.c + mQ.c - mP.c = mQ.c) ∧ (mP.d + mQ.d - mP.d = mQ.d) ∧
          (mP.e + mQ.e - mP.e = mQ.e) := by omega
      rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2]
    · intro a1 b1 c1 d1 e1 ha1 hb1 hc1 hd1 he1 hne
      by_contra hnz
      have hPnz : coeffM P ⟨a1, b1, c1, d1, e1⟩ ≠ 0 := by
        intro h0
        apply hnz
        dsimp only [coeffM] at h0
        rw [h0, Rat.zero_mul]
      have hQnz : coeffM Q ⟨mP.a + mQ.a - a1, mP.b + mQ.b - b1, mP.c + mQ.c - c1,
          mP.d + mQ.d - d1, mP.e + mQ.e - e1⟩ ≠ 0 := by
        intro h0
        apply hnz
        dsimp only [coeffM] at h0
        rw [h0, Rat.mul_zero]
      set u : Mon5 := ⟨a1, b1, c1, d1, e1⟩
      set v : Mon5 := ⟨mP.a + mQ.a - a1, mP.b + mQ.b - b1, mP.c + mQ.c - c1,
        mP.d + mQ.d - d1, mP.e + mQ.e - e1⟩
      have huv : Mon5.add u v = Mon5.add mP mQ := by
        dsimp only [Mon5.add, u, v]
        dsimp only at ha1 hb1 hc1 hd1 he1
        congr 1 <;> omega
      have hru : Mon5.rank w B u ≤ Mon5.rank w B mP := hmaxP u hPnz
      have hrv : Mon5.rank w B v ≤ Mon5.rank w B mQ := hmaxQ v hQnz
      have hrsum : Mon5.rank w B u + Mon5.rank w B v = Mon5.rank w B mP + Mon5.rank w B mQ := by
        rw [← mon5_rank_add, huv, mon5_rank_add]
      have hru_eq : Mon5.rank w B u = Mon5.rank w B mP := by omega
      have hu_eq : u = mP := mon5_rank_inj w B u mP (poly5_deg_lt (by omega) hPnz) hmPdeg hru_eq
      have ha1 : a1 = mP.a := congrArg Mon5.a hu_eq
      have hb1 : b1 = mP.b := congrArg Mon5.b hu_eq
      have hc1 : c1 = mP.c := congrArg Mon5.c hu_eq
      have hd1 : d1 = mP.d := congrArg Mon5.d hu_eq
      have he1 : e1 = mP.e := congrArg Mon5.e hu_eq
      rcases hne with h | h | h | h | h <;> omega
  refine ⟨mP, mQ, hmP, hmQ, ?_, ?_, hmul, ?_⟩
  · intro m hm
    exact mon5_rank_weight_le w B m mP (poly5_deg_lt (by omega) hm) hmPdeg (hmaxP m hm)
  · intro m hm
    exact mon5_rank_weight_le w B m mQ (poly5_deg_lt (by omega) hm) hmQdeg (hmaxQ m hm)
  · rw [hmul]
    exact mul_ne_zero hmP hmQ

lemma poly5_ne_zero_of_mul_poly5Y (P Q : Poly5)
    (h : poly5Eq (poly5Mul P Q) poly5Y) :
    (∃ m : Mon5, coeffM P m ≠ 0) ∧ (∃ m : Mon5, coeffM Q m ≠ 0) := by
  have h1 : (poly5Mul P Q).coeff 0 1 0 0 1 = 1 := by
    rw [h 0 1 0 0 1]
    simp [poly5Y]
  constructor
  · by_contra h0
    have hPall : ∀ a b c d e, P.coeff a b c d e = 0 := by
      intro a b c d e
      by_contra hne
      exact h0 ⟨⟨a, b, c, d, e⟩, hne⟩
    have hz : (poly5Mul P Q).coeff 0 1 0 0 1 = 0 := by
      dsimp only [poly5Mul]
      apply sumRange_zero; intro a1 _
      apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _
      apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _
      rw [hPall, Rat.zero_mul]
    rw [hz] at h1
    exact absurd h1 (by decide)
  · by_contra h0
    have hQall : ∀ a b c d e, Q.coeff a b c d e = 0 := by
      intro a b c d e
      by_contra hne
      exact h0 ⟨⟨a, b, c, d, e⟩, hne⟩
    have hz : (poly5Mul P Q).coeff 0 1 0 0 1 = 0 := by
      dsimp only [poly5Mul]
      apply sumRange_zero; intro a1 _
      apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _
      apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _
      rw [hQall, Rat.mul_zero]
    rw [hz] at h1
    exact absurd h1 (by decide)

lemma poly5_slice_mul_eq (P Q : Poly5) (k : Nat)
    (hQb : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → b = 0) :
    let Pk : Poly5 := {
      coeff := fun a b c d e => if b = 0 then P.coeff a k c d e else 0
      degBound := P.degBound
      vanish := by
        intro a b c d e hdeg
        split_ifs with hb
        · exact P.vanish a k c d e (by omega)
        · rfl
    }
    ∀ a c d e, (poly5Mul Pk Q).coeff a 0 c d e = (poly5Mul P Q).coeff a k c d e := by
  intro Pk a c d e
  dsimp only [poly5Mul]
  apply sumRange_congr; intro a1 _
  have hzero : ∀ b1, b1 ≤ k → b1 ≠ k →
      sumRange (fun c1 => sumRange (fun d1 => sumRange (fun e1 =>
        P.coeff a1 b1 c1 d1 e1 *
          Q.coeff (a - a1) (k - b1) (c - c1) (d - d1) (e - e1)) e) d) c = 0 := by
    intro b1 hb1 hne
    apply sumRange_zero; intro c1 _
    apply sumRange_zero; intro d1 _
    apply sumRange_zero; intro e1 _
    have hq0 : Q.coeff (a - a1) (k - b1) (c - c1) (d - d1) (e - e1) = 0 := by
      by_contra hqne
      have := hQb _ _ _ _ _ hqne
      omega
    rw [hq0, Rat.mul_zero]
  rw [sumRange_single _ k k (Nat.le_refl k) hzero]
  dsimp only [sumRange, Pk]
  simp only [↓reduceIte, Nat.sub_self, Nat.sub_zero]

lemma poly5_irr_aux (P Q : Poly5)
    (h : poly5Eq (poly5Mul P Q) poly5Y)
    (hQb : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → b = 0) :
    IsConstPoly5 Q := by
  have hQne : ∃ m : Mon5, coeffM Q m ≠ 0 := (poly5_ne_zero_of_mul_poly5Y P Q h).2
  let P1 : Poly5 := {
    coeff := fun a b c d e => if b = 0 then P.coeff a 1 c d e else 0
    degBound := P.degBound
    vanish := fun a b c d e hdeg => by
      split_ifs with hb
      · exact P.vanish a 1 c d e (by omega)
      · rfl
  }
  let P0 : Poly5 := {
    coeff := fun a b c d e => if b = 0 then P.coeff a 0 c d e else 0
    degBound := P.degBound
    vanish := fun a b c d e hdeg => by
      split_ifs with hb
      · exact P.vanish a 0 c d e (by omega)
      · rfl
  }
  have hP1Q : ∀ a b c d e, (poly5Mul P1 Q).coeff a b c d e =
      if (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) then 1 else 0 := by
    intro a b c d e
    by_cases hb : b = 0
    · subst hb
      rw [poly5_slice_mul_eq P Q 1 hQb a c d e, h a 1 c d e]
      simp [poly5Y]
    · have hzero : (poly5Mul P1 Q).coeff a b c d e = 0 := by
        dsimp only [poly5Mul]
        apply sumRange_zero; intro a1 _
        apply sumRange_zero; intro b1 hb1
        apply sumRange_zero; intro c1 _
        apply sumRange_zero; intro d1 _
        apply sumRange_zero; intro e1 _
        by_cases hb10 : b1 = 0
        · subst hb10
          have hq0 : Q.coeff (a - a1) (b - 0) (c - c1) (d - d1) (e - e1) = 0 := by
            by_contra hqne
            exact hb (hQb _ _ _ _ _ hqne)
          rw [hq0, Rat.mul_zero]
        · dsimp only [P1]
          rw [if_neg hb10, Rat.zero_mul]
      rw [hzero]
      split_ifs with hcond
      · exact absurd hcond.2.1 hb
      · rfl
  have hP0Q : ∀ a b c d e, (poly5Mul P0 Q).coeff a b c d e =
      if (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 0) then 1 else 0 := by
    intro a b c d e
    by_cases hb : b = 0
    · subst hb
      rw [poly5_slice_mul_eq P Q 0 hQb a c d e, h a 0 c d e]
      simp [poly5Y]
    · have hzero : (poly5Mul P0 Q).coeff a b c d e = 0 := by
        dsimp only [poly5Mul]
        apply sumRange_zero; intro a1 _
        apply sumRange_zero; intro b1 hb1
        apply sumRange_zero; intro c1 _
        apply sumRange_zero; intro d1 _
        apply sumRange_zero; intro e1 _
        by_cases hb10 : b1 = 0
        · subst hb10
          have hq0 : Q.coeff (a - a1) (b - 0) (c - c1) (d - d1) (e - e1) = 0 := by
            by_contra hqne
            exact hb (hQb _ _ _ _ _ hqne)
          rw [hq0, Rat.mul_zero]
        · dsimp only [P0]
          rw [if_neg hb10, Rat.zero_mul]
      rw [hzero]
      split_ifs with hcond
      · exact absurd hcond.2.1 hb
      · rfl
  have hP1ne : ∃ m : Mon5, coeffM P1 m ≠ 0 := by
    by_contra h0
    have hPall : ∀ a b c d e, P1.coeff a b c d e = 0 := by
      intro a b c d e; by_contra hne; exact h0 ⟨⟨a, b, c, d, e⟩, hne⟩
    have hz : (poly5Mul P1 Q).coeff 0 0 0 0 1 = 0 := by
      dsimp only [poly5Mul]
      apply sumRange_zero; intro a1 _; apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _; apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _; rw [hPall, Rat.zero_mul]
    rw [hP1Q 0 0 0 0 1] at hz
    simp at hz
  have hP0ne : ∃ m : Mon5, coeffM P0 m ≠ 0 := by
    by_contra h0
    have hPall : ∀ a b c d e, P0.coeff a b c d e = 0 := by
      intro a b c d e; by_contra hne; exact h0 ⟨⟨a, b, c, d, e⟩, hne⟩
    have hz : (poly5Mul P0 Q).coeff 0 0 1 1 0 = 0 := by
      dsimp only [poly5Mul]
      apply sumRange_zero; intro a1 _; apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _; apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _; rw [hPall, Rat.zero_mul]
    rw [hP0Q 0 0 1 1 0] at hz
    simp at hz
  have hQa : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → a = 0 := by
    obtain ⟨mP, mQ, _, _, _, hmaxQ, _, hnz⟩ :=
      poly5Mul_max_monomial P1 Q ⟨1, 0, 0, 0, 0⟩ hP1ne hQne
    dsimp only [coeffM, Mon5.add] at hnz
    rw [hP1Q] at hnz
    have hmQa : mQ.a = 0 := by
      split_ifs at hnz with hc
      · omega
      · exact absurd rfl hnz
    intro a b c d e hne
    have hle := hmaxQ ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega
  have hQc : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → c = 0 := by
    obtain ⟨mP, mQ, _, _, _, hmaxQ, _, hnz⟩ :=
      poly5Mul_max_monomial P1 Q ⟨0, 0, 1, 0, 0⟩ hP1ne hQne
    dsimp only [coeffM, Mon5.add] at hnz
    rw [hP1Q] at hnz
    have hmQc : mQ.c = 0 := by
      split_ifs at hnz with hc
      · omega
      · exact absurd rfl hnz
    intro a b c d e hne
    have hle := hmaxQ ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega
  have hQd : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → d = 0 := by
    obtain ⟨mP, mQ, _, _, _, hmaxQ, _, hnz⟩ :=
      poly5Mul_max_monomial P1 Q ⟨0, 0, 0, 1, 0⟩ hP1ne hQne
    dsimp only [coeffM, Mon5.add] at hnz
    rw [hP1Q] at hnz
    have hmQd : mQ.d = 0 := by
      split_ifs at hnz with hc
      · omega
      · exact absurd rfl hnz
    intro a b c d e hne
    have hle := hmaxQ ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega
  have hQe : ∀ a b c d e, Q.coeff a b c d e ≠ 0 → e = 0 := by
    obtain ⟨mP, mQ, _, _, _, hmaxQ, _, hnz⟩ :=
      poly5Mul_max_monomial P0 Q ⟨0, 0, 0, 0, 1⟩ hP0ne hQne
    dsimp only [coeffM, Mon5.add] at hnz
    rw [hP0Q] at hnz
    have hmQe : mQ.e = 0 := by
      split_ifs at hnz with hc
      · omega
      · exact absurd rfl hnz
    intro a b c d e hne
    have hle := hmaxQ ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega
  intro a b c d e hdeg
  by_contra hne
  have ha := hQa a b c d e hne
  have hb := hQb a b c d e hne
  have hc := hQc a b c d e hne
  have hd := hQd a b c d e hne
  have he := hQe a b c d e hne
  omega

lemma part2c : ∀ P Q : Poly5, poly5Eq (poly5Mul P Q) poly5Y → IsConstPoly5 P ∨ IsConstPoly5 Q := by
  intro P Q h
  obtain ⟨hPne, hQne⟩ := poly5_ne_zero_of_mul_poly5Y P Q h
  obtain ⟨mP, mQ, _, _, hmaxP, hmaxQ, _, hnz⟩ :=
    poly5Mul_max_monomial P Q ⟨0, 1, 0, 0, 0⟩ hPne hQne
  dsimp only [coeffM, Mon5.add] at hnz
  rw [h] at hnz
  dsimp only [poly5Y] at hnz
  have hsum : mP.b + mQ.b ≤ 1 := by
    split_ifs at hnz with hc
    · rcases hc with h1 | h2 <;> omega
    · exact absurd rfl hnz
  by_cases hmQb : mQ.b = 0
  · right
    apply poly5_irr_aux P Q h
    intro a b c d e hne
    have hle := hmaxQ ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega
  · have hmPb : mP.b = 0 := by omega
    left
    have hcomm : poly5Eq (poly5Mul Q P) poly5Y := by
      intro a b c d e
      rw [poly5Mul_comm Q P a b c d e, h a b c d e]
    apply poly5_irr_aux Q P hcomm
    intro a b c d e hne
    have hle := hmaxP ⟨a, b, c, d, e⟩ hne
    dsimp only at hle
    omega

/-! ## Part 2f: Explicit Cohomology Algebra `H^*(Q_4, ℚ)` -/

def q4Zero : ∀ k : Nat, q4CohomType k
  | 0 => (0 : Rat)
  | 2 => (0 : Rat)
  | 4 => ((0 : Rat), (0 : Rat))
  | 6 => (0 : Rat)
  | 8 => (0 : Rat)
  | 1 => ()
  | 3 => ()
  | 5 => ()
  | 7 => ()
  | _ + 9 => ()

def q4Add : ∀ {k : Nat}, q4CohomType k → q4CohomType k → q4CohomType k
  | 0 => fun (x y : Rat) => x + y
  | 2 => fun (x y : Rat) => x + y
  | 4 => fun (x y : Rat × Rat) => (x.1 + y.1, x.2 + y.2)
  | 6 => fun (x y : Rat) => x + y
  | 8 => fun (x y : Rat) => x + y
  | 1 => fun _ _ => ()
  | 3 => fun _ _ => ()
  | 5 => fun _ _ => ()
  | 7 => fun _ _ => ()
  | _ + 9 => fun _ _ => ()

def q4Neg : ∀ {k : Nat}, q4CohomType k → q4CohomType k
  | 0 => fun (x : Rat) => -x
  | 2 => fun (x : Rat) => -x
  | 4 => fun (x : Rat × Rat) => (-x.1, -x.2)
  | 6 => fun (x : Rat) => -x
  | 8 => fun (x : Rat) => -x
  | 1 => fun _ => ()
  | 3 => fun _ => ()
  | 5 => fun _ => ()
  | 7 => fun _ => ()
  | _ + 9 => fun _ => ()

def q4Smul : ∀ {k : Nat}, Rat → q4CohomType k → q4CohomType k
  | 0 => fun (c x : Rat) => c * x
  | 2 => fun (c x : Rat) => c * x
  | 4 => fun (c : Rat) (x : Rat × Rat) => (c * x.1, c * x.2)
  | 6 => fun (c x : Rat) => c * x
  | 8 => fun (c x : Rat) => c * x
  | 1 => fun _ _ => ()
  | 3 => fun _ _ => ()
  | 5 => fun _ _ => ()
  | 7 => fun _ _ => ()
  | _ + 9 => fun _ _ => ()

def q4Cup : ∀ {p q : Nat}, q4CohomType p → q4CohomType q → q4CohomType (p + q)
  | 0, 0 => fun (x y : Rat) => x * y
  | 0, 2 => fun (x y : Rat) => x * y
  | 0, 4 => fun (x : Rat) (y : Rat × Rat) => (x * y.1, x * y.2)
  | 0, 6 => fun (x y : Rat) => x * y
  | 0, 8 => fun (x y : Rat) => x * y
  | 2, 0 => fun (x y : Rat) => x * y
  | 2, 2 => fun (x y : Rat) => (x * y, x * y)
  | 2, 4 => fun (x : Rat) (y : Rat × Rat) => x * (y.1 + y.2)
  | 2, 6 => fun (x y : Rat) => x * y
  | 4, 0 => fun (x : Rat × Rat) (y : Rat) => (x.1 * y, x.2 * y)
  | 4, 2 => fun (x : Rat × Rat) (y : Rat) => (x.1 + x.2) * y
  | 4, 4 => fun (x y : Rat × Rat) => x.1 * y.1 + x.2 * y.2
  | 6, 0 => fun (x y : Rat) => x * y
  | 6, 2 => fun (x y : Rat) => x * y
  | 8, 0 => fun (x y : Rat) => x * y
  | p, q => fun _ _ => q4Zero (p + q)

lemma q4_cases (k : Nat) :
    k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ (∀ x y : q4CohomType k, x = y) := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun x y => by cases x; cases y; rfl)))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun x y => by cases x; cases y; rfl)))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun x y => by cases x; cases y; rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun x y => by cases x; cases y; rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun x y => by cases x; cases y; rfl)))))

lemma q4_unit_of_gt8 {k : Nat} (hk : 8 < k) (x y : q4CohomType k) : x = y := by
  rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h x y

lemma q4_deg_split (k : Nat) :
    (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) ∨
      (k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 8) := by
  omega

lemma rat_eq_q4_0 {a b : Rat} (h : a = b) : @Eq (q4CohomType 0) a b := h
lemma rat_eq_q4_2 {a b : Rat} (h : a = b) : @Eq (q4CohomType 2) a b := h
lemma rat_eq_q4_6 {a b : Rat} (h : a = b) : @Eq (q4CohomType 6) a b := h
lemma rat_eq_q4_8 {a b : Rat} (h : a = b) : @Eq (q4CohomType 8) a b := h

lemma q4Zero_0 : q4Zero 0 = (0 : Rat) := rfl
lemma q4Zero_2 : q4Zero 2 = (0 : Rat) := rfl
lemma q4Zero_4 : q4Zero 4 = ((0 : Rat), (0 : Rat)) := rfl
lemma q4Zero_6 : q4Zero 6 = (0 : Rat) := rfl
lemma q4Zero_8 : q4Zero 8 = (0 : Rat) := rfl

lemma q4Cup_0_0 (x y : Rat) : q4Cup (p := 0) (q := 0) x y = (x * y : Rat) := rfl
lemma q4Cup_0_2 (x y : Rat) : q4Cup (p := 0) (q := 2) x y = (x * y : Rat) := rfl
lemma q4Cup_0_4 (x : Rat) (y : Rat × Rat) : q4Cup (p := 0) (q := 4) x y = ((x * y.1, x * y.2) : Rat × Rat) := rfl
lemma q4Cup_0_6 (x y : Rat) : q4Cup (p := 0) (q := 6) x y = (x * y : Rat) := rfl
lemma q4Cup_0_8 (x y : Rat) : q4Cup (p := 0) (q := 8) x y = (x * y : Rat) := rfl
lemma q4Cup_2_0 (x y : Rat) : q4Cup (p := 2) (q := 0) x y = (x * y : Rat) := rfl
lemma q4Cup_2_2 (x y : Rat) : q4Cup (p := 2) (q := 2) x y = ((x * y, x * y) : Rat × Rat) := rfl
lemma q4Cup_2_4 (x : Rat) (y : Rat × Rat) : q4Cup (p := 2) (q := 4) x y = (x * (y.1 + y.2) : Rat) := rfl
lemma q4Cup_2_6 (x y : Rat) : q4Cup (p := 2) (q := 6) x y = (x * y : Rat) := rfl
lemma q4Cup_4_0 (x : Rat × Rat) (y : Rat) : q4Cup (p := 4) (q := 0) x y = ((x.1 * y, x.2 * y) : Rat × Rat) := rfl
lemma q4Cup_4_2 (x : Rat × Rat) (y : Rat) : q4Cup (p := 4) (q := 2) x y = ((x.1 + x.2) * y : Rat) := rfl
lemma q4Cup_4_4 (x y : Rat × Rat) : q4Cup (p := 4) (q := 4) x y = (x.1 * y.1 + x.2 * y.2 : Rat) := rfl
lemma q4Cup_6_0 (x y : Rat) : q4Cup (p := 6) (q := 0) x y = (x * y : Rat) := rfl
lemma q4Cup_6_2 (x y : Rat) : q4Cup (p := 6) (q := 2) x y = (x * y : Rat) := rfl
lemma q4Cup_8_0 (x y : Rat) : q4Cup (p := 8) (q := 0) x y = (x * y : Rat) := rfl

lemma q4Add_0 (x y : Rat) : q4Add (k := 0) x y = (x + y : Rat) := rfl
lemma q4Add_2 (x y : Rat) : q4Add (k := 2) x y = (x + y : Rat) := rfl
lemma q4Add_4 (x y : Rat × Rat) : q4Add (k := 4) x y = ((x.1 + y.1, x.2 + y.2) : Rat × Rat) := rfl
lemma q4Add_6 (x y : Rat) : q4Add (k := 6) x y = (x + y : Rat) := rfl
lemma q4Add_8 (x y : Rat) : q4Add (k := 8) x y = (x + y : Rat) := rfl
lemma q4Neg_4 (x : Rat × Rat) : q4Neg (k := 4) x = ((-x.1, -x.2) : Rat × Rat) := rfl

lemma q4Smul_0 (c x : Rat) : q4Smul (k := 0) c x = (c * x : Rat) := rfl
lemma q4Smul_2 (c x : Rat) : q4Smul (k := 2) c x = (c * x : Rat) := rfl
lemma q4Smul_4 (c : Rat) (x : Rat × Rat) : q4Smul (k := 4) c x = ((c * x.1, c * x.2) : Rat × Rat) := rfl
lemma q4Smul_6 (c x : Rat) : q4Smul (k := 6) c x = (c * x : Rat) := rfl
lemma q4Smul_8 (c x : Rat) : q4Smul (k := 8) c x = (c * x : Rat) := rfl

lemma q4Add_zero_self (k : Nat) : q4Add (q4Zero k) (q4Zero k) = q4Zero k := by
  rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
  · rw [q4Zero_0, q4Add_0]; apply rat_eq_q4_0; ring
  · rw [q4Zero_2, q4Add_2]; apply rat_eq_q4_0; ring
  · rw [q4Zero_4, q4Add_4]; refine Prod.ext ?_ ?_ <;> ring
  · rw [q4Zero_6, q4Add_6]; apply rat_eq_q4_0; ring
  · rw [q4Zero_8, q4Add_8]; apply rat_eq_q4_0; ring
  · apply h

lemma q4Smul_zero (c : Rat) (k : Nat) : q4Smul c (q4Zero k) = q4Zero k := by
  rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
  · rw [q4Zero_0, q4Smul_0]; apply rat_eq_q4_0; ring
  · rw [q4Zero_2, q4Smul_2]; apply rat_eq_q4_0; ring
  · rw [q4Zero_4, q4Smul_4]; refine Prod.ext ?_ ?_ <;> ring
  · rw [q4Zero_6, q4Smul_6]; apply rat_eq_q4_0; ring
  · rw [q4Zero_8, q4Smul_8]; apply rat_eq_q4_0; ring
  · apply h

lemma q4Cup_of_ne_left {p q : Nat} (hp : p ≠ 0 ∧ p ≠ 2 ∧ p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8)
    (x : q4CohomType p) (y : q4CohomType q) :
    q4Cup x y = q4Zero (p + q) := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | p
  · exact absurd rfl hp.1
  · rfl
  · exact absurd rfl hp.2.1
  · rfl
  · exact absurd rfl hp.2.2.1
  · rfl
  · exact absurd rfl hp.2.2.2.1
  · rfl
  · exact absurd rfl hp.2.2.2.2
  · rfl

lemma q4Cup_of_ne_right {p q : Nat} (hq : q ≠ 0 ∧ q ≠ 2 ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 8)
    (x : q4CohomType p) (y : q4CohomType q) :
    q4Cup x y = q4Zero (p + q) := by
  rcases q4_deg_split p with hp | hp
  · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;>
      first
      | exact absurd rfl hq.1
      | exact absurd rfl hq.2.1
      | exact absurd rfl hq.2.2.1
      | exact absurd rfl hq.2.2.2.1
      | exact absurd rfl hq.2.2.2.2
      | rfl
  · exact q4Cup_of_ne_left hp x y

lemma q4Cup_zero_left {p q : Nat} (y : q4CohomType q) :
    q4Cup (q4Zero p) y = q4Zero (p + q) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at y); (try change Rat × Rat at y);
           repeat (first | rw [q4Zero_0] | rw [q4Zero_2] | rw [q4Zero_4] | rw [q4Zero_6] | rw [q4Zero_8] |
                         rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
           first | (refine Prod.ext ?_ ?_ <;> ring) | (apply rat_eq_q4_0; ring))
    · exact q4Cup_of_ne_right hq _ _
  · exact q4Cup_of_ne_left hp _ _

lemma q4Cup_zero_right {p q : Nat} (x : q4CohomType p) :
    q4Cup x (q4Zero q) = q4Zero (p + q) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at x); (try change Rat × Rat at x);
           repeat (first | rw [q4Zero_0] | rw [q4Zero_2] | rw [q4Zero_4] | rw [q4Zero_6] | rw [q4Zero_8] |
                         rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
           first | (refine Prod.ext ?_ ?_ <;> ring) | (apply rat_eq_q4_0; ring))
    · exact q4Cup_of_ne_right hq _ _
  · exact q4Cup_of_ne_left hp _ _

lemma q4_cast_zero {k1 k2 : Nat} (h : k1 = k2) :
    cast (congrArg q4CohomType h) (q4Zero k1) = q4Zero k2 := by
  subst h
  rfl

lemma q4_cup_add_left {p q : Nat} (x y : q4CohomType p) (z : q4CohomType q) :
    q4Cup (q4Add x y) z = q4Add (q4Cup x z) (q4Cup y z) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at x y); (try change Rat × Rat at x y);
           (try change Rat at z); (try change Rat × Rat at z);
           repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0] |
                         rw [q4Add_0] | rw [q4Add_2] | rw [q4Add_4] | rw [q4Add_6] | rw [q4Add_8]);
           first
           | (refine Prod.ext ?_ ?_ <;> ring)
           | (apply rat_eq_q4_0; ring))
    · rw [q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Add_zero_self]
  · rw [q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Add_zero_self]

lemma q4_cup_add_right {p q : Nat} (x : q4CohomType p) (y z : q4CohomType q) :
    q4Cup x (q4Add y z) = q4Add (q4Cup x y) (q4Cup x z) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at x); (try change Rat × Rat at x);
           (try change Rat at y z); (try change Rat × Rat at y z);
           repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0] |
                         rw [q4Add_0] | rw [q4Add_2] | rw [q4Add_4] | rw [q4Add_6] | rw [q4Add_8]);
           first
           | (refine Prod.ext ?_ ?_ <;> ring)
           | (apply rat_eq_q4_0; ring))
    · rw [q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Add_zero_self]
  · rw [q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Add_zero_self]

lemma q4_cup_smul_left {p q : Nat} (c : Rat) (x : q4CohomType p) (y : q4CohomType q) :
    q4Cup (q4Smul c x) y = q4Smul c (q4Cup x y) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at x); (try change Rat × Rat at x);
           (try change Rat at y); (try change Rat × Rat at y);
           repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0] |
                         rw [q4Smul_0] | rw [q4Smul_2] | rw [q4Smul_4] | rw [q4Smul_6] | rw [q4Smul_8]);
           first
           | (refine Prod.ext ?_ ?_ <;> ring)
           | (apply rat_eq_q4_0; ring))
    · rw [q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Smul_zero]
  · rw [q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Smul_zero]

lemma q4_cup_smul_right {p q : Nat} (c : Rat) (x : q4CohomType p) (y : q4CohomType q) :
    q4Cup x (q4Smul c y) = q4Smul c (q4Cup x y) := by
  by_cases hgt : 8 < p + q
  · exact q4_unit_of_gt8 hgt _ _
  rcases q4_deg_split p with hp | hp
  · rcases q4_deg_split q with hq | hq
    · rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact q4_unit_of_gt8 (by omega) _ _
        | ((try change Rat at x); (try change Rat × Rat at x);
           (try change Rat at y); (try change Rat × Rat at y);
           repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                         rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                         rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                         rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0] |
                         rw [q4Smul_0] | rw [q4Smul_2] | rw [q4Smul_4] | rw [q4Smul_6] | rw [q4Smul_8]);
           first
           | (refine Prod.ext ?_ ?_ <;> ring)
           | (apply rat_eq_q4_0; ring))
    · rw [q4Cup_of_ne_right hq, q4Cup_of_ne_right hq, q4Smul_zero]
  · rw [q4Cup_of_ne_left hp, q4Cup_of_ne_left hp, q4Smul_zero]

lemma q4_cup_assoc_0 {q r : Nat}
    (hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    (x : q4CohomType 0) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc 0 q r)) (q4Cup (q4Cup x y) z) =
      q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < 0 + (q + r)
  · exact q4_unit_of_gt8 hgt _ _
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact q4_unit_of_gt8 (by omega) _ _
    | (rw [cast_eq];
       change Rat at x;
       (try change Rat at y); (try change Rat × Rat at y);
       (try change Rat at z); (try change Rat × Rat at z);
       repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                     rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                     rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                     rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
       first
       | (refine Prod.ext ?_ ?_ <;> ring)
       | (apply rat_eq_q4_0; ring))

lemma q4_cup_assoc_2 {q r : Nat}
    (hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    (x : q4CohomType 2) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc 2 q r)) (q4Cup (q4Cup x y) z) =
      q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < 2 + (q + r)
  · exact q4_unit_of_gt8 hgt _ _
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact q4_unit_of_gt8 (by omega) _ _
    | (rw [cast_eq];
       change Rat at x;
       (try change Rat at y); (try change Rat × Rat at y);
       (try change Rat at z); (try change Rat × Rat at z);
       repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                     rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                     rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                     rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
       first
       | (refine Prod.ext ?_ ?_ <;> ring)
       | (apply rat_eq_q4_0; ring))

lemma q4_cup_assoc_4 {q r : Nat}
    (hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    (x : q4CohomType 4) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc 4 q r)) (q4Cup (q4Cup x y) z) =
      q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < 4 + (q + r)
  · exact q4_unit_of_gt8 hgt _ _
  rcases (by omega : (q = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 2) ∨ (q = 0 ∧ r = 4) ∨
      (q = 2 ∧ r = 0) ∨ (q = 2 ∧ r = 2) ∨ (q = 4 ∧ r = 0)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [cast_eq];
     change Rat × Rat at x;
     (try change Rat at y); (try change Rat × Rat at y);
     (try change Rat at z); (try change Rat × Rat at z);
     repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_0_4] | rw [q4Cup_0_6] | rw [q4Cup_0_8] |
                   rw [q4Cup_2_0] | rw [q4Cup_2_2] | rw [q4Cup_2_4] | rw [q4Cup_2_6] |
                   rw [q4Cup_4_0] | rw [q4Cup_4_2] | rw [q4Cup_4_4] |
                   rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
     first
     | (refine Prod.ext ?_ ?_ <;> ring)
     | (apply rat_eq_q4_0; ring))

lemma q4_cup_assoc_6 {q r : Nat}
    (hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    (x : q4CohomType 6) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc 6 q r)) (q4Cup (q4Cup x y) z) =
      q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < 6 + (q + r)
  · exact q4_unit_of_gt8 hgt _ _
  rcases (by omega : (q = 0 ∧ r = 0) ∨ (q = 0 ∧ r = 2) ∨ (q = 2 ∧ r = 0)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (rw [cast_eq];
     change Rat at x;
     (try change Rat at y); (try change Rat at z);
     repeat (first | rw [q4Cup_0_0] | rw [q4Cup_0_2] | rw [q4Cup_2_0] | rw [q4Cup_6_0] | rw [q4Cup_6_2] | rw [q4Cup_8_0]);
     apply rat_eq_q4_0; ring)

lemma q4_cup_assoc_8 {q r : Nat}
    (hq : q = 0 ∨ q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8)
    (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    (x : q4CohomType 8) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc 8 q r)) (q4Cup (q4Cup x y) z) =
      q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < 8 + (q + r)
  · exact q4_unit_of_gt8 hgt _ _
  have hq0 : q = 0 := by omega
  have hr0 : r = 0 := by omega
  subst hq0; subst hr0
  rw [cast_eq]; change Rat at x y z; rw [q4Cup_8_0, q4Cup_8_0, q4Cup_0_0, q4Cup_8_0]; apply rat_eq_q4_8; ring

def q4Alg : QGradedAlg where
  H := q4CohomType
  zero := q4Zero
  add := q4Add
  neg := q4Neg
  smul := q4Smul
  one := (1 : Rat)
  cup := q4Cup
  add_assoc := by
    intro k x y z
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x y z; dsimp [q4Add]; apply rat_eq_q4_0; ring
    · change Rat at x y z; dsimp [q4Add]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x y z; dsimp [q4Add]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x y z; dsimp [q4Add]; apply rat_eq_q4_6; ring
    · change Rat at x y z; dsimp [q4Add]; apply rat_eq_q4_8; ring
    · apply h
  zero_add := by
    intro k x
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; dsimp [q4Add, q4Zero]; apply rat_eq_q4_0; ring
    · change Rat at x; dsimp [q4Add, q4Zero]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; dsimp [q4Add, q4Zero]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; dsimp [q4Add, q4Zero]; apply rat_eq_q4_6; ring
    · change Rat at x; dsimp [q4Add, q4Zero]; apply rat_eq_q4_8; ring
    · apply h
  add_comm := by
    intro k x y
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x y; dsimp [q4Add]; apply rat_eq_q4_0; ring
    · change Rat at x y; dsimp [q4Add]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x y; dsimp [q4Add]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x y; dsimp [q4Add]; apply rat_eq_q4_6; ring
    · change Rat at x y; dsimp [q4Add]; apply rat_eq_q4_8; ring
    · apply h
  add_left_neg := by
    intro k x
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; dsimp [q4Add, q4Neg, q4Zero]; apply rat_eq_q4_0; ring
    · change Rat at x; dsimp [q4Add, q4Neg, q4Zero]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; dsimp [q4Add, q4Neg, q4Zero]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; dsimp [q4Add, q4Neg, q4Zero]; apply rat_eq_q4_6; ring
    · change Rat at x; dsimp [q4Add, q4Neg, q4Zero]; apply rat_eq_q4_8; ring
    · apply h
  smul_add := by
    intro k c x y
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x y; dsimp [q4Smul, q4Add]; apply rat_eq_q4_0; ring
    · change Rat at x y; dsimp [q4Smul, q4Add]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x y; dsimp [q4Smul, q4Add]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x y; dsimp [q4Smul, q4Add]; apply rat_eq_q4_6; ring
    · change Rat at x y; dsimp [q4Smul, q4Add]; apply rat_eq_q4_8; ring
    · apply h
  add_smul := by
    intro k c d x
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; dsimp [q4Smul, q4Add]; apply rat_eq_q4_0; ring
    · change Rat at x; dsimp [q4Smul, q4Add]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; dsimp [q4Smul, q4Add]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; dsimp [q4Smul, q4Add]; apply rat_eq_q4_6; ring
    · change Rat at x; dsimp [q4Smul, q4Add]; apply rat_eq_q4_8; ring
    · apply h
  smul_mul := by
    intro k c d x
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_0; ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; dsimp [q4Smul]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_6; ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_8; ring
    · apply h
  one_smul := by
    intro k x
    rcases q4_cases k with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_0; ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; dsimp [q4Smul]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_6; ring
    · change Rat at x; dsimp [q4Smul]; apply rat_eq_q4_8; ring
    · apply h
  cup_add_left := q4_cup_add_left
  cup_add_right := q4_cup_add_right
  cup_smul_left := q4_cup_smul_left
  cup_smul_right := q4_cup_smul_right
  cup_one_left := by
    intro q x
    rcases q4_cases q with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; rw [cast_eq, q4Cup_0_0]; apply rat_eq_q4_0; ring
    · change Rat at x; rw [cast_eq, q4Cup_0_2]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; rw [cast_eq, q4Cup_0_4]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; rw [cast_eq, q4Cup_0_6]; apply rat_eq_q4_6; ring
    · change Rat at x; rw [cast_eq, q4Cup_0_8]; apply rat_eq_q4_8; ring
    · apply h
  cup_one_right := by
    intro p x
    rcases q4_cases p with rfl | rfl | rfl | rfl | rfl | h
    · change Rat at x; rw [q4Cup_0_0]; apply rat_eq_q4_0; ring
    · change Rat at x; rw [q4Cup_2_0]; apply rat_eq_q4_2; ring
    · change Rat × Rat at x; rw [q4Cup_4_0]; refine Prod.ext ?_ ?_ <;> ring
    · change Rat at x; rw [q4Cup_6_0]; apply rat_eq_q4_6; ring
    · change Rat at x; rw [q4Cup_8_0]; apply rat_eq_q4_8; ring
    · apply h
  cup_assoc := by
    intro p q r x y z
    by_cases hgt : 8 < p + (q + r)
    · exact q4_unit_of_gt8 hgt _ _
    rcases q4_deg_split p with hp | hp
    · rcases q4_deg_split q with hq | hq
      · rcases q4_deg_split r with hr | hr
        · rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact q4_cup_assoc_0 hq hr x y z
          · exact q4_cup_assoc_2 hq hr x y z
          · exact q4_cup_assoc_4 hq hr x y z
          · exact q4_cup_assoc_6 hq hr x y z
          · exact q4_cup_assoc_8 hq hr x y z
        · rw [q4Cup_of_ne_right hr, q4_cast_zero (Nat.add_assoc p q r),
              q4Cup_of_ne_right hr, q4Cup_zero_right]
      · rw [q4Cup_of_ne_right hq, q4Cup_zero_left, q4_cast_zero (Nat.add_assoc p q r),
            q4Cup_of_ne_left hq, q4Cup_zero_right]
    · rw [q4Cup_of_ne_left hp, q4Cup_zero_left, q4_cast_zero (Nat.add_assoc p q r),
          q4Cup_of_ne_left hp]

lemma q4_hl_0 (x : Rat) :
    lefschetzPow q4Alg (1 : Rat) 4 (k := 0) x = ((2 * x : Rat) : q4Alg.H 8) := by
  dsimp only [lefschetzPow]
  rw [cast_eq, cast_eq, cast_eq, cast_eq]
  dsimp only [q4Alg]
  rw [q4Cup_0_2, q4Cup_2_2, q4Cup_4_2, q4Cup_6_2]
  apply rat_eq_q4_8; ring

lemma q4_hl_2 (x : Rat) :
    lefschetzPow q4Alg (1 : Rat) 2 (k := 2) x = ((2 * x : Rat) : q4Alg.H 6) := by
  dsimp only [lefschetzPow]
  rw [cast_eq, cast_eq]
  dsimp only [q4Alg]
  rw [q4Cup_2_2, q4Cup_4_2]
  apply rat_eq_q4_6; ring

lemma part2f :
    ∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
      A.H = q4CohomType ∧
      pt ≠ A.zero 8 ∧
      A.cup L L = A.add P1 P2 ∧
      A.cup P1 P1 = pt ∧
      A.cup P2 P2 = pt ∧
      A.cup P1 P2 = A.zero 8 ∧
      A.cup P1 L = ell ∧
      A.cup P2 L = ell ∧
      A.cup ell L = pt ∧
      SatisfiesHardLefschetz A 4 L ∧
      SatisfiesPoincareDuality A 4 ∧
      ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
        iPush4 (1, 0) = P1 ∧
        iPush4 (0, 1) = P2 ∧
        (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
        let b := A.add P1 (A.neg P2)
        b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = () := by
  refine ⟨q4Alg, (1 : Rat), ((1 : Rat), (0 : Rat)), ((0 : Rat), (1 : Rat)),
    (1 : Rat), (1 : Rat), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h' : (1 : Rat) = 0 := h; norm_num at h'
  · dsimp [q4Alg, q4Add]; rw [q4Cup_2_2]; refine Prod.ext ?_ ?_ <;> norm_num
  · dsimp [q4Alg]; rw [q4Cup_4_4]; apply rat_eq_q4_8; norm_num
  · dsimp [q4Alg]; rw [q4Cup_4_4]; apply rat_eq_q4_8; norm_num
  · dsimp [q4Alg, q4Zero]; rw [q4Cup_4_4]; apply rat_eq_q4_8; norm_num
  · dsimp [q4Alg]; rw [q4Cup_4_2]; apply rat_eq_q4_6; norm_num
  · dsimp [q4Alg]; rw [q4Cup_4_2]; apply rat_eq_q4_6; norm_num
  · dsimp [q4Alg]; rw [q4Cup_6_2]; apply rat_eq_q4_8; norm_num
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro x y hxy
        change Rat at x y
        change lefschetzPow q4Alg (1 : Rat) 4 (k := 0) x =
            lefschetzPow q4Alg (1 : Rat) 4 (k := 0) y at hxy
        rw [q4_hl_0 x, q4_hl_0 y] at hxy
        have hxy' : (2 * x : Rat) = 2 * y := hxy
        apply rat_eq_q4_0
        linarith
      · intro z
        change Rat at z
        refine ⟨z / 2, ?_⟩
        refine Eq.trans (q4_hl_0 (z / 2)) ?_
        apply rat_eq_q4_8
        ring
    · constructor
      · intro x y _; cases x; cases y; rfl
      · intro z; exact ⟨(), by cases z; rfl⟩
    · constructor
      · intro x y hxy
        change Rat at x y
        change lefschetzPow q4Alg (1 : Rat) 2 (k := 2) x =
            lefschetzPow q4Alg (1 : Rat) 2 (k := 2) y at hxy
        rw [q4_hl_2 x, q4_hl_2 y] at hxy
        have hxy' : (2 * x : Rat) = 2 * y := hxy
        apply rat_eq_q4_2
        linarith
      · intro z
        change Rat at z
        refine ⟨z / 2, ?_⟩
        refine Eq.trans (q4_hl_2 (z / 2)) ?_
        apply rat_eq_q4_6
        ring
    · constructor
      · intro x y _; cases x; cases y; rfl
      · intro z; exact ⟨(), by cases z; rfl⟩
    · constructor
      · intro x y hxy
        exact hxy
      · intro z
        exact ⟨z, rfl⟩
  · constructor
    · intro k hk x
      exact q4_unit_of_gt8 hk x (q4Zero k)
    · refine ⟨fun x : q4CohomType 8 => x, ?_, ?_, ?_⟩
      · intro x y; rfl
      · intro c x; rfl
      · intro k hk x hy
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
            k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h1 := hy (1 : Rat)
          rw [cast_eq] at h1
          dsimp only [q4Alg] at h1
          change Rat at x
          rw [q4Cup_0_8] at h1
          apply rat_eq_q4_0; dsimp [q4Alg, q4Zero]; linarith
        · cases x; rfl
        · have h1 := hy (1 : Rat)
          rw [cast_eq] at h1
          dsimp only [q4Alg] at h1
          change Rat at x
          rw [q4Cup_2_6] at h1
          apply rat_eq_q4_2; dsimp [q4Alg, q4Zero]; linarith
        · cases x; rfl
        · have h1 := hy ((1 : Rat), (0 : Rat))
          have h2 := hy ((0 : Rat), (1 : Rat))
          rw [cast_eq] at h1 h2
          dsimp only [q4Alg] at h1 h2
          change Rat × Rat at x
          rw [q4Cup_4_4] at h1 h2
          refine Prod.ext ?_ ?_
          · dsimp [q4Alg, q4Zero]; linarith
          · dsimp [q4Alg, q4Zero]; linarith
        · cases x; rfl
        · have h1 := hy (1 : Rat)
          rw [cast_eq] at h1
          dsimp only [q4Alg] at h1
          change Rat at x
          rw [q4Cup_6_2] at h1
          apply rat_eq_q4_6; dsimp [q4Alg, q4Zero]; linarith
        · cases x; rfl
        · have h1 := hy (1 : Rat)
          rw [cast_eq] at h1
          dsimp only [q4Alg] at h1
          change Rat at x
          rw [q4Cup_8_0] at h1
          apply rat_eq_q4_8; dsimp [q4Alg, q4Zero]; linarith
  · refine ⟨id, fun _ => (), rfl, rfl, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩, ?_⟩
    refine ⟨?_, ⟨by omega, ?_⟩, rfl⟩
    · intro h
      have h' : ((1 : Rat) + (-0 : Rat), (0 : Rat) + (-1 : Rat)) = (0, 0) := h
      norm_num at h'
    · have h41 : 4 - 4 + 1 = 1 := rfl
      rw [h41]
      dsimp only [lefschetzPow]
      rw [cast_eq]
      dsimp only [q4Alg]
      rw [q4Neg_4, q4Add_4, q4Cup_4_2, q4Zero_6]
      apply rat_eq_q4_6
      ring

end OMA.P_mo_299211

theorem OMA.solution : type_of% @OMA.S_mo_299211.main := by
  refine ⟨?_, ?_⟩
  · intro A N L hHL
    exact ⟨OMA.P_mo_299211.part1a A N L hHL, OMA.P_mo_299211.part1b A N L hHL⟩
  · exact ⟨OMA.P_mo_299211.part2a, OMA.P_mo_299211.part2b, OMA.P_mo_299211.part2c,
      OMA.P_mo_299211.part2d, OMA.P_mo_299211.part2e, OMA.P_mo_299211.part2f⟩
