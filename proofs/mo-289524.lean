import OMAStatements.S_mo_289524

namespace OMA.P_mo_289524

open OMA.S_mo_289524

private lemma my_mul_left_comm {R : Type} [CommRing R] (a b c : R) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma my_mul_right_comm {R : Type} [CommRing R] (a b c : R) :
    a * b * c = a * c * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

private lemma my_sub_zero {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma my_zero_sub {R : Type} [CommRing R] (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private lemma my_neg_eq_zero {R : Type} [CommRing R] {a : R} (h : -a = 0) : a = 0 := by
  have h1 : -(-a) = -(0 : R) := congrArg Neg.neg h
  rw [neg_neg, neg_zero] at h1
  exact h1

private lemma my_mul_sub {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

private lemma my_pow_zero {R : Type} [CommRing R] (a : R) : a ^ 0 = 1 :=
  Monoid.npow_zero a

private lemma my_pow_succ {R : Type} [CommRing R] (a : R) (n : Nat) :
    a ^ (n + 1) = a ^ n * a :=
  Monoid.npow_succ n a

private lemma my_pow_one {R : Type} [CommRing R] (a : R) : a ^ 1 = a := by
  rw [my_pow_succ, my_pow_zero, one_mul]

private lemma my_one_pow {R : Type} [CommRing R] (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => exact my_pow_zero 1
  | succ k ih => rw [my_pow_succ, ih, one_mul]

private lemma my_mul_pow {R : Type} [CommRing R] (a b : R) (n : Nat) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [my_pow_zero, my_pow_zero, my_pow_zero, one_mul]
  | succ k ih =>
    rw [my_pow_succ, my_pow_succ, my_pow_succ, ih]
    rw [mul_assoc, my_mul_left_comm (b ^ k) a b, ← mul_assoc]

private lemma my_pow_add {R : Type} [CommRing R] (a : R) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, my_pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, my_pow_succ, my_pow_succ, ih, mul_assoc]

private lemma my_pow_mul {R : Type} [CommRing R] (a : R) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, my_pow_zero, my_pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, my_pow_add, my_pow_succ, ih]

private lemma my_unit_cancel {R : Type} [CommRing R] {u uInv a b : R}
    (hu : u * uInv = 1) (h : u * a = u * b) : a = b := by
  have h1 : uInv * (u * a) = uInv * (u * b) := congrArg (uInv * ·) h
  rw [← mul_assoc, ← mul_assoc, mul_comm uInv u, hu, one_mul, one_mul] at h1
  exact h1

private lemma my_unit_pow_inv {R : Type} [CommRing R] {u uInv : R}
    (hu : u * uInv = 1) (n : Nat) : u ^ n * uInv ^ n = 1 := by
  rw [← my_mul_pow, hu, my_one_pow]

lemma part1_core {R : Type} [CommRing R]
    (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    (h3 : ∀ a b : R, (3 : R) * a = (3 : R) * b → a = b)
    (lam lamInv r s t g2 g3 g2' g3' : R)
    (hlam : lam * lamInv = 1)
    (htr : IsWeierstrassTransform lam r s t g2 g3 g2' g3') :
    r = 0 ∧ s = 0 ∧ t = 0 ∧
    g2' = lam ^ 4 * g2 ∧
    g3' = lam ^ 6 * g3 ∧
    (∀ x y : R,
      weierstrassPoly g2' g3' (lam ^ 2 * x + r) (lam ^ 3 * y + s * x + t) =
        lam ^ 6 * weierstrassPoly g2 g3 x y) ∧
    weierstrassDisc g2' g3' = lam ^ 12 * weierstrassDisc g2 g3 ∧
    lam ^ 2 * lamInv ^ 3 = lamInv ∧
    (∀ f f' : R, f' * lamInv = f ↔ f' = lam * f) := by
  rcases htr with ⟨hs_eq, ht_eq, hr_eq, hg2_eq, hg3_eq⟩
  have hlam3 : lam ^ 3 * lamInv ^ 3 = 1 := my_unit_pow_inv hlam 3
  have hlam4 : lam ^ 4 * lamInv ^ 4 = 1 := my_unit_pow_inv hlam 4
  have hlam2 : lam ^ 2 * lamInv ^ 2 = 1 := my_unit_pow_inv hlam 2
  have hs0 : s = 0 := by
    have h1 : (2 : R) * (lam ^ 3 * s) = (2 : R) * 0 := by
      rw [← mul_assoc, hs_eq, mul_zero]
    have h2' : lam ^ 3 * s = lam ^ 3 * 0 := by
      rw [mul_zero]
      exact h2 _ _ h1
    exact my_unit_cancel hlam3 h2'
  have ht0 : t = 0 := by
    have h1 : (2 : R) * (lam ^ 3 * t) = (2 : R) * 0 := by
      rw [← mul_assoc, ht_eq, mul_zero]
    have h2' : lam ^ 3 * t = lam ^ 3 * 0 := by
      rw [mul_zero]
      exact h2 _ _ h1
    exact my_unit_cancel hlam3 h2'
  have hr0 : r = 0 := by
    rw [hs0, my_pow_succ (0 : R) 1, my_pow_one, mul_zero, my_zero_sub] at hr_eq
    have h0 : 3 * lam ^ 4 * r = 0 := my_neg_eq_zero hr_eq
    have h1 : (3 : R) * (lam ^ 4 * r) = (3 : R) * 0 := by
      rw [← mul_assoc, h0, mul_zero]
    have h2' : lam ^ 4 * r = lam ^ 4 * 0 := by
      rw [mul_zero]
      exact h3 _ _ h1
    exact my_unit_cancel hlam4 h2'
  have hg2 : g2' = lam ^ 4 * g2 := by
    rw [hs0, ht0, hr0, mul_zero, my_pow_succ (0 : R) 1, my_pow_one, mul_zero,
      mul_zero, my_sub_zero, zero_add] at hg2_eq
    have hpow : lam ^ 6 = lam ^ 2 * lam ^ 4 := my_pow_add lam 2 4
    rw [hpow, mul_assoc] at hg2_eq
    exact my_unit_cancel hlam2 hg2_eq
  have hg3 : g3' = lam ^ 6 * g3 := by
    rw [ht0, hr0, my_pow_succ (0 : R) 1, my_pow_one, mul_zero,
      my_pow_succ (0 : R) 2, my_pow_succ (0 : R) 1, my_pow_one,
      mul_zero, my_sub_zero, mul_zero, add_zero, zero_add] at hg3_eq
    exact hg3_eq
  have hpoly : ∀ x y : R,
      weierstrassPoly g2' g3' (lam ^ 2 * x + r) (lam ^ 3 * y + s * x + t) =
        lam ^ 6 * weierstrassPoly g2 g3 x y := by
    intro x y
    rw [hr0, hs0, ht0, add_zero, zero_mul, add_zero, add_zero, hg2, hg3]
    unfold weierstrassPoly
    rw [my_mul_pow, my_mul_pow, ← my_pow_mul, ← my_pow_mul]
    change lam ^ 6 * y ^ 2 - (lam ^ 6 * x ^ 3 - lam ^ 4 * g2 * (lam ^ 2 * x) - lam ^ 6 * g3) =
      lam ^ 6 * (y ^ 2 - (x ^ 3 - g2 * x - g3))
    have hterm : lam ^ 4 * g2 * (lam ^ 2 * x) = lam ^ 6 * (g2 * x) := by
      rw [mul_assoc, my_mul_left_comm g2 (lam ^ 2) x, ← mul_assoc, ← my_pow_add]
    rw [hterm, my_mul_sub, my_mul_sub, my_mul_sub]
  have hdisc : weierstrassDisc g2' g3' = lam ^ 12 * weierstrassDisc g2 g3 := by
    unfold weierstrassDisc
    rw [hg2, hg3, my_mul_pow, my_mul_pow, ← my_pow_mul, ← my_pow_mul]
    change lam ^ 12 * g2 ^ 3 - 27 * (lam ^ 12 * g3 ^ 2) =
      lam ^ 12 * (g2 ^ 3 - 27 * g3 ^ 2)
    rw [my_mul_left_comm (27 : R) (lam ^ 12) (g3 ^ 2), my_mul_sub]
  have homega : lam ^ 2 * lamInv ^ 3 = lamInv := by
    rw [my_pow_succ lamInv 2, ← mul_assoc, hlam2, one_mul]
  have hcoord : ∀ f f' : R, f' * lamInv = f ↔ f' = lam * f := by
    intro f f'
    constructor
    · intro h
      have h1 : lam * (f' * lamInv) = lam * f := congrArg (lam * ·) h
      rw [my_mul_left_comm lam f' lamInv, hlam, mul_one] at h1
      exact h1
    · intro h
      rw [h, mul_comm lam f, mul_assoc, hlam, mul_one]
  exact ⟨hr0, hs0, ht0, hg2, hg3, hpoly, hdisc, homega, hcoord⟩

lemma part2_core {R : Type} [CommRing R] {I : Type}
    (u uInv : I → I → R) (hcoc : IsCocycle u uInv) :
    (∀ k : Nat, IsCocycle (cocyclePow u k) (cocyclePow uInv k)) ∧
    IsCocycle uInv u ∧
    (∀ s : I → R, IsSection (cocyclePow u 0) s ↔ ∀ i j, s i = s j) ∧
    (∀ s t : I → R,
      IsSection u s → IsSection uInv t →
      IsSection (cocyclePow u 0) (fun i => s i * t i)) ∧
    (∀ (a b : Nat) (s t : I → R),
      IsSection (cocyclePow u a) s → IsSection (cocyclePow u b) t →
      IsSection (cocyclePow u (a + b)) (fun i => s i * t i)) ∧
    (∀ (k : Nat) (c : R) (s t : I → R),
      IsSection (cocyclePow u k) s → IsSection (cocyclePow u k) t →
      IsSection (cocyclePow u k) (fun i => c * s i + t i)) ∧
    ((∀ a b : R, (2 : R) * a = (2 : R) * b → a = b) →
     (∀ a b : R, (3 : R) * a = (3 : R) * b → a = b) →
     ∀ (r s t : I → I → R) (g2 g3 : I → R),
       (∀ i j, IsWeierstrassTransform (u i j) (r i j) (s i j) (t i j)
         (g2 j) (g3 j) (g2 i) (g3 i)) →
       IsSection (cocyclePow u 4) g2 ∧
       IsSection (cocyclePow u 6) g3 ∧
       IsSection (cocyclePow u 12) (fun i => weierstrassDisc (g2 i) (g3 i))) := by
  rcases hcoc with ⟨hinv, hid, htrans⟩
  have hpow_coc : ∀ k : Nat, IsCocycle (cocyclePow u k) (cocyclePow uInv k) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact my_unit_pow_inv (hinv i j) k
    · intro i
      unfold cocyclePow
      rw [hid i, my_one_pow]
    · intro i j l
      unfold cocyclePow
      rw [← my_mul_pow, htrans i j l]
  have hdual_coc : IsCocycle uInv u := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [mul_comm, hinv i j]
    · intro i
      have h1 := hinv i i
      rw [hid i, one_mul] at h1
      exact h1
    · intro i j l
      have h1 : u i l * (uInv i j * uInv j l) = u i l * uInv i l := by
        rw [hinv i l, ← htrans i j l, mul_assoc,
          my_mul_left_comm (u j l) (uInv i j) (uInv j l), ← mul_assoc,
          hinv i j, one_mul, hinv j l]
      exact my_unit_cancel (hinv i l) h1
  have hconst : ∀ s : I → R, IsSection (cocyclePow u 0) s ↔ ∀ i j, s i = s j := by
    intro s
    constructor
    · intro hs i j
      have h1 := hs i j
      unfold cocyclePow at h1
      rw [my_pow_zero, one_mul] at h1
      exact h1
    · intro hs i j
      unfold cocyclePow
      rw [my_pow_zero, one_mul]
      exact hs i j
  have hpair : ∀ s t : I → R,
      IsSection u s → IsSection uInv t →
      IsSection (cocyclePow u 0) (fun i => s i * t i) := by
    intro s t hs ht i j
    dsimp only
    unfold cocyclePow
    rw [my_pow_zero, one_mul, hs i j, ht i j]
    rw [mul_assoc, my_mul_left_comm (s j) (uInv i j) (t j), ← mul_assoc,
      hinv i j, one_mul]
  have hmul : ∀ (a b : Nat) (s t : I → R),
      IsSection (cocyclePow u a) s → IsSection (cocyclePow u b) t →
      IsSection (cocyclePow u (a + b)) (fun i => s i * t i) := by
    intro a b s t hs ht i j
    dsimp only
    unfold cocyclePow
    rw [hs i j, ht i j]
    unfold cocyclePow
    rw [my_pow_add, mul_assoc, my_mul_left_comm (s j) (u i j ^ b) (t j),
      ← mul_assoc, mul_assoc]
  have hlin : ∀ (k : Nat) (c : R) (s t : I → R),
      IsSection (cocyclePow u k) s → IsSection (cocyclePow u k) t →
      IsSection (cocyclePow u k) (fun i => c * s i + t i) := by
    intro k c s t hs ht i j
    dsimp only
    rw [hs i j, ht i j, left_distrib, my_mul_left_comm c (cocyclePow u k i j) (s j)]
  have hweier : (∀ a b : R, (2 : R) * a = (2 : R) * b → a = b) →
      (∀ a b : R, (3 : R) * a = (3 : R) * b → a = b) →
      ∀ (r s t : I → I → R) (g2 g3 : I → R),
        (∀ i j, IsWeierstrassTransform (u i j) (r i j) (s i j) (t i j)
          (g2 j) (g3 j) (g2 i) (g3 i)) →
        IsSection (cocyclePow u 4) g2 ∧
        IsSection (cocyclePow u 6) g3 ∧
        IsSection (cocyclePow u 12) (fun i => weierstrassDisc (g2 i) (g3 i)) := by
    intro h2 h3 r s t g2 g3 htr
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact (part1_core h2 h3 (u i j) (uInv i j) (r i j) (s i j) (t i j)
        (g2 j) (g3 j) (g2 i) (g3 i) (hinv i j) (htr i j)).2.2.2.1
    · intro i j
      exact (part1_core h2 h3 (u i j) (uInv i j) (r i j) (s i j) (t i j)
        (g2 j) (g3 j) (g2 i) (g3 i) (hinv i j) (htr i j)).2.2.2.2.1
    · intro i j
      exact (part1_core h2 h3 (u i j) (uInv i j) (r i j) (s i j) (t i j)
        (g2 j) (g3 j) (g2 i) (g3 i) (hinv i j) (htr i j)).2.2.2.2.2.2.1
  exact ⟨hpow_coc, hdual_coc, hconst, hpair, hmul, hlin, hweier⟩

lemma part3_core {R : Type} [CommRing R] :
    (∀ (M N : Fin 2 → Fin 2 → R) (tau q : R),
      autFactor N tau * q = 1 →
      autFactor (mat2Mul M N) tau =
        autFactor M (mobiusAct N tau q) * autFactor N tau) ∧
    (∀ (k : Nat) (lam lamInv w v : R),
      lam * lamInv = 1 →
      (lamInv * w) ^ (2 * k) * (lam ^ (2 * k) * v) = w ^ (2 * k) * v) ∧
    (∀ (M : Fin 2 → Fin 2 → R) (tau q : R) (G4 G6 : R → R),
      ((∀ a b : R, (60 : R) * a = (60 : R) * b → a = b) →
        (IsWeightSection 4 (fun z => 60 * G4 z) M tau q ↔
         IsWeightSection 4 G4 M tau q)) ∧
      ((∀ a b : R, (140 : R) * a = (140 : R) * b → a = b) →
        (IsWeightSection 6 (fun z => 140 * G6 z) M tau q ↔
         IsWeightSection 6 G6 M tau q))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N tau q hq
    unfold autFactor at hq
    unfold autFactor mat2Mul mobiusAct
    symm
    calc
      (M 1 0 * ((N 0 0 * tau + N 0 1) * q) + M 1 1) * (N 1 0 * tau + N 1 1)
          = M 1 0 * ((N 0 0 * tau + N 0 1) * q) * (N 1 0 * tau + N 1 1) +
            M 1 1 * (N 1 0 * tau + N 1 1) := right_distrib _ _ _
      _ = M 1 0 * ((N 0 0 * tau + N 0 1) * (q * (N 1 0 * tau + N 1 1))) +
            M 1 1 * (N 1 0 * tau + N 1 1) := by
          rw [mul_assoc (M 1 0), mul_assoc (N 0 0 * tau + N 0 1)]
      _ = M 1 0 * (N 0 0 * tau + N 0 1) + M 1 1 * (N 1 0 * tau + N 1 1) := by
          rw [mul_comm q (N 1 0 * tau + N 1 1), hq, mul_one]
      _ = (M 1 0 * (N 0 0 * tau) + M 1 0 * N 0 1) +
            (M 1 1 * (N 1 0 * tau) + M 1 1 * N 1 1) := by
          rw [left_distrib, left_distrib]
      _ = (M 1 0 * N 0 0 * tau + M 1 1 * N 1 0 * tau) +
            (M 1 0 * N 0 1 + M 1 1 * N 1 1) := by
          rw [← mul_assoc (M 1 0), ← mul_assoc (M 1 1),
            add_assoc, ← add_assoc (M 1 0 * N 0 1),
            add_comm (M 1 0 * N 0 1) (M 1 1 * N 1 0 * tau),
            add_assoc, ← add_assoc]
      _ = (M 1 0 * N 0 0 + M 1 1 * N 1 0) * tau +
            (M 1 0 * N 0 1 + M 1 1 * N 1 1) := by
          rw [← right_distrib]
  · intro k lam lamInv w v hlam
    rw [my_mul_pow, ← mul_assoc, my_mul_right_comm (lamInv ^ (2 * k)) (w ^ (2 * k)) (lam ^ (2 * k)),
      mul_comm (lamInv ^ (2 * k)) (lam ^ (2 * k)), my_unit_pow_inv hlam (2 * k), one_mul]
  · intro M tau q G4 G6
    refine ⟨?_, ?_⟩
    · intro h60
      unfold IsWeightSection
      dsimp only
      constructor
      · intro h
        rw [my_mul_left_comm (autFactor M tau ^ 4) (60 : R) (G4 tau)] at h
        exact h60 _ _ h
      · intro h
        rw [h, my_mul_left_comm (60 : R) (autFactor M tau ^ 4) (G4 tau)]
    · intro h140
      unfold IsWeightSection
      dsimp only
      constructor
      · intro h
        rw [my_mul_left_comm (autFactor M tau ^ 6) (140 : R) (G6 tau)] at h
        exact h140 _ _ h
      · intro h
        rw [h, my_mul_left_comm (140 : R) (autFactor M tau ^ 6) (G6 tau)]

end OMA.P_mo_289524

theorem OMA.solution : type_of% @OMA.S_mo_289524.main :=
  ⟨fun h2 h3 lam lamInv r s t g2 g3 g2' g3' hlam htr =>
      OMA.P_mo_289524.part1_core h2 h3 lam lamInv r s t g2 g3 g2' g3' hlam htr,
   fun u uInv hcoc => OMA.P_mo_289524.part2_core u uInv hcoc,
   OMA.P_mo_289524.part3_core⟩
