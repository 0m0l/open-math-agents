import OMAStatements.S_mo_235186

open OMA.S_mo_235186

namespace OMA.P_mo_235186

/-! ## Section 1: Basic AbGrp and AbHom algebra -/

lemma ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

lemma ab_add_right_cancel (A : AbGrp) {a b c : A.Carrier} (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply ab_add_right_cancel A (c := A.neg a)
  rw [A.add_left_neg, ab_add_right_neg]

lemma ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply ab_add_right_cancel A (c := A.add a b)
  rw [A.add_left_neg]
  rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, ab_add_zero, A.add_left_neg]

lemma ab_add_4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

lemma ab_add_6_rearrange (A : AbGrp) (s1 a1 s2 a2 s3 a3 : A.Carrier) :
    A.add (A.add s1 a1) (A.add (A.add s2 a2) (A.add s3 a3)) =
      A.add (A.add s1 (A.add s2 s3)) (A.add (A.add a1 a2) a3) := by
  rw [ab_add_4 A s2 a2 s3 a3, ab_add_4 A s1 a1 (A.add s2 s3) (A.add a2 a3), A.add_assoc a1 a2 a3]

lemma ab_cancel_mid (A : AbGrp) (p u q : A.Carrier) :
    A.add (A.add p u) (A.add (A.neg u) q) = A.add p q := by
  rw [A.add_assoc p u _, ← A.add_assoc u (A.neg u) q, ab_add_right_neg, A.zero_add]

lemma ab_sub_eq_zero (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    apply ab_add_right_cancel A (c := A.neg b)
    rw [h, ab_add_right_neg]
  · intro h
    rw [h, ab_add_right_neg]

lemma ab_eq_of_sub_eq (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a (A.neg b) = c) : a = A.add c b := by
  rw [← h, A.add_assoc, A.add_left_neg, ab_add_zero]

lemma abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_right_cancel B (c := f.toFun a)
  rw [← f.map_add, A.add_left_neg, abHom_map_zero, B.add_left_neg]

lemma ab_nsmul_zero (A : AbGrp) (a : A.Carrier) : A.nsmul 0 a = A.zero := rfl

lemma ab_nsmul_succ (A : AbGrp) (n : Nat) (a : A.Carrier) :
    A.nsmul (n + 1) a = A.add a (A.nsmul n a) := rfl

lemma ab_nsmul_one (A : AbGrp) (a : A.Carrier) : A.nsmul 1 a = a := by
  simp only [AbGrp.nsmul, ab_add_zero]

lemma ab_nsmul_add_nat (A : AbGrp) (m n : Nat) (a : A.Carrier) :
    A.nsmul (m + n) a = A.add (A.nsmul m a) (A.nsmul n a) := by
  induction m with
  | zero => simp only [Nat.zero_add, AbGrp.nsmul, A.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, ab_nsmul_succ, ab_nsmul_succ, ih, A.add_assoc]

lemma ab_nsmul_mul (A : AbGrp) (m n : Nat) (a : A.Carrier) :
    A.nsmul (m * n) a = A.nsmul m (A.nsmul n a) := by
  induction m with
  | zero => simp only [Nat.zero_mul, AbGrp.nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * n) n, ab_nsmul_add_nat, ab_nsmul_succ, ih]

lemma ab_nsmul_zero_elem (A : AbGrp) (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [AbGrp.nsmul, ih, A.zero_add]

lemma ab_nsmul_add (A : AbGrp) (n : Nat) (a b : A.Carrier) :
    A.nsmul n (A.add a b) = A.add (A.nsmul n a) (A.nsmul n b) :=
  (abHomNsmul A n).map_add a b

lemma abHom_map_nsmul {A B : AbGrp} (f : AbHom A B) (n : Nat) (a : A.Carrier) :
    f.toFun (A.nsmul n a) = B.nsmul n (f.toFun a) := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ k ih => simp only [AbGrp.nsmul, f.map_add, ih]

lemma ab_nsmul_pow_surj (A : AbGrp) (p : Nat)
    (hdiv : ∀ x : A.Carrier, ∃ y : A.Carrier, A.nsmul p y = x)
    (n : Nat) (x : A.Carrier) : ∃ y : A.Carrier, A.nsmul (p ^ n) y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp only [Nat.pow_zero, ab_nsmul_one]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih x
    obtain ⟨y, hy⟩ := hdiv z
    refine ⟨y, ?_⟩
    rw [Nat.pow_succ, ab_nsmul_mul, hy, hz]

lemma part1_hom_zero (p : Nat) (G : PDivisibleGroup p) (M : AbGrp) (n : Nat)
    (htors : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero)
    (f : AbHom G.G M) (x : G.G.Carrier) : f.toFun x = M.zero := by
  obtain ⟨y, hy⟩ := ab_nsmul_pow_surj G.G p G.divisible n x
  rw [← hy, abHom_map_nsmul, htors]

/-! ## Section 2: CohomExt1 algebra and Part 2 -/

def coboundaryCocycle (G M : AbGrp) (h : G.Carrier → M.Carrier) (h0 : h G.zero = M.zero) :
    SymCocycle2 G M where
  f x y := M.add (M.add (h x) (h y)) (M.neg (h (G.add x y)))
  sym x y := by rw [M.add_comm (h x) (h y), G.add_comm x y]
  norm_zero x := by
    rw [h0, G.zero_add, M.zero_add, ab_add_right_neg]
  cocycle x y z := by
    rw [G.add_assoc]
    have hL :
        M.add (M.add (M.add (h y) (h z)) (M.neg (h (G.add y z))))
              (M.add (M.add (h x) (h (G.add y z))) (M.neg (h (G.add x (G.add y z))))) =
        M.add (M.add (h x) (M.add (h y) (h z))) (M.neg (h (G.add x (G.add y z)))) := by
      rw [M.add_comm (M.add (M.add (h y) (h z)) _) _]
      rw [ab_add_4, M.add_comm (M.neg (h (G.add x (G.add y z)))) (M.neg (h (G.add y z)))]
      rw [M.add_comm (M.add (h x) (h (G.add y z))) (M.add (h y) (h z))]
      rw [← M.add_assoc (M.add (h y) (h z)) (h x) (h (G.add y z))]
      rw [ab_cancel_mid]
      rw [M.add_comm (M.add (h y) (h z)) (h x)]
    have hR :
        M.add (M.add (M.add (h (G.add x y)) (h z)) (M.neg (h (G.add x (G.add y z)))))
              (M.add (M.add (h x) (h y)) (M.neg (h (G.add x y)))) =
        M.add (M.add (h x) (M.add (h y) (h z))) (M.neg (h (G.add x (G.add y z)))) := by
      rw [M.add_comm (M.add (M.add (h (G.add x y)) (h z)) _) _]
      rw [ab_add_4]
      rw [M.add_comm (h (G.add x y)) (h z), ← M.add_assoc (M.add (h x) (h y)) (h z) (h (G.add x y))]
      rw [ab_cancel_mid, M.add_assoc (h x) (h y) (h z)]
    rw [hL, hR]

lemma cohomExt1Rel_equiv (G M : AbGrp) : Equivalence (CohomExt1Rel G M) where
  refl c := ⟨fun _ => M.zero, rfl, fun x y => by
    dsimp only [symCocycle2Add, symCocycle2Neg]
    rw [ab_add_right_neg, ab_neg_zero, M.zero_add, M.zero_add]⟩
  symm {c1 c2} h := by
    rcases h with ⟨k, k0, hk⟩
    refine ⟨fun x => M.neg (k x), ?_, ?_⟩
    · dsimp only; rw [k0, ab_neg_zero]
    · intro x y
      dsimp only [symCocycle2Add, symCocycle2Neg]
      have h1 := congrArg M.neg (hk x y)
      dsimp only [symCocycle2Add, symCocycle2Neg] at h1
      rw [ab_neg_add, ab_neg_neg, M.add_comm (M.neg (c1.f x y)) (c2.f x y)] at h1
      rw [ab_neg_add, ab_neg_add] at h1
      exact h1
  trans {c1 c2 c3} h12 h23 := by
    rcases h12 with ⟨k1, k1_0, hk1⟩
    rcases h23 with ⟨k2, k2_0, hk2⟩
    refine ⟨fun x => M.add (k1 x) (k2 x), ?_, ?_⟩
    · dsimp only; rw [k1_0, k2_0, M.zero_add]
    · intro x y
      dsimp only [symCocycle2Add, symCocycle2Neg]
      have hadd : M.add (M.add (c1.f x y) (M.neg (c2.f x y))) (M.add (c2.f x y) (M.neg (c3.f x y))) =
          M.add (M.add (M.add (k1 x) (k1 y)) (M.neg (k1 (G.add x y))))
                (M.add (M.add (k2 x) (k2 y)) (M.neg (k2 (G.add x y)))) := by
        have h1 := hk1 x y; have h2 := hk2 x y
        dsimp only [symCocycle2Add, symCocycle2Neg] at h1 h2
        rw [h1, h2]
      rw [ab_add_4, ab_cancel_mid] at hadd
      rw [ab_add_4 M (M.add (k1 x) (k1 y)) _ (M.add (k2 x) (k2 y)) _,
          ab_add_4 M (k1 x) (k1 y) (k2 x) (k2 y), ← ab_neg_add] at hadd
      exact hadd

lemma cohomExt1_eq_iff (G M : AbGrp) (c1 c2 : SymCocycle2 G M) :
    cohomExt1Mk c1 = cohomExt1Mk c2 ↔ CohomExt1Rel G M c1 c2 := by
  constructor
  · intro h
    let S : Setoid (SymCocycle2 G M) := ⟨CohomExt1Rel G M, cohomExt1Rel_equiv G M⟩
    let toQ : CohomExt1 G M → Quotient S :=
      Quot.lift (Quotient.mk S) (fun _ _ hrel => Quotient.sound hrel)
    exact Quotient.exact (congrArg toQ h)
  · intro h
    exact Quot.sound h

lemma cohomExt1_eq_zero_iff (G M : AbGrp) (c : SymCocycle2 G M) :
    cohomExt1Mk c = cohomExt1Zero G M ↔ IsCoboundary2 G M c := by
  unfold cohomExt1Zero
  rw [cohomExt1_eq_iff]
  constructor
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    have h1 := hh x y
    dsimp only [symCocycle2Add, symCocycle2Neg, symCocycle2Zero] at h1
    rw [ab_neg_zero, ab_add_zero] at h1
    exact h1
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    dsimp only [symCocycle2Add, symCocycle2Neg, symCocycle2Zero]
    rw [ab_neg_zero, ab_add_zero]
    exact hh x y

def abHomComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

def abHomAdd {A B : AbGrp} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_add x y := by rw [f.map_add, g.map_add, ab_add_4]

def abHomZero (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.zero_add B.zero).symm

lemma cohomExt1Pullback_congr {A B : AbGrp} {φ ψ : AbHom A B} (M : AbGrp)
    (h : ∀ x : A.Carrier, φ.toFun x = ψ.toFun x) (q : CohomExt1 B M) :
    (cohomExt1Pullback φ M).toFun q = (cohomExt1Pullback ψ M).toFun q := by
  refine Quot.inductionOn q fun c => congrArg cohomExt1Mk ?_
  simp only [SymCocycle2.mk.injEq]
  funext x; funext y
  rw [h x, h y]

lemma cohomExt1Pullback_id (A M : AbGrp) (q : CohomExt1 A M) :
    (cohomExt1Pullback (abHomId A) M).toFun q = q :=
  Quot.inductionOn q fun c => by
    apply congrArg cohomExt1Mk
    cases c; rfl

lemma cohomExt1Pullback_comp {A B C : AbGrp} (ψ : AbHom B C) (φ : AbHom A B) (M : AbGrp)
    (q : CohomExt1 C M) :
    (cohomExt1Pullback (abHomComp ψ φ) M).toFun q =
      (cohomExt1Pullback φ M).toFun ((cohomExt1Pullback ψ M).toFun q) :=
  Quot.inductionOn q fun _ => rfl

lemma cohomExt1Pullback_zero (A B M : AbGrp) (q : CohomExt1 B M) :
    (cohomExt1Pullback (abHomZero A B) M).toFun q = cohomExt1Zero A M :=
  Quot.inductionOn q fun c => congrArg cohomExt1Mk (by
    simp only [abHomZero, symCocycle2Zero, SymCocycle2.mk.injEq]
    funext _; funext _; exact c.norm_zero B.zero)

lemma cohomExt1Pullback_add {A B : AbGrp} (φ ψ : AbHom A B) (M : AbGrp) (q : CohomExt1 B M) :
    (cohomExt1Pullback (abHomAdd φ ψ) M).toFun q =
      (cohomExt1AbGrp A M).add
        ((cohomExt1Pullback φ M).toFun q)
        ((cohomExt1Pullback ψ M).toFun q) := by
  refine Quot.inductionOn q fun c => ?_
  apply Quot.sound
  refine ⟨fun u => M.neg (c.f (φ.toFun u) (ψ.toFun u)), ?_, ?_⟩
  · dsimp only
    rw [abHom_map_zero, c.norm_zero, ab_neg_zero]
  · intro x y
    dsimp only [symCocycle2Add, symCocycle2Neg, abHomAdd]
    let x1 := φ.toFun x
    let x2 := ψ.toFun x
    let y1 := φ.toFun y
    let y2 := ψ.toFun y
    have h1 : M.add (M.add (c.f (B.add x1 x2) (B.add y1 y2)) (c.f x1 x2)) (c.f y1 y2) =
        M.add (M.add (c.f x1 y1) (c.f x2 y2)) (c.f (B.add x1 y1) (B.add x2 y2)) := by
      have step1 := c.cocycle x1 x2 (B.add y1 y2)
      have step2 := c.cocycle x2 y1 y2
      have step3 := c.cocycle y1 x2 y2
      have step4 := c.cocycle x1 y1 (B.add x2 y2)
      rw [← step1]
      rw [M.add_comm (c.f x2 (B.add y1 y2)) (c.f x1 _), M.add_assoc,
          M.add_comm (c.f x2 (B.add y1 y2)) (c.f y1 y2), step2]
      rw [B.add_comm x2 y1, c.sym x2 y1, ← step3]
      have harg : B.add x2 (B.add y1 y2) = B.add y1 (B.add x2 y2) := by
        rw [← B.add_assoc, B.add_comm x2 y1, B.add_assoc]
      rw [harg, M.add_comm (c.f x2 y2) (c.f y1 (B.add x2 y2)), ← M.add_assoc,
          M.add_comm (c.f x1 _) (c.f y1 _), step4]
      rw [M.add_assoc (c.f (B.add x1 y1) (B.add x2 y2)),
          M.add_comm (c.f (B.add x1 y1) (B.add x2 y2))]
    rw [φ.map_add, ψ.map_add]
    change M.add (c.f (B.add x1 x2) (B.add y1 y2)) (M.neg (M.add (c.f x1 y1) (c.f x2 y2))) =
      M.add (M.add (M.neg (c.f x1 x2)) (M.neg (c.f y1 y2)))
            (M.neg (M.neg (c.f (B.add x1 y1) (B.add x2 y2))))
    apply ab_add_right_cancel M (c := M.add (c.f x1 y1) (c.f x2 y2))
    rw [M.add_assoc, M.add_left_neg, ab_add_zero, ab_neg_neg]
    apply ab_add_right_cancel M (c := M.add (c.f x1 x2) (c.f y1 y2))
    rw [← M.add_assoc (c.f (B.add x1 x2) (B.add y1 y2)) (c.f x1 x2) (c.f y1 y2)]
    rw [M.add_comm (M.add (M.neg (c.f x1 x2)) (M.neg (c.f y1 y2)))
          (c.f (B.add x1 y1) (B.add x2 y2))]
    rw [M.add_assoc (c.f (B.add x1 y1) (B.add x2 y2)) _ (M.add (c.f x1 y1) (c.f x2 y2))]
    rw [M.add_assoc (c.f (B.add x1 y1) (B.add x2 y2))]
    rw [M.add_comm (M.add (M.neg (c.f x1 x2)) (M.neg (c.f y1 y2)))
          (M.add (c.f x1 y1) (c.f x2 y2))]
    rw [M.add_assoc (M.add (c.f x1 y1) (c.f x2 y2)),
        ab_add_4 M (M.neg (c.f x1 x2)) (M.neg (c.f y1 y2)) (c.f x1 x2) (c.f y1 y2),
        M.add_left_neg, M.add_left_neg, M.zero_add, ab_add_zero]
    rw [M.add_comm (c.f (B.add x1 y1) (B.add x2 y2))]
    exact h1

lemma cohomExt1Pullback_nsmul (A M : AbGrp) (k : Nat) (q : CohomExt1 A M) :
    (cohomExt1Pullback (abHomNsmul A k) M).toFun q = (cohomExt1AbGrp A M).nsmul k q := by
  induction k with
  | zero =>
    rw [cohomExt1Pullback_congr M (φ := abHomNsmul A 0) (ψ := abHomZero A A) (fun _ => rfl)]
    exact cohomExt1Pullback_zero A A M q
  | succ m ih =>
    have h1 := cohomExt1Pullback_congr M (φ := abHomNsmul A (m + 1))
      (ψ := abHomAdd (abHomId A) (abHomNsmul A m)) (fun _ => rfl) q
    have h2 := cohomExt1Pullback_add (abHomId A) (abHomNsmul A m) M q
    rw [h1, h2, cohomExt1Pullback_id, ih]
    rfl

lemma cohomExt1Pushforward_nsmul (G M : AbGrp) (k : Nat) (q : CohomExt1 G M) :
    (cohomExt1Pushforward G (abHomNsmul M k)).toFun q = (cohomExt1AbGrp G M).nsmul k q := by
  induction k with
  | zero =>
    refine Quot.inductionOn q fun c => congrArg cohomExt1Mk ?_
    simp only [symCocycle2Zero, SymCocycle2.mk.injEq]
    funext _; funext _; rfl
  | succ m ih =>
    have hstep : (cohomExt1Pushforward G (abHomNsmul M (m + 1))).toFun q =
        (cohomExt1AbGrp G M).add q ((cohomExt1Pushforward G (abHomNsmul M m)).toFun q) :=
      Quot.inductionOn q fun c => congrArg cohomExt1Mk (by
        simp only [symCocycle2Add, SymCocycle2.mk.injEq]
        funext _; funext _; rfl)
    exact hstep.trans (congrArg ((cohomExt1AbGrp G M).add q) ih)

lemma cohomExt1_zmod_tors (G : AbGrp) (m : Nat) (hm : 0 < m)
    (q : CohomExt1 G (zmodAbGrp m hm)) :
    (cohomExt1AbGrp G (zmodAbGrp m hm)).nsmul m q = cohomExt1Zero G (zmodAbGrp m hm) := by
  rw [← cohomExt1Pushforward_nsmul]
  refine Quot.inductionOn q fun c => congrArg cohomExt1Mk ?_
  simp only [symCocycle2Zero, SymCocycle2.mk.injEq]
  funext x; funext y
  apply Fin.ext
  change ((zmodAbGrp m hm).nsmul m (c.f x y)).val = 0
  have hval : ∀ (k : Nat) (a : Fin m), ((zmodAbGrp m hm).nsmul k a).val = (k * a.val) % m := by
    intro k a
    induction k with
    | zero => simp only [AbGrp.nsmul, Nat.zero_mul, Nat.zero_mod]; rfl
    | succ r ih =>
      change (a.val + ((zmodAbGrp m hm).nsmul r a).val) % m = _
      rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm (r * a.val) a.val]
  exact (hval m (c.f x y)).trans (Nat.mul_mod_right m (c.f x y).val)

lemma dieudonne_nsmul_level (p : Nat) (G : PDivisibleGroup p) (k : Nat)
    (ξ : DieudonneMod p G) (n : Nat) :
    ((dieudonneAbGrp p G).nsmul k ξ).level n =
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).nsmul k (ξ.level n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (cohomExt1AbGrp G.G _).add (ξ.level n) (((dieudonneAbGrp p G).nsmul m ξ).level n) = _
    rw [ih]
    rfl

lemma part2_dieudonne_frob_versch (p : Nat) (G : PDivisibleGroup p) (ξ : DieudonneMod p G) :
    (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun ξ) =
      (dieudonneAbGrp p G).nsmul p ξ ∧
    (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun ξ) =
      (dieudonneAbGrp p G).nsmul p ξ := by
  have hext : ∀ {u v : DieudonneMod p G}, (∀ n, u.level n = v.level n) → u = v := by
    intro u v h
    cases u; cases v
    have hl : _ = _ := funext h
    cases hl
    rfl
  constructor
  · apply hext; intro n
    change (cohomExt1Pullback G.Frob _).toFun ((cohomExt1Pullback G.Versch _).toFun (ξ.level n)) = _
    rw [← cohomExt1Pullback_comp]
    rw [cohomExt1Pullback_congr _ (φ := abHomComp G.Versch G.Frob) (ψ := abHomNsmul G.G p)
          (fun x => G.versch_frob x)]
    rw [cohomExt1Pullback_nsmul, ← dieudonne_nsmul_level]
  · apply hext; intro n
    change (cohomExt1Pullback G.Versch _).toFun ((cohomExt1Pullback G.Frob _).toFun (ξ.level n)) = _
    rw [← cohomExt1Pullback_comp]
    rw [cohomExt1Pullback_congr _ (φ := abHomComp G.Frob G.Versch) (ψ := abHomNsmul G.G p)
          (fun x => G.frob_versch x)]
    rw [cohomExt1Pullback_nsmul, ← dieudonne_nsmul_level]

/-! ## Section 3: Exactness of CohomExt1 (Part 3) -/

def extAbGrp (G M : AbGrp) (c : SymCocycle2 G M) : AbGrp where
  Carrier := G.Carrier × M.Carrier
  zero := (G.zero, M.zero)
  add x y := (G.add x.1 y.1, M.add (M.add x.2 y.2) (c.f x.1 y.1))
  neg x := (G.neg x.1, M.neg (M.add x.2 (c.f x.1 (G.neg x.1))))
  add_assoc x y z := by
    apply Prod.ext
    · exact G.add_assoc x.1 y.1 z.1
    · dsimp only
      have hL : M.add (M.add (M.add (M.add x.2 y.2) (c.f x.1 y.1)) z.2) (c.f (G.add x.1 y.1) z.1) =
          M.add (M.add (M.add x.2 y.2) z.2) (M.add (c.f (G.add x.1 y.1) z.1) (c.f x.1 y.1)) := by
        rw [M.add_assoc (M.add x.2 y.2) (c.f x.1 y.1) z.2, M.add_comm (c.f x.1 y.1) z.2,
            ← M.add_assoc (M.add x.2 y.2) z.2 (c.f x.1 y.1), M.add_assoc _ (c.f x.1 y.1) _,
            M.add_comm (c.f x.1 y.1) (c.f (G.add x.1 y.1) z.1)]
      have hR : M.add (M.add x.2 (M.add (M.add y.2 z.2) (c.f y.1 z.1))) (c.f x.1 (G.add y.1 z.1)) =
          M.add (M.add (M.add x.2 y.2) z.2) (M.add (c.f y.1 z.1) (c.f x.1 (G.add y.1 z.1))) := by
        rw [← M.add_assoc x.2 (M.add y.2 z.2) (c.f y.1 z.1), M.add_assoc x.2 y.2 z.2, M.add_assoc]
      rw [hL, hR, c.cocycle x.1 y.1 z.1]
  zero_add x := by
    apply Prod.ext
    · exact G.zero_add x.1
    · dsimp only; rw [M.zero_add, c.norm_zero, ab_add_zero]
  add_comm x y := by
    apply Prod.ext
    · exact G.add_comm x.1 y.1
    · dsimp only; rw [M.add_comm x.2 y.2, c.sym x.1 y.1]
  add_left_neg x := by
    apply Prod.ext
    · exact G.add_left_neg x.1
    · dsimp only
      rw [M.add_assoc, c.sym (G.neg x.1) x.1, M.add_left_neg]

lemma part3_exact (p : Nat) (A B C : PDivisibleGroup p)
    (f : AbHom A.G B.G) (g : AbHom B.G C.G)
    (hse : IsShortExact f g)
    (hs : ∃ s : C.G.Carrier → B.G.Carrier, ∀ c, g.toFun (s c) = c)
    (M : AbGrp) (n : Nat)
    (htors : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) :
    (∀ x y : CohomExt1 C.G M,
      (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y → x = y) ∧
    (∀ y : CohomExt1 B.G M,
      (cohomExt1Pullback f M).toFun y = cohomExt1Zero A.G M ↔
      ∃ x : CohomExt1 C.G M, (cohomExt1Pullback g M).toFun x = y) := by
  classical
  rcases hse with ⟨hf_inj, _, h_exact⟩
  rcases hs with ⟨s_raw, hs_raw⟩
  have hgf : ∀ a : A.G.Carrier, g.toFun (f.toFun a) = C.G.zero := fun a =>
    (h_exact (f.toFun a)).mpr ⟨a, rfl⟩
  constructor
  · intro x y hxy
    have hsub : (cohomExt1Pullback g M).toFun ((cohomExt1AbGrp C.G M).add x ((cohomExt1AbGrp C.G M).neg y)) =
        cohomExt1Zero B.G M := by
      let x' : (cohomExt1AbGrp C.G M).Carrier := x
      let y' : (cohomExt1AbGrp C.G M).Carrier := y
      have h1 := (cohomExt1Pullback g M).map_add x' ((cohomExt1AbGrp C.G M).neg y')
      have h2 := abHom_map_neg (cohomExt1Pullback g M) y'
      exact h1.trans ((congrArg ((cohomExt1AbGrp B.G M).add ((cohomExt1Pullback g M).toFun x'))
        (h2.trans (congrArg (cohomExt1AbGrp B.G M).neg hxy.symm))).trans
        (ab_add_right_neg (cohomExt1AbGrp B.G M) _))
    have hzero : ∀ z : CohomExt1 C.G M,
        (cohomExt1Pullback g M).toFun z = cohomExt1Zero B.G M → z = cohomExt1Zero C.G M := by
      intro z hz
      refine Quot.inductionOn z (fun c hc => ?_) hz
      change cohomExt1Mk _ = cohomExt1Zero B.G M at hc
      change cohomExt1Mk c = cohomExt1Zero C.G M
      rw [cohomExt1_eq_zero_iff] at hc ⊢
      rcases hc with ⟨h, h0, hh⟩
      let hf_hom : AbHom A.G M :=
        { toFun := fun a => h (f.toFun a)
          map_add := fun a1 a2 => by
            have hstep := hh (f.toFun a1) (f.toFun a2)
            dsimp only at hstep
            rw [hgf a1, c.norm_zero, ← f.map_add] at hstep
            exact ((ab_sub_eq_zero M _ _).mp hstep.symm).symm }
      have hf_zero : ∀ a : A.G.Carrier, h (f.toFun a) = M.zero :=
        part1_hom_zero p A M n htors hf_hom
      have hg_eq : ∀ b1 b2 : B.G.Carrier, g.toFun b1 = g.toFun b2 → h b1 = h b2 := by
        intro b1 b2 hgb
        have hdiff0 : g.toFun (B.G.add b1 (B.G.neg b2)) = C.G.zero := by
          rw [g.map_add, abHom_map_neg, hgb, ab_add_right_neg]
        obtain ⟨a, ha⟩ := (h_exact _).mp hdiff0
        have hb1 : b1 = B.G.add (f.toFun a) b2 := ab_eq_of_sub_eq B.G ha.symm
        have hstep := hh (f.toFun a) b2
        dsimp only at hstep
        rw [hgf a, c.norm_zero, hf_zero a, M.zero_add, ← hb1] at hstep
        exact ((ab_sub_eq_zero M (h b2) (h b1)).mp hstep.symm).symm
      refine ⟨fun u => h (s_raw u), ?_, ?_⟩
      · have hg0 : g.toFun (s_raw C.G.zero) = g.toFun B.G.zero := by
          rw [hs_raw C.G.zero, abHom_map_zero]
        dsimp only
        rw [hg_eq _ _ hg0, h0]
      · intro u v
        have hguv : g.toFun (s_raw (C.G.add u v)) = g.toFun (B.G.add (s_raw u) (s_raw v)) := by
          rw [hs_raw, g.map_add, hs_raw, hs_raw]
        dsimp only
        rw [hg_eq _ _ hguv]
        have hstep := hh (s_raw u) (s_raw v)
        dsimp only at hstep
        rw [hs_raw u, hs_raw v] at hstep
        exact hstep
    have hxy0 := hzero _ hsub
    exact (ab_sub_eq_zero (cohomExt1AbGrp C.G M) x y).mp hxy0
  · intro y
    constructor
    · refine Quot.inductionOn y fun d hd => ?_
      change cohomExt1Mk _ = cohomExt1Zero A.G M at hd
      rw [cohomExt1_eq_zero_iff] at hd
      rcases hd with ⟨hA, hA0, hhA⟩
      let hB : B.G.Carrier → M.Carrier := fun b =>
        if hex : ∃ a : A.G.Carrier, f.toFun a = b then hA (Classical.choose hex) else M.zero
      have hhB_f : ∀ a : A.G.Carrier, hB (f.toFun a) = hA a := by
        intro a
        have hex : ∃ a' : A.G.Carrier, f.toFun a' = f.toFun a := ⟨a, rfl⟩
        dsimp only [hB]
        rw [dif_pos hex]
        exact congrArg hA (hf_inj _ _ (Classical.choose_spec hex))
      have hhB0 : hB B.G.zero = M.zero := by
        rw [← abHom_map_zero f, hhB_f, hA0]
      let d' : SymCocycle2 B.G M :=
        symCocycle2Add B.G M d (symCocycle2Neg B.G M (coboundaryCocycle B.G M hB hhB0))
      have hd'_eq : cohomExt1Mk d' = cohomExt1Mk d := by
        rw [cohomExt1_eq_iff]
        refine ⟨fun x => M.neg (hB x), ?_, ?_⟩
        · dsimp only; rw [hhB0, ab_neg_zero]
        · intro x y
          dsimp only [d', symCocycle2Add, symCocycle2Neg, coboundaryCocycle]
          rw [M.add_comm (d.f x y), M.add_assoc, ab_add_right_neg, ab_add_zero,
              ab_neg_add, ab_neg_add]
      have hd'_f : ∀ a1 a2 : A.G.Carrier, d'.f (f.toFun a1) (f.toFun a2) = M.zero := by
        intro a1 a2
        dsimp only [d', symCocycle2Add, symCocycle2Neg, coboundaryCocycle]
        rw [← f.map_add, hhB_f a1, hhB_f a2, hhB_f (A.G.add a1 a2), ← hhA a1 a2, ab_add_right_neg]
      let s0 : C.G.Carrier → B.G.Carrier := fun u => if u = C.G.zero then B.G.zero else s_raw u
      have hs0_zero : s0 C.G.zero = B.G.zero := if_pos rfl
      have hs0_sec : ∀ u : C.G.Carrier, g.toFun (s0 u) = u := by
        intro u
        dsimp only [s0]
        by_cases hu : u = C.G.zero
        · rw [if_pos hu, hu, abHom_map_zero]
        · rw [if_neg hu, hs_raw u]
      have ha_ex : ∀ b : B.G.Carrier, ∃ a : A.G.Carrier, b = B.G.add (s0 (g.toFun b)) (f.toFun a) := by
        intro b
        have hg0 : g.toFun (B.G.add b (B.G.neg (s0 (g.toFun b)))) = C.G.zero := by
          rw [g.map_add, abHom_map_neg, hs0_sec, ab_add_right_neg]
        obtain ⟨a, ha⟩ := (h_exact _).mp hg0
        have hb : b = B.G.add (f.toFun a) (s0 (g.toFun b)) := ab_eq_of_sub_eq B.G ha.symm
        exact ⟨a, hb.trans (B.G.add_comm _ _)⟩
      let a_of : B.G.Carrier → A.G.Carrier := fun b => Classical.choose (ha_ex b)
      have ha_of_spec : ∀ b : B.G.Carrier, b = B.G.add (s0 (g.toFun b)) (f.toFun (a_of b)) :=
        fun b => Classical.choose_spec (ha_ex b)
      let q : B.G.Carrier → M.Carrier := fun b => d'.f (s0 (g.toFun b)) (f.toFun (a_of b))
      have hq0 : q B.G.zero = M.zero := by
        dsimp only [q]
        rw [abHom_map_zero g, hs0_zero, d'.norm_zero]
      let d'' : SymCocycle2 B.G M := symCocycle2Add B.G M d' (coboundaryCocycle B.G M q hq0)
      have hd''_eq : cohomExt1Mk d'' = cohomExt1Mk d := by
        rw [← hd'_eq, cohomExt1_eq_iff]
        refine ⟨q, hq0, fun x y => ?_⟩
        dsimp only [d'', symCocycle2Add, symCocycle2Neg, coboundaryCocycle]
        rw [M.add_comm (d'.f x y) _, M.add_assoc _ (d'.f x y) (M.neg (d'.f x y)),
            ab_add_right_neg, ab_add_zero]
      let E := extAbGrp B.G M d'
      let f_lift : AbHom A.G E :=
        { toFun := fun a => (f.toFun a, M.zero)
          map_add := fun a1 a2 => by
            apply Prod.ext
            · exact f.map_add a1 a2
            · dsimp only [E, extAbGrp]
              rw [M.zero_add, hd'_f a1 a2, M.zero_add] }
      have hσ_decomp : ∀ b : B.G.Carrier,
          (b, q b) = E.add (s0 (g.toFun b), M.zero) (f_lift.toFun (a_of b)) := by
        intro b
        apply Prod.ext
        · exact ha_of_spec b
        · dsimp only [E, extAbGrp, f_lift, q]
          rw [M.zero_add, M.zero_add]
      have hd''_E : ∀ b1 b2 : B.G.Carrier,
          E.add (b1, q b1) (E.add (b2, q b2) (E.neg (B.G.add b1 b2, q (B.G.add b1 b2)))) =
            (B.G.zero, d''.f b1 b2) := by
        intro b1 b2
        apply ab_add_right_cancel E (c := (B.G.add b1 b2, q (B.G.add b1 b2)))
        have ha1 := E.add_assoc (b1, q b1)
          (E.add (b2, q b2) (E.neg (B.G.add b1 b2, q (B.G.add b1 b2))))
          (B.G.add b1 b2, q (B.G.add b1 b2))
        have ha2 := E.add_assoc (b2, q b2)
          (E.neg (B.G.add b1 b2, q (B.G.add b1 b2)))
          (B.G.add b1 b2, q (B.G.add b1 b2))
        have ha3 := E.add_left_neg (B.G.add b1 b2, q (B.G.add b1 b2))
        have ha4 := ab_add_zero E (b2, q b2)
        rw [ha1, ha2, ha3, ha4]
        apply Prod.ext
        · dsimp only [E, extAbGrp]; rw [B.G.zero_add]
        · dsimp only [E, extAbGrp, d'', symCocycle2Add, coboundaryCocycle]
          rw [d'.norm_zero, ab_add_zero]
          rw [M.add_comm (M.add (q b1) (q b2)) (M.neg (q (B.G.add b1 b2))),
              M.add_assoc (d'.f b1 b2), M.add_comm (M.neg (q (B.G.add b1 b2))) (M.add (q b1) (q b2)),
              M.add_assoc (M.add (q b1) (q b2)) (M.neg (q (B.G.add b1 b2))) (q (B.G.add b1 b2)),
              M.add_left_neg, ab_add_zero, M.add_comm (d'.f b1 b2) (M.add (q b1) (q b2))]
      have ha_diff : ∀ b1 b2 : B.G.Carrier,
          f.toFun (A.G.add (A.G.add (a_of b1) (a_of b2)) (A.G.neg (a_of (B.G.add b1 b2)))) =
            B.G.add (s0 (C.G.add (g.toFun b1) (g.toFun b2)))
                    (B.G.neg (B.G.add (s0 (g.toFun b1)) (s0 (g.toFun b2)))) := by
        intro b1 b2
        rw [f.map_add, f.map_add, abHom_map_neg]
        apply ab_add_right_cancel B.G (c := B.G.add (s0 (g.toFun b1)) (s0 (g.toFun b2)))
        rw [B.G.add_assoc (s0 (C.G.add (g.toFun b1) (g.toFun b2))), B.G.add_left_neg, ab_add_zero]
        rw [B.G.add_assoc (B.G.add (f.toFun (a_of b1)) (f.toFun (a_of b2))),
            B.G.add_comm (B.G.neg (f.toFun (a_of (B.G.add b1 b2)))) _]
        apply ab_add_right_cancel B.G (c := f.toFun (a_of (B.G.add b1 b2)))
        have hb1 := ha_of_spec b1
        have hb2 := ha_of_spec b2
        have hb12 := ha_of_spec (B.G.add b1 b2)
        rw [g.map_add] at hb12
        rw [← hb12]
        rw [B.G.add_assoc (B.G.add (f.toFun (a_of b1)) (f.toFun (a_of b2))),
            B.G.add_assoc (B.G.add (s0 (g.toFun b1)) (s0 (g.toFun b2))),
            B.G.add_left_neg, ab_add_zero]
        have hbr : B.G.add b1 b2 =
            B.G.add (B.G.add (s0 (g.toFun b1)) (f.toFun (a_of b1)))
                    (B.G.add (s0 (g.toFun b2)) (f.toFun (a_of b2))) := by
          rw [← hb1, ← hb2]
        rw [hbr, ab_add_4, B.G.add_comm (f.toFun (a_of b1)) (s0 (g.toFun b1)),
            B.G.add_comm (f.toFun (a_of b2)) (s0 (g.toFun b2))]
      have hd''_step : ∀ x1 x2 : B.G.Carrier,
          (B.G.zero, d''.f x1 x2) =
          E.add
            (E.add (s0 (g.toFun x1), M.zero)
              (E.add (s0 (g.toFun x2), M.zero)
                     (E.neg (s0 (C.G.add (g.toFun x1) (g.toFun x2)), M.zero))))
            (B.G.add (s0 (C.G.add (g.toFun x1) (g.toFun x2)))
                     (B.G.neg (B.G.add (s0 (g.toFun x1)) (s0 (g.toFun x2)))), M.zero) := by
        intro x1 x2
        rw [← hd''_E x1 x2, hσ_decomp x1, hσ_decomp x2, hσ_decomp (B.G.add x1 x2), g.map_add]
        have hneg := ab_neg_add E (s0 (C.G.add (g.toFun x1) (g.toFun x2)), M.zero)
          (f_lift.toFun (a_of (B.G.add x1 x2)))
        have hre := ab_add_6_rearrange E
          (s0 (g.toFun x1), M.zero) (f_lift.toFun (a_of x1))
          (s0 (g.toFun x2), M.zero) (f_lift.toFun (a_of x2))
          (E.neg (s0 (C.G.add (g.toFun x1) (g.toFun x2)), M.zero))
          (E.neg (f_lift.toFun (a_of (B.G.add x1 x2))))
        have hfn := (abHom_map_neg f_lift (a_of (B.G.add x1 x2))).symm
        have hfa1 := (f_lift.map_add (a_of x1) (a_of x2)).symm
        have hfa2 := (f_lift.map_add (A.G.add (a_of x1) (a_of x2)) (A.G.neg (a_of (B.G.add x1 x2)))).symm
        have hfl : f_lift.toFun (A.G.add (A.G.add (a_of x1) (a_of x2)) (A.G.neg (a_of (B.G.add x1 x2)))) =
            (B.G.add (s0 (C.G.add (g.toFun x1) (g.toFun x2)))
                     (B.G.neg (B.G.add (s0 (g.toFun x1)) (s0 (g.toFun x2)))), M.zero) := by
          apply Prod.ext
          · exact ha_diff x1 x2
          · rfl
        rw [hneg, hre, hfn, hfa1, hfa2, hfl]
      have hd''_inv : ∀ b1 b2 : B.G.Carrier,
          d''.f b1 b2 = d''.f (s0 (g.toFun b1)) (s0 (g.toFun b2)) := by
        intro b1 b2
        have h1 := hd''_step b1 b2
        have h2 := hd''_step (s0 (g.toFun b1)) (s0 (g.toFun b2))
        rw [hs0_sec, hs0_sec] at h2
        exact congrArg Prod.snd (h1.trans h2.symm)
      let c : SymCocycle2 C.G M :=
        { f := fun x1 x2 => d''.f (s0 x1) (s0 x2)
          sym := fun x1 x2 => d''.sym (s0 x1) (s0 x2)
          norm_zero := fun x2 => by rw [hs0_zero, d''.norm_zero]
          cocycle := fun x1 x2 x3 => by
            have hcoc := d''.cocycle (s0 x1) (s0 x2) (s0 x3)
            have h1 : d''.f (s0 x1) (B.G.add (s0 x2) (s0 x3)) = d''.f (s0 x1) (s0 (C.G.add x2 x3)) := by
              rw [hd''_inv (s0 x1) (B.G.add (s0 x2) (s0 x3)), hs0_sec, g.map_add, hs0_sec, hs0_sec]
            have h2 : d''.f (B.G.add (s0 x1) (s0 x2)) (s0 x3) = d''.f (s0 (C.G.add x1 x2)) (s0 x3) := by
              rw [hd''_inv (B.G.add (s0 x1) (s0 x2)) (s0 x3), g.map_add, hs0_sec, hs0_sec, hs0_sec]
            rw [h1, h2] at hcoc
            exact hcoc }
      refine ⟨cohomExt1Mk c, ?_⟩
      change (cohomExt1Pullback g M).toFun (cohomExt1Mk c) = cohomExt1Mk d
      rw [← hd''_eq]
      apply congrArg cohomExt1Mk
      simp only [d'', symCocycle2Add, coboundaryCocycle, SymCocycle2.mk.injEq]
      funext x1; funext x2
      exact (hd''_inv x1 x2).symm
    · rintro ⟨x, rfl⟩
      rw [← cohomExt1Pullback_comp]
      rw [cohomExt1Pullback_congr _ (φ := abHomComp g f) (ψ := abHomZero A.G C.G) hgf]
      exact cohomExt1Pullback_zero A.G C.G M x

/-! ## Section 4: Explicit Dieudonne module for Q_p / Z_p and mu_{p^infty} (Part 4) -/

lemma qpRel_equiv (p : Nat) (hp : 0 < p) : Equivalence (qpRel p) where
  refl x := rfl
  symm {x y} h := by
    unfold qpRel at *
    rw [Nat.add_comm y.2 x.2]
    exact h.symm
  trans {x y z} hxy hyz := by
    unfold qpRel at *
    have hmul : ∀ (u v m k : Nat), u % m = v % m → (u * k) % (m * k) = (v * k) % (m * k) := by
      intro u v m k h
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]
    have h1 := hmul _ _ _ (p ^ z.2) hxy
    have h2 := hmul _ _ _ (p ^ x.2) hyz
    have hexp1 : p ^ (x.2 + y.2) * p ^ z.2 = p ^ (x.2 + y.2 + z.2) := by
      rw [← Nat.pow_add]
    have hexp2 : p ^ (y.2 + z.2) * p ^ x.2 = p ^ (x.2 + y.2 + z.2) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hexp1] at h1
    rw [hexp2] at h2
    have hmid : (y.1 * p ^ x.2) * p ^ z.2 = (y.1 * p ^ z.2) * p ^ x.2 := by
      rw [Nat.mul_right_comm]
    rw [hmid, h2] at h1
    have hexp3 : p ^ (x.2 + z.2) * p ^ y.2 = p ^ (x.2 + y.2 + z.2) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hr1 : x.1 * p ^ y.2 * p ^ z.2 = x.1 * p ^ z.2 * p ^ y.2 := by rw [Nat.mul_right_comm]
    have hr2 : z.1 * p ^ y.2 * p ^ x.2 = z.1 * p ^ x.2 * p ^ y.2 := by rw [Nat.mul_right_comm]
    rw [hr1, hr2, ← hexp3] at h1
    rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at h1
    exact Nat.mul_right_cancel (Nat.pow_pos hp) h1

lemma qp_exact {p : Nat} (hp : 0 < p) {x y : Nat × Nat}
    (h : Quot.mk (qpRel p) x = Quot.mk (qpRel p) y) : qpRel p x y := by
  let S : Setoid (Nat × Nat) := ⟨qpRel p, qpRel_equiv p hp⟩
  let toQ : QpModZp p → Quotient S :=
    Quot.lift (Quotient.mk S) (fun _ _ hrel => Quotient.sound hrel)
  exact Quotient.exact (congrArg toQ h)

lemma qp_nsmul (p : Nat) (hp : 0 < p) (m a k : Nat) :
    (qpModZpAbGrp p hp).nsmul m (Quot.mk (qpRel p) (a, k)) = Quot.mk (qpRel p) (m * a, k) := by
  induction m with
  | zero =>
    exact Quot.sound (by
      show (0 * p ^ k) % p ^ (0 + k) = (0 * a * p ^ 0) % p ^ (0 + k)
      simp only [Nat.zero_mul])
  | succ r ih =>
    simp only [AbGrp.nsmul]
    rw [ih]
    exact Quot.sound (by
      show ((a * p ^ k + r * a * p ^ k) * p ^ k) % p ^ (k + k + k) =
           ((r + 1) * a * p ^ (k + k)) % p ^ (k + k + k)
      rw [Nat.add_mul r 1 a, Nat.one_mul, Nat.add_comm (r * a) a,
          Nat.add_mul, Nat.add_mul,
          Nat.mul_assoc a (p ^ k) (p ^ k), ← Nat.pow_add,
          Nat.mul_assoc (r * a) (p ^ k) (p ^ k), ← Nat.pow_add])

def qpE (p : Nat) (k : Nat) : QpModZp p := Quot.mk (qpRel p) (1, k)

lemma qpE_zero (p : Nat) (hp : 0 < p) : qpE p 0 = (qpModZpAbGrp p hp).zero :=
  Quot.sound (by
    show (1 * p ^ 0) % p ^ (0 + 0) = (0 * p ^ 0) % p ^ (0 + 0)
    simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.mod_one])

lemma qp_nsmul_p_e (p : Nat) (hp : 0 < p) (k : Nat) :
    (qpModZpAbGrp p hp).nsmul p (qpE p (k + 1)) = qpE p k := by
  unfold qpE
  rw [qp_nsmul]
  exact Quot.sound (by
    show (p * 1 * p ^ k) % p ^ (k + 1 + k) = (1 * p ^ (k + 1)) % p ^ (k + 1 + k)
    rw [Nat.mul_one, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (p ^ k) p])

lemma qp_nsmul_pow_e (p : Nat) (hp : 0 < p) (m k : Nat) :
    (qpModZpAbGrp p hp).nsmul (p ^ m) (qpE p (k + m)) = qpE p k := by
  induction m with
  | zero => rw [Nat.pow_zero, Nat.add_zero]; exact ab_nsmul_one (qpModZpAbGrp p hp) (qpE p k)
  | succ r ih =>
    have h1 := congrArg (fun t => (qpModZpAbGrp p hp).nsmul t (qpE p (k + (r + 1)))) (Nat.pow_succ p r)
    have h2 := ab_nsmul_mul (qpModZpAbGrp p hp) (p ^ r) p (qpE p (k + (r + 1)))
    have h3 : (qpModZpAbGrp p hp).nsmul p (qpE p (k + (r + 1))) = qpE p (k + r) := by
      have hexp : k + (r + 1) = (k + r) + 1 := (Nat.add_assoc k r 1).symm
      rw [hexp, qp_nsmul_p_e]
    exact h1.trans (h2.trans ((congrArg ((qpModZpAbGrp p hp).nsmul (p ^ r)) h3).trans ih))

lemma zmod_nsmul_val (m : Nat) (hm : 0 < m) (k : Nat) (a : Fin m) :
    ((zmodAbGrp m hm).nsmul k a).val = (k * a.val) % m := by
  induction k with
  | zero => simp only [AbGrp.nsmul, Nat.zero_mul, Nat.zero_mod]; rfl
  | succ r ih =>
    change (a.val + ((zmodAbGrp m hm).nsmul r a).val) % m = _
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm (r * a.val) a.val]

lemma zmod_nsmul_self (m : Nat) (hm : 0 < m) (a : Fin m) :
    (zmodAbGrp m hm).nsmul m a = (zmodAbGrp m hm).zero := by
  apply Fin.ext
  rw [zmod_nsmul_val]
  exact Nat.mul_mod_right m a.val

lemma zmod_nsmul_one (m : Nat) (hm : 0 < m) (k : Nat) :
    (zmodAbGrp m hm).nsmul k ⟨1 % m, Nat.mod_lt 1 hm⟩ = ⟨k % m, Nat.mod_lt k hm⟩ := by
  apply Fin.ext
  rw [zmod_nsmul_val]
  dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]

def abSum (A : AbGrp) (f : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | k + 1 => A.add (abSum A f k) (f k)

lemma abSum_add (A : AbGrp) (f g : Nat → A.Carrier) (k : Nat) :
    abSum A (fun j => A.add (f j) (g j)) k = A.add (abSum A f k) (abSum A g k) := by
  induction k with
  | zero => simp only [abSum, A.zero_add]
  | succ r ih =>
    simp only [abSum, ih, ab_add_4]

lemma abSum_neg (A : AbGrp) (f : Nat → A.Carrier) (k : Nat) :
    abSum A (fun j => A.neg (f j)) k = A.neg (abSum A f k) := by
  induction k with
  | zero => simp only [abSum, ab_neg_zero]
  | succ r ih =>
    simp only [abSum, ih, ab_neg_add]

lemma abSum_const (A : AbGrp) (u : A.Carrier) (k : Nat) :
    abSum A (fun _ => u) k = A.nsmul k u := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [abSum, ih, ab_nsmul_succ, A.add_comm]

lemma abSum_telescope (A : AbGrp) (h : Nat → A.Carrier) (k : Nat) :
    abSum A (fun j => A.add (h j) (A.neg (h (j + 1)))) k = A.add (h 0) (A.neg (h k)) := by
  induction k with
  | zero => simp only [abSum, ab_add_right_neg]
  | succ r ih =>
    simp only [abSum, ih]
    rw [← A.add_assoc (A.add (h 0) (A.neg (h r))) (h r) (A.neg (h (r + 1))),
        A.add_assoc (h 0) (A.neg (h r)) (h r), A.add_left_neg, ab_add_zero]

lemma abSum_hom {A B : AbGrp} (f : AbHom A B) (g : Nat → A.Carrier) (k : Nat) :
    f.toFun (abSum A g k) = abSum B (fun j => f.toFun (g j)) k := by
  induction k with
  | zero => exact abHom_map_zero f
  | succ r ih => simp only [abSum, f.map_add, ih]

lemma ext_nsmul_snd (G M : AbGrp) (c : SymCocycle2 G M) (k : Nat) (x : G.Carrier) :
    (extAbGrp G M c).nsmul k (x, M.zero) =
      (G.nsmul k x, abSum M (fun j => c.f x (G.nsmul j x)) k) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [AbGrp.nsmul, ih]
    apply Prod.ext
    · rfl
    · dsimp only [extAbGrp, abSum]
      rw [M.zero_add]

lemma ext_nsmul_zero_fst (G M : AbGrp) (c : SymCocycle2 G M) (k : Nat) (m : M.Carrier) :
    (extAbGrp G M c).nsmul k (G.zero, m) = (G.zero, M.nsmul k m) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    simp only [AbGrp.nsmul, ih]
    apply Prod.ext
    · exact G.zero_add G.zero
    · dsimp only [extAbGrp]
      rw [c.norm_zero, ab_add_zero]

lemma ext_add_zero_snd (G M : AbGrp) (c : SymCocycle2 G M) (x : G.Carrier) (m : M.Carrier) :
    (extAbGrp G M c).add (x, M.zero) (G.zero, m) = (x, m) := by
  apply Prod.ext
  · exact ab_add_zero G x
  · dsimp only [extAbGrp]; rw [M.zero_add, c.sym, c.norm_zero, ab_add_zero]

def phiRaw (p : Nat) (hp : 0 < p) (n : Nat)
    (c : SymCocycle2 (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))) :
    Fin (p ^ n) :=
  abSum (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
    (fun j => c.f (qpE p n) ((qpModZpAbGrp p hp).nsmul j (qpE p n))) (p ^ n)

lemma phiRaw_eq_of_rel (p : Nat) (hp : 0 < p) (n : Nat)
    (c1 c2 : SymCocycle2 (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
    (hrel : CohomExt1Rel (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) c1 c2) :
    phiRaw p hp n c1 = phiRaw p hp n c2 := by
  let Q := qpModZpAbGrp p hp
  let Z := zmodAbGrp (p ^ n) (Nat.pow_pos hp)
  rcases hrel with ⟨h, h0, hh⟩
  have hdiff : Z.add (phiRaw p hp n c1) (Z.neg (phiRaw p hp n c2)) = Z.zero := by
    unfold phiRaw
    rw [← abSum_neg Z, ← abSum_add Z]
    have hfun : (fun j => Z.add (c1.f (qpE p n) (Q.nsmul j (qpE p n)))
                                 (Z.neg (c2.f (qpE p n) (Q.nsmul j (qpE p n))))) =
        (fun j => Z.add (h (qpE p n))
                        (Z.add (h (Q.nsmul j (qpE p n)))
                               (Z.neg (h (Q.nsmul (j + 1) (qpE p n)))))) := by
      funext j
      have hj := hh (qpE p n) (Q.nsmul j (qpE p n))
      dsimp only [symCocycle2Add, symCocycle2Neg] at hj
      exact hj.trans (Z.add_assoc _ _ _)
    rw [hfun, abSum_add Z, abSum_const Z, abSum_telescope Z (fun j => h (Q.nsmul j (qpE p n)))]
    have hz := zmod_nsmul_self (p ^ n) (Nat.pow_pos hp) (h (qpE p n))
    have h0_nsmul : Q.nsmul 0 (qpE p n) = Q.zero := rfl
    rw [hz, Z.zero_add, h0_nsmul]
    have hpn : Q.nsmul (p ^ n) (qpE p n) = Q.zero := by
      have h1 := qp_nsmul_pow_e p hp n 0
      rw [Nat.zero_add, qpE_zero p hp] at h1
      exact h1
    rw [hpn, h0, ab_add_right_neg]
  exact (ab_sub_eq_zero Z _ _).mp hdiff

def phiHom (p : Nat) (hp : 0 < p) (n : Nat) :
    AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
          (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) where
  toFun := Quot.lift (phiRaw p hp n) (fun c1 c2 h => phiRaw_eq_of_rel p hp n c1 c2 h)
  map_add a b :=
    Quot.inductionOn a fun c1 => Quot.inductionOn b fun c2 => by
      dsimp only [cohomExt1AbGrp, cohomExt1Add, cohomExt1Mk, phiRaw, symCocycle2Add]
      exact abSum_add (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) _ _ (p ^ n)

lemma phiHom_inj (p : Nat) (hp : 0 < p) (n : Nat)
    (x : CohomExt1 (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
    (hx : (phiHom p hp n).toFun x = (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).zero) :
    x = cohomExt1Zero (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) := by
  let Q := qpModZpAbGrp p hp
  let Z := zmodAbGrp (p ^ n) (Nat.pow_pos hp)
  refine Quot.inductionOn x (fun c hc => ?_) hx
  change cohomExt1Mk c = cohomExt1Zero (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
  rw [cohomExt1_eq_zero_iff]
  let E := extAbGrp Q Z c
  have hphi0 : E.nsmul (p ^ n) (qpE p n, Z.zero) = E.zero := by
    have hpow := ext_nsmul_snd Q Z c (p ^ n) (qpE p n)
    refine hpow.trans (Prod.ext ?_ hc)
    have h1 := qp_nsmul_pow_e p hp n 0
    rw [Nat.zero_add, qpE_zero p hp] at h1
    exact h1
  let s_seq : Nat → E.Carrier := fun k => E.nsmul (p ^ n) (qpE p (k + n), Z.zero)
  have hs_seq0 : s_seq 0 = E.zero := by
    dsimp only [s_seq]; rw [Nat.zero_add]; exact hphi0
  have hs_seq_fst : ∀ k : Nat, (s_seq k).1 = qpE p k := by
    intro k
    have h1 : ∀ r : Nat, (E.nsmul r (qpE p (k + n), Z.zero)).1 = Q.nsmul r (qpE p (k + n)) := by
      intro r
      induction r with
      | zero => rfl
      | succ m ih => exact congrArg (Q.add (qpE p (k + n))) ih
    dsimp only [s_seq]
    rw [h1, qp_nsmul_pow_e]
  have hs_seq_step : ∀ k : Nat, E.nsmul p (s_seq (k + 1)) = s_seq k := by
    intro k
    have hm1 := (ab_nsmul_mul E p (p ^ n) (qpE p (k + 1 + n), Z.zero)).symm
    have hm2 := congrArg (fun t => E.nsmul t (qpE p (k + 1 + n), Z.zero)) (Nat.mul_comm p (p ^ n))
    have hm3 := ab_nsmul_mul E (p ^ n) p (qpE p (k + 1 + n), Z.zero)
    have hfst : (E.nsmul p (qpE p (k + 1 + n), Z.zero)).1 = qpE p (k + n) := by
      have h1 : ∀ r : Nat, (E.nsmul r (qpE p (k + 1 + n), Z.zero)).1 =
          Q.nsmul r (qpE p (k + 1 + n)) := by
        intro r; induction r with | zero => rfl | succ m ih => exact congrArg (Q.add (qpE p (k + 1 + n))) ih
      rw [h1, Nat.add_assoc k 1 n, Nat.add_comm 1 n, ← Nat.add_assoc k n 1, qp_nsmul_p_e]
    have hdecomp : E.nsmul p (qpE p (k + 1 + n), Z.zero) =
        E.add (qpE p (k + n), Z.zero) (Q.zero, (E.nsmul p (qpE p (k + 1 + n), Z.zero)).2) :=
      (Prod.ext hfst rfl :
        E.nsmul p (qpE p (k + 1 + n), Z.zero) =
          (qpE p (k + n), (E.nsmul p (qpE p (k + 1 + n), Z.zero)).2)).trans
        (ext_add_zero_snd Q Z c (qpE p (k + n)) _).symm
    have hstep1 := congrArg (E.nsmul (p ^ n)) hdecomp
    have hstep2 := ab_nsmul_add E (p ^ n) (qpE p (k + n), Z.zero)
      (Q.zero, (E.nsmul p (qpE p (k + 1 + n), Z.zero)).2)
    have hstep3 := ext_nsmul_zero_fst Q Z c (p ^ n) (E.nsmul p (qpE p (k + 1 + n), Z.zero)).2
    have hstep4 := zmod_nsmul_self (p ^ n) (Nat.pow_pos hp) (E.nsmul p (qpE p (k + 1 + n), Z.zero)).2
    have hstep5 := ab_add_zero E (E.nsmul (p ^ n) (qpE p (k + n), Z.zero))
    exact hm1.trans (hm2.trans (hm3.trans (hstep1.trans (hstep2.trans
      ((congrArg _ (hstep3.trans (congrArg _ hstep4))).trans hstep5)))))
  have hs_seq_pow : ∀ m k : Nat, E.nsmul (p ^ m) (s_seq (k + m)) = s_seq k := by
    intro m k
    induction m with
    | zero => simp only [Nat.pow_zero, Nat.add_zero, ab_nsmul_one]
    | succ r ih =>
      rw [Nat.pow_succ, ab_nsmul_mul, ← Nat.add_assoc k r 1, hs_seq_step (k + r), ih]
  have hs_seq_tors : ∀ k : Nat, E.nsmul (p ^ k) (s_seq k) = E.zero := by
    intro k
    have h1 := hs_seq_pow k 0
    rw [Nat.zero_add, hs_seq0] at h1
    exact h1
  have hs_seq_mod : ∀ t k : Nat, E.nsmul t (s_seq k) = E.nsmul (t % p ^ k) (s_seq k) := by
    intro t k
    have ht : t = (t / p ^ k) * p ^ k + t % p ^ k := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have h1 := congrArg (fun r => E.nsmul r (s_seq k)) ht
    rw [ab_nsmul_add_nat E, ab_nsmul_mul E, hs_seq_tors, ab_nsmul_zero_elem, E.zero_add] at h1
    exact h1
  let σ_raw : Nat × Nat → E.Carrier := fun u => E.nsmul u.1 (s_seq u.2)
  have hσ_resp : ∀ u v : Nat × Nat, qpRel p u v → σ_raw u = σ_raw v := by
    intro u v huv
    dsimp only [σ_raw]
    have hu : s_seq u.2 = E.nsmul (p ^ v.2) (s_seq (u.2 + v.2)) := (hs_seq_pow v.2 u.2).symm
    have hv : s_seq v.2 = E.nsmul (p ^ u.2) (s_seq (u.2 + v.2)) := by
      rw [Nat.add_comm u.2 v.2]; exact (hs_seq_pow u.2 v.2).symm
    rw [hu, ← ab_nsmul_mul E, hs_seq_mod (u.1 * p ^ v.2) (u.2 + v.2)]
    rw [hv, ← ab_nsmul_mul E, hs_seq_mod (v.1 * p ^ u.2) (u.2 + v.2)]
    unfold qpRel at huv
    rw [huv]
  let σ : AbHom Q E :=
    { toFun := Quot.lift σ_raw hσ_resp
      map_add := fun a b =>
        Quot.inductionOn a fun u => Quot.inductionOn b fun v => by
          dsimp only [Q, qpModZpAbGrp, σ_raw]
          have hu : s_seq u.2 = E.nsmul (p ^ v.2) (s_seq (u.2 + v.2)) := (hs_seq_pow v.2 u.2).symm
          have hv : s_seq v.2 = E.nsmul (p ^ u.2) (s_seq (u.2 + v.2)) := by
            rw [Nat.add_comm u.2 v.2]; exact (hs_seq_pow u.2 v.2).symm
          rw [ab_nsmul_add_nat E]
          rw [ab_nsmul_mul E, ab_nsmul_mul E, ← hu, ← hv] }
  have hσ_fst : ∀ q : Q.Carrier, (σ.toFun q).1 = q := fun q =>
    Quot.inductionOn q fun u => by
      have h1 : ∀ r (e : E.Carrier), (E.nsmul r e).1 = Q.nsmul r e.1 := by
        intro r e
        induction r with | zero => rfl | succ m ih => exact congrArg (Q.add e.1) ih
      dsimp only [σ, σ_raw]
      rw [h1, hs_seq_fst]
      unfold qpE
      rw [qp_nsmul, Nat.mul_one]
  refine ⟨fun q => Z.neg (σ.toFun q).2, ?_, ?_⟩
  · dsimp only; rw [abHom_map_zero σ]; exact ab_neg_zero Z
  · intro x y
    have hadd := congrArg Prod.snd (σ.map_add x y)
    dsimp only [E, extAbGrp] at hadd
    rw [hσ_fst x, hσ_fst y] at hadd
    have hcancel : ∀ a b : Z.Carrier, Z.add (Z.add (Z.neg a) b) a = b := fun a b => by
      rw [Z.add_comm (Z.neg a) b, Z.add_assoc, Z.add_left_neg, ab_add_zero Z]
    rw [ab_neg_neg Z, hadd, ← ab_neg_add Z,
        Z.add_comm (Z.add (σ.toFun x).2 (σ.toFun y).2) (c.f x y),
        ← Z.add_assoc]
    exact (hcancel ((Z.add (σ.toFun x).2 (σ.toFun y).2)) (c.f x y)).symm

def iotaHom (p : Nat) (hp : 0 < p) (n : Nat) :
    AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) (qpModZpAbGrp p hp) where
  toFun m := Quot.mk (qpRel p) (m.val, n)
  map_add a b := Quot.sound (by
    show (((a.val + b.val) % p ^ n) * p ^ (n + n)) % p ^ (n + (n + n)) =
         ((a.val * p ^ n + b.val * p ^ n) * p ^ n) % p ^ (n + (n + n))
    rw [← Nat.add_mul, Nat.mul_assoc (a.val + b.val) (p ^ n) (p ^ n), ← Nat.pow_add]
    have hexp : p ^ (n + (n + n)) = p ^ n * p ^ (n + n) := by
      rw [← Nat.pow_add]
    rw [hexp, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod])

lemma iotaHom_inj (p : Nat) (hp : 0 < p) (n : Nat) (m1 m2 : Fin (p ^ n))
    (h : (iotaHom p hp n).toFun m1 = (iotaHom p hp n).toFun m2) : m1 = m2 := by
  have hrel := qp_exact hp h
  unfold qpRel at hrel
  dsimp only at hrel
  rw [Nat.pow_add, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hrel
  have hmod := Nat.mul_right_cancel (Nat.pow_pos hp) hrel
  rw [Nat.mod_eq_of_lt m1.isLt, Nat.mod_eq_of_lt m2.isLt] at hmod
  exact Fin.ext hmod

lemma iotaHom_range (p : Nat) (hp : 0 < p) (n : Nat) (q : QpModZp p)
    (hq : (qpModZpAbGrp p hp).nsmul (p ^ n) q = (qpModZpAbGrp p hp).zero) :
    ∃ m : Fin (p ^ n), (iotaHom p hp n).toFun m = q := by
  refine Quot.inductionOn q (fun u hu => ?_) hq
  rw [qp_nsmul] at hu
  have hrel := qp_exact hp hu
  unfold qpRel at hrel
  dsimp only at hrel
  rw [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero, Nat.zero_mod] at hrel
  have hdvd : p ^ u.2 ∣ p ^ n * u.1 := Nat.dvd_of_mod_eq_zero hrel
  by_cases hkn : u.2 ≤ n
  · refine ⟨⟨(u.1 * p ^ (n - u.2)) % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩, Quot.sound ?_⟩
    show ((u.1 * p ^ (n - u.2)) % p ^ n * p ^ u.2) % p ^ (n + u.2) =
         (u.1 * p ^ n) % p ^ (n + u.2)
    rw [Nat.pow_add, Nat.mul_mod_mul_right, Nat.mod_mod, ← Nat.mul_mod_mul_right,
        Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hkn]
  · have hlt : n ≤ u.2 := by omega
    have hpow : p ^ u.2 = p ^ n * p ^ (u.2 - n) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hlt]
    rw [hpow] at hdvd
    have hdvd2 : p ^ (u.2 - n) ∣ u.1 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) hdvd
    let b := u.1 / p ^ (u.2 - n)
    have hb : b * p ^ (u.2 - n) = u.1 := Nat.div_mul_cancel hdvd2
    refine ⟨⟨b % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩, Quot.sound ?_⟩
    show (b % p ^ n * p ^ u.2) % p ^ (n + u.2) = (u.1 * p ^ n) % p ^ (n + u.2)
    have hexp : p ^ (n + u.2) = p ^ n * p ^ n * p ^ (u.2 - n) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hexp, hpow, ← Nat.mul_assoc (b % p ^ n) (p ^ n) (p ^ (u.2 - n)),
        Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod,
        ← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right,
        Nat.mul_comm b (p ^ n), Nat.mul_assoc (p ^ n) b (p ^ (u.2 - n)), hb,
        Nat.mul_comm (p ^ n) u.1]

noncomputable def qpSec (p : Nat) (hp : 0 < p) (n : Nat)
    (x : (qpModZpAbGrp p hp).Carrier) : (qpModZpAbGrp p hp).Carrier :=
  @ite _ (x = (qpModZpAbGrp p hp).zero) (Classical.propDecidable _)
    (qpModZpAbGrp p hp).zero
    (Classical.choose (ab_nsmul_pow_surj (qpModZpAbGrp p hp) p (qpModZpPDiv p hp).divisible n x))

lemma qpSec_zero (p : Nat) (hp : 0 < p) (n : Nat) :
    qpSec p hp n (qpModZpAbGrp p hp).zero = (qpModZpAbGrp p hp).zero :=
  if_pos rfl

lemma qpSec_spec (p : Nat) (hp : 0 < p) (n : Nat) (x : (qpModZpAbGrp p hp).Carrier) :
    (qpModZpAbGrp p hp).nsmul (p ^ n) (qpSec p hp n x) = x := by
  classical
  unfold qpSec
  by_cases hx : x = (qpModZpAbGrp p hp).zero
  · rw [if_pos hx, hx, ab_nsmul_zero_elem]
  · rw [if_neg hx]
    exact Classical.choose_spec
      (ab_nsmul_pow_surj (qpModZpAbGrp p hp) p (qpModZpPDiv p hp).divisible n x)

lemma qpDiff_tors (p : Nat) (hp : 0 < p) (n : Nat)
    (x y : (qpModZpAbGrp p hp).Carrier) :
    (qpModZpAbGrp p hp).nsmul (p ^ n)
      ((qpModZpAbGrp p hp).add ((qpModZpAbGrp p hp).add (qpSec p hp n x) (qpSec p hp n y))
        ((qpModZpAbGrp p hp).neg (qpSec p hp n ((qpModZpAbGrp p hp).add x y)))) =
      (qpModZpAbGrp p hp).zero := by
  let Q := qpModZpAbGrp p hp
  let s := qpSec p hp n
  have hneg := abHom_map_neg (abHomNsmul Q (p ^ n)) (s (Q.add x y))
  dsimp only [abHomNsmul] at hneg
  rw [ab_nsmul_add, ab_nsmul_add, hneg]
  rw [qpSec_spec p hp n x, qpSec_spec p hp n y, qpSec_spec p hp n (Q.add x y), ab_add_right_neg]

noncomputable def cGenFun (p : Nat) (hp : 0 < p) (n : Nat)
    (x y : (qpModZpAbGrp p hp).Carrier) : (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).Carrier :=
  Classical.choose (iotaHom_range p hp n _ (qpDiff_tors p hp n x y))

lemma cGenFun_spec (p : Nat) (hp : 0 < p) (n : Nat)
    (x y : (qpModZpAbGrp p hp).Carrier) :
    (iotaHom p hp n).toFun (cGenFun p hp n x y) =
      (qpModZpAbGrp p hp).add ((qpModZpAbGrp p hp).add (qpSec p hp n x) (qpSec p hp n y))
        ((qpModZpAbGrp p hp).neg (qpSec p hp n ((qpModZpAbGrp p hp).add x y))) :=
  Classical.choose_spec (iotaHom_range p hp n _ (qpDiff_tors p hp n x y))

noncomputable def cGen (p : Nat) (hp : 0 < p) (n : Nat) :
    SymCocycle2 (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) :=
  let Q := qpModZpAbGrp p hp
  let s := qpSec p hp n
  let cb := coboundaryCocycle Q Q s (qpSec_zero p hp n)
  { f := cGenFun p hp n
    sym := fun x y => by
      apply iotaHom_inj p hp n
      rw [cGenFun_spec, cGenFun_spec]
      exact cb.sym x y
    norm_zero := fun x => by
      apply iotaHom_inj p hp n
      rw [cGenFun_spec, abHom_map_zero]
      exact cb.norm_zero x
    cocycle := fun x y z => by
      apply iotaHom_inj p hp n
      have hmap1 := (iotaHom p hp n).map_add (cGenFun p hp n y z) (cGenFun p hp n x (Q.add y z))
      have hmap2 := (iotaHom p hp n).map_add (cGenFun p hp n (Q.add x y) z) (cGenFun p hp n x y)
      rw [hmap1, hmap2, cGenFun_spec, cGenFun_spec, cGenFun_spec, cGenFun_spec]
      exact cb.cocycle x y z }

lemma phiRaw_cGen (p : Nat) (hp : 0 < p) (n : Nat) :
    phiRaw p hp n (cGen p hp n) = ⟨1 % p ^ n, Nat.mod_lt 1 (Nat.pow_pos hp)⟩ := by
  let Q := qpModZpAbGrp p hp
  let s := qpSec p hp n
  apply iotaHom_inj p hp n
  unfold phiRaw
  rw [abSum_hom]
  have hfun : (fun j => (iotaHom p hp n).toFun ((cGen p hp n).f (qpE p n) (Q.nsmul j (qpE p n)))) =
      (fun j => Q.add (s (qpE p n))
                      (Q.add (s (Q.nsmul j (qpE p n)))
                             (Q.neg (s (Q.nsmul (j + 1) (qpE p n)))))) := by
    funext j
    have hc_inst := cGenFun_spec p hp n (qpE p n) (Q.nsmul j (qpE p n))
    exact hc_inst.trans ((Q.add_assoc _ _ _).trans rfl)
  have hsum_step :
      abSum Q (fun j => Q.add (s (qpE p n))
        (Q.add (s (Q.nsmul j (qpE p n))) (Q.neg (s (Q.nsmul (j + 1) (qpE p n)))))) (p ^ n) =
      Q.add (Q.nsmul (p ^ n) (s (qpE p n)))
        (Q.add (s (Q.nsmul 0 (qpE p n))) (Q.neg (s (Q.nsmul (p ^ n) (qpE p n))))) := by
    rw [abSum_add Q, abSum_const Q, abSum_telescope Q (fun j => s (Q.nsmul j (qpE p n)))]
  rw [hfun, hsum_step, qpSec_spec p hp n (qpE p n)]
  have h0 : Q.nsmul 0 (qpE p n) = Q.zero := rfl
  have hpn : Q.nsmul (p ^ n) (qpE p n) = Q.zero := by
    have h1 := qp_nsmul_pow_e p hp n 0
    rw [Nat.zero_add, qpE_zero p hp] at h1
    exact h1
  have hs0 : s Q.zero = Q.zero := qpSec_zero p hp n
  rw [h0, hpn, hs0, ab_add_right_neg]
  refine (ab_add_zero Q (qpE p n)).trans ?_
  symm
  exact Quot.sound (by
    show ((1 % p ^ n) * p ^ n) % p ^ (n + n) = (1 * p ^ n) % p ^ (n + n)
    rw [Nat.pow_add, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod])

noncomputable def psiHom (p : Nat) (hp : 0 < p) (n : Nat) :
    AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
          (cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))) where
  toFun m :=
    (cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))).nsmul
      m.val (cohomExt1Mk (cGen p hp n))
  map_add a b := by
    let a' : Fin (p ^ n) := a
    let b' : Fin (p ^ n) := b
    let C := cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
    let g : C.Carrier := cohomExt1Mk (cGen p hp n)
    change C.nsmul ((a'.val + b'.val) % p ^ n) g = C.add (C.nsmul a'.val g) (C.nsmul b'.val g)
    have hdiv : C.nsmul (a'.val + b'.val) g =
        C.nsmul (p ^ n * ((a'.val + b'.val) / p ^ n) + (a'.val + b'.val) % p ^ n) g :=
      congrArg (fun k => C.nsmul k g) (Nat.div_add_mod (a'.val + b'.val) (p ^ n)).symm
    have ht := cohomExt1_zmod_tors (qpModZpAbGrp p hp) (p ^ n) (Nat.pow_pos hp)
      (C.nsmul ((a'.val + b'.val) / p ^ n) g)
    rw [← ab_nsmul_add_nat C, hdiv, ab_nsmul_add_nat C, ab_nsmul_mul C, ht]
    exact (C.zero_add (C.nsmul ((a'.val + b'.val) % p ^ n) g)).symm

lemma psiHom_phiHom (p : Nat) (hp : 0 < p) (n : Nat) :
    (∀ x, (psiHom p hp n).toFun ((phiHom p hp n).toFun x) = x) ∧
    (∀ y, (phiHom p hp n).toFun ((psiHom p hp n).toFun y) = y) := by
  have hrl : ∀ y, (phiHom p hp n).toFun ((psiHom p hp n).toFun y) = y := by
    intro y
    let y' : Fin (p ^ n) := y
    have h1 := abHom_map_nsmul (phiHom p hp n) y'.val (cohomExt1Mk (cGen p hp n))
    have h2 : (phiHom p hp n).toFun (cohomExt1Mk (cGen p hp n)) =
        ⟨1 % p ^ n, Nat.mod_lt 1 (Nat.pow_pos hp)⟩ := phiRaw_cGen p hp n
    have h3 : (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).nsmul y'.val
        ⟨1 % p ^ n, Nat.mod_lt 1 (Nat.pow_pos hp)⟩ = y' := by
      rw [zmod_nsmul_one]
      exact Fin.ext (Nat.mod_eq_of_lt y'.isLt)
    exact h1.trans ((congrArg ((zmodAbGrp (p ^ n) (Nat.pow_pos hp)).nsmul y'.val) h2).trans h3)
  refine ⟨fun x => ?_, hrl⟩
  let C := cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
  let x' := (psiHom p hp n).toFun ((phiHom p hp n).toFun x)
  have hdiff : (phiHom p hp n).toFun (C.add x (C.neg x')) =
      (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).zero := by
    rw [(phiHom p hp n).map_add, abHom_map_neg (phiHom p hp n), hrl ((phiHom p hp n).toFun x)]
    exact ab_add_right_neg _ _
  have hx0 := phiHom_inj p hp n (C.add x (C.neg x')) hdiff
  exact ((ab_sub_eq_zero C x x').mp hx0).symm

lemma phiHom_compat (p : Nat) (hp : 0 < p) (n : Nat)
    (q : CohomExt1 (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp))) :
    (zmodStepProj p hp n).toFun ((phiHom p hp (n + 1)).toFun q) =
      (phiHom p hp n).toFun
        ((cohomExt1Pushforward (qpModZpAbGrp p hp) (zmodStepProj p hp n)).toFun q) := by
  refine Quot.inductionOn q fun c => ?_
  have hp_fst :
      ((extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul p
        (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)).1 = qpE p n := by
    have h1 : ∀ r : Nat,
        ((extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul r
          (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)).1 =
          (qpModZpAbGrp p hp).nsmul r (qpE p (n + 1)) := by
      intro r; induction r with | zero => rfl | succ m ih => exact congrArg ((qpModZpAbGrp p hp).add (qpE p (n + 1))) ih
    rw [h1, qp_nsmul_p_e]
  let u : (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).Carrier :=
    ((extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul p
      (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)).2
  have hdecomp :
      (extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul p
        (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero) =
      (extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).add
        (qpE p n, (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)
        ((qpModZpAbGrp p hp).zero, u) :=
    (Prod.ext hp_fst (rfl : ((extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul p
        (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)).2 = u) :
        (extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul p
          (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero) = (qpE p n, u)).trans
      (ext_add_zero_snd (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c
        (qpE p n) u).symm
  have hpow :
      (extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul (p ^ (n + 1))
        (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero) =
      (extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).add
        ((extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c).nsmul (p ^ n)
          (qpE p n, (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero))
        ((qpModZpAbGrp p hp).zero,
          (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).nsmul (p ^ n) u) := by
    let E := extAbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c
    let x0 := (qpE p (n + 1), (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)
    have h1 : E.nsmul (p ^ (n + 1)) x0 = E.nsmul (p ^ n * p) x0 :=
      congrArg (fun k => E.nsmul k x0) (Nat.pow_succ p n)
    have h2 := ab_nsmul_mul E (p ^ n) p x0
    have h3 := congrArg (E.nsmul (p ^ n)) hdecomp
    have h4 := ab_nsmul_add E (p ^ n)
      (qpE p n, (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)).zero)
      ((qpModZpAbGrp p hp).zero, u)
    have h5 := ext_nsmul_zero_fst (qpModZpAbGrp p hp)
      (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c (p ^ n) u
    exact h1.trans (h2.trans (h3.trans (h4.trans (congrArg _ h5))))
  have hpow1 := ext_nsmul_snd (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c
    (p ^ (n + 1)) (qpE p (n + 1))
  have hpow2 := ext_nsmul_snd (qpModZpAbGrp p hp) (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp)) c
    (p ^ n) (qpE p n)
  rw [hpow1, hpow2] at hpow
  have hsnd := congrArg Prod.snd hpow
  dsimp only [extAbGrp] at hsnd
  rw [c.sym _ (qpModZpAbGrp p hp).zero, c.norm_zero, ab_add_zero] at hsnd
  have hz := zmod_nsmul_self (p ^ n) (Nat.pow_pos hp) ((zmodStepProj p hp n).toFun u)
  have hsum := abSum_hom (zmodStepProj p hp n)
    (fun j => c.f (qpE p n) ((qpModZpAbGrp p hp).nsmul j (qpE p n))) (p ^ n)
  have hstep :
      (zmodStepProj p hp n).toFun (phiRaw p hp (n + 1) c) =
        (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add
          ((zmodStepProj p hp n).toFun
            (abSum (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp))
              (fun j => c.f (qpE p n) ((qpModZpAbGrp p hp).nsmul j (qpE p n))) (p ^ n)))
          ((zmodAbGrp (p ^ n) (Nat.pow_pos hp)).nsmul (p ^ n) ((zmodStepProj p hp n).toFun u)) :=
    (congrArg (zmodStepProj p hp n).toFun hsnd).trans
      (((zmodStepProj p hp n).map_add _ _).trans
        (congrArg _ (abHom_map_nsmul (zmodStepProj p hp n) (p ^ n) u)))
  exact hstep.trans ((congrArg _ hz).trans
    ((ab_add_zero (zmodAbGrp (p ^ n) (Nat.pow_pos hp)) _).trans hsum))

def dieudonneQpPhi (p : Nat) (hp : 0 < p) :
    AbHom (dieudonneAbGrp p (qpModZpPDiv p hp)) (padicIntAbGrp p hp) where
  toFun ξ :=
    let ξ' : DieudonneMod p (qpModZpPDiv p hp) := ξ
    { seq := fun n => (phiHom p hp n).toFun (ξ'.level n)
      compat := fun n =>
        (phiHom_compat p hp n (ξ'.level (n + 1))).trans
          (congrArg (phiHom p hp n).toFun (ξ'.compat n)) }
  map_add x y := by
    have hext : ∀ {u v : PadicInt p hp}, u.seq = v.seq → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n
    exact (phiHom p hp n).map_add (x.level n) (y.level n)

noncomputable def dieudonneQpPsi (p : Nat) (hp : 0 < p) :
    AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p (qpModZpPDiv p hp)) where
  toFun z :=
    let z' : PadicInt p hp := z
    { level := fun n => (psiHom p hp n).toFun (z'.seq n)
      compat := fun n => by
        let Q := qpModZpAbGrp p hp
        let Zn := zmodAbGrp (p ^ n) (Nat.pow_pos hp)
        let C := cohomExt1AbGrp Q Zn
        let proj := zmodStepProj p hp n
        let lhs := (cohomExt1Pushforward Q proj).toFun ((psiHom p hp (n + 1)).toFun (z'.seq (n + 1)))
        let rhs := (psiHom p hp n).toFun (z'.seq n)
        have hphi_eq : (phiHom p hp n).toFun lhs = (phiHom p hp n).toFun rhs := by
          have h1 := phiHom_compat p hp n ((psiHom p hp (n + 1)).toFun (z'.seq (n + 1)))
          have h2 : (phiHom p hp (n + 1)).toFun ((psiHom p hp (n + 1)).toFun (z'.seq (n + 1))) =
              z'.seq (n + 1) := (psiHom_phiHom p hp (n + 1)).2 (z'.seq (n + 1))
          have h3 : (phiHom p hp n).toFun rhs = z'.seq n :=
            (psiHom_phiHom p hp n).2 (z'.seq n)
          exact h1.symm.trans ((congrArg (zmodStepProj p hp n).toFun h2).trans ((z'.compat n).trans h3.symm))
        have hdiff : (phiHom p hp n).toFun (C.add lhs (C.neg rhs)) = Zn.zero := by
          rw [(phiHom p hp n).map_add, abHom_map_neg (phiHom p hp n), hphi_eq]
          exact ab_add_right_neg Zn _
        exact (ab_sub_eq_zero C lhs rhs).mp (phiHom_inj p hp n _ hdiff) }
  map_add x y := by
    have hext : ∀ {u v : DieudonneMod p (qpModZpPDiv p hp)}, u.level = v.level → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext n
    exact (psiHom p hp n).map_add (x.seq n) (y.seq n)

def dieudonneMuToQp (p : Nat) (hp : 0 < p) :
    AbHom (dieudonneAbGrp p (muPInftyPDiv p hp)) (dieudonneAbGrp p (qpModZpPDiv p hp)) where
  toFun ξ := ⟨ξ.level, ξ.compat⟩
  map_add _ _ := rfl

def dieudonneQpToMu (p : Nat) (hp : 0 < p) :
    AbHom (dieudonneAbGrp p (qpModZpPDiv p hp)) (dieudonneAbGrp p (muPInftyPDiv p hp)) where
  toFun ξ := ⟨ξ.level, ξ.compat⟩
  map_add _ _ := rfl

lemma dieudonne_ext {p : Nat} {G : PDivisibleGroup p} {u v : DieudonneMod p G}
    (h : ∀ n : Nat, u.level n = v.level n) : u = v := by
  cases u; cases v
  have hl : _ = _ := funext h
  cases hl
  rfl

lemma padicInt_ext {p : Nat} {hp : 0 < p} {u v : PadicInt p hp}
    (h : ∀ n : Nat, u.seq n = v.seq n) : u = v := by
  cases u; cases v
  have hs : _ = _ := funext h
  cases hs
  rfl

lemma part4_explicit (p : Nat) (hp : 2 ≤ p) :
    let hp0 : 0 < p := by omega
    (∀ n : Nat,
      ∃ (φ : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
                   (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
        (ψ : AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp0))
                   (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))),
        (∀ x, ψ.toFun (φ.toFun x) = x) ∧ (∀ y, φ.toFun (ψ.toFun y) = y)) ∧
    (∃ (Φ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp0)) (padicIntAbGrp p hp0))
       (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (qpModZpPDiv p hp0))),
      (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
      (∀ x, (dieudonneFrob p (qpModZpPDiv p hp0)).toFun x = x) ∧
      (∀ x, (dieudonneVersch p (qpModZpPDiv p hp0)).toFun x =
            (dieudonneAbGrp p (qpModZpPDiv p hp0)).nsmul p x)) ∧
    (∃ (Φ : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp0)) (padicIntAbGrp p hp0))
       (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (muPInftyPDiv p hp0))),
      (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
      (∀ x, (dieudonneFrob p (muPInftyPDiv p hp0)).toFun x =
            (dieudonneAbGrp p (muPInftyPDiv p hp0)).nsmul p x) ∧
      (∀ x, (dieudonneVersch p (muPInftyPDiv p hp0)).toFun x = x)) ∧
    (∃ z : PadicInt p hp0, z ≠ (padicIntAbGrp p hp0).zero) := by
  intro hp0
  refine ⟨fun n => ⟨phiHom p hp0 n, psiHom p hp0 n, psiHom_phiHom p hp0 n⟩, ?_, ?_, ?_⟩
  · refine ⟨dieudonneQpPhi p hp0, dieudonneQpPsi p hp0, ?_, ?_, ?_, ?_⟩
    · intro x
      apply dieudonne_ext; intro n
      exact (psiHom_phiHom p hp0 n).1 (x.level n)
    · intro y
      apply padicInt_ext; intro n
      exact (psiHom_phiHom p hp0 n).2 (y.seq n)
    · intro x
      apply dieudonne_ext; intro n
      exact cohomExt1Pullback_id _ _ (x.level n)
    · intro x
      let x' : DieudonneMod p (qpModZpPDiv p hp0) := x
      apply dieudonne_ext; intro n
      change (cohomExt1Pullback (abHomNsmul _ p) _).toFun (x'.level n) =
        ((dieudonneAbGrp p (qpModZpPDiv p hp0)).nsmul p x').level n
      rw [cohomExt1Pullback_nsmul, ← dieudonne_nsmul_level]
  · refine ⟨abHomComp (dieudonneQpPhi p hp0) (dieudonneMuToQp p hp0),
            abHomComp (dieudonneQpToMu p hp0) (dieudonneQpPsi p hp0), ?_, ?_, ?_, ?_⟩
    · intro x
      apply dieudonne_ext; intro n
      exact (psiHom_phiHom p hp0 n).1 (x.level n)
    · intro y
      apply padicInt_ext; intro n
      exact (psiHom_phiHom p hp0 n).2 (y.seq n)
    · intro x
      let x' : DieudonneMod p (muPInftyPDiv p hp0) := x
      apply dieudonne_ext; intro n
      change (cohomExt1Pullback (abHomNsmul _ p) _).toFun (x'.level n) =
        ((dieudonneAbGrp p (muPInftyPDiv p hp0)).nsmul p x').level n
      rw [cohomExt1Pullback_nsmul, ← dieudonne_nsmul_level]
    · intro x
      apply dieudonne_ext; intro n
      exact cohomExt1Pullback_id _ _ (x.level n)
  · refine ⟨⟨fun n => ⟨1 % p ^ n, Nat.mod_lt 1 (Nat.pow_pos hp0)⟩, fun n => Fin.ext (by
      dsimp only [zmodStepProj, zmodAbGrp]
      have hdvd : p ^ n ∣ p ^ (n + 1) := ⟨p, by rw [Nat.pow_succ]⟩
      exact Nat.mod_mod_of_dvd 1 hdvd)⟩, ?_⟩
    intro hz
    have h1 := congrArg (fun u : PadicInt p hp0 => (u.seq 1).val) hz
    dsimp only [padicIntAbGrp, zmodAbGrp] at h1
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega : 1 < p)] at h1
    exact Nat.one_ne_zero h1

end OMA.P_mo_235186

theorem OMA.solution : type_of% @OMA.S_mo_235186.main :=
  ⟨OMA.P_mo_235186.part1_hom_zero,
   OMA.P_mo_235186.part2_dieudonne_frob_versch,
   OMA.P_mo_235186.part3_exact,
   OMA.P_mo_235186.part4_explicit⟩