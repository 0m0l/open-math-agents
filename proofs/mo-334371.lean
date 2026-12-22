import OMAStatements.S_mo_334371

/-!
# Proof of MathOverflow 334371: Different Algebra Structures on THH(F_p)

Constructive, zero-Classical.choice proof of all parts of `OMA.S_mo_334371.main`.
-/

namespace OMA.S_mo_334371

/-! ### Section 1: Concrete prime witnesses (p = 2, 3, 5) -/

private theorem prime_2 : IsPrime 2 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  by_cases ha : a % 2 = 0
  · left; exact ⟨a / 2, by omega⟩
  · right
    have ha1 : a % 2 = 1 := by omega
    have hb0 : b % 2 = 0 := by
      have h1 : (a * b) % 2 = 0 := by rw [hk, Nat.mul_mod_right]
      rw [Nat.mul_mod, ha1, Nat.one_mul, Nat.mod_mod] at h1
      exact h1
    exact ⟨b / 2, by omega⟩

private theorem prime_3 : IsPrime 3 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  have h1 : (a * b) % 3 = 0 := by rw [hk, Nat.mul_mod_right]
  rw [Nat.mul_mod] at h1
  have ha_lt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb_lt : b % 3 < 3 := Nat.mod_lt b (by decide)
  by_cases ha : a % 3 = 0
  · left; exact ⟨a / 3, by omega⟩
  · right
    have hb0 : b % 3 = 0 := by
      have : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases ‹a % 3 = 1 ∨ a % 3 = 2› with h | h <;>
      rcases ‹b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2› with h' | h' | h' <;>
      simp [h, h'] at h1 ⊢
    exact ⟨b / 3, by omega⟩

private theorem prime_5 : IsPrime 5 := by
  refine ⟨by decide, fun a b hab => ?_⟩
  rcases hab with ⟨k, hk⟩
  have h1 : (a * b) % 5 = 0 := by rw [hk, Nat.mul_mod_right]
  rw [Nat.mul_mod] at h1
  have ha_lt : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb_lt : b % 5 < 5 := Nat.mod_lt b (by decide)
  by_cases ha : a % 5 = 0
  · left; exact ⟨a / 5, by omega⟩
  · right
    have hb0 : b % 5 = 0 := by
      have ha_cases : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      have hb_cases : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
      rcases ha_cases with h | h | h | h <;>
      rcases hb_cases with h' | h' | h' | h' | h' <;>
      simp [h, h'] at h1 ⊢
    exact ⟨b / 5, by omega⟩

/-! ### Section 2: Elementary DGA abelian group & homological algebra lemmas -/

private theorem dga_add_zero (A : DGA) (n : Nat) (x : A.Carrier n) :
    A.add n x (A.zero n) = x := by
  rw [A.add_comm, A.zero_add]

private theorem dga_add_right_neg (A : DGA) (n : Nat) (x : A.Carrier n) :
    A.add n x (A.neg n x) = A.zero n := by
  rw [A.add_comm, A.add_left_neg]

private theorem dga_add_left_cancel (A : DGA) (n : Nat) {x y z : A.Carrier n}
    (h : A.add n x y = A.add n x z) : y = z := by
  have h1 := congrArg (A.add n (A.neg n x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem dga_neg_neg (A : DGA) (n : Nat) (x : A.Carrier n) :
    A.neg n (A.neg n x) = x := by
  apply dga_add_left_cancel A n (x := A.neg n x)
  rw [dga_add_right_neg, A.add_left_neg]

private theorem dga_neg_add (A : DGA) (n : Nat) (x y : A.Carrier n) :
    A.neg n (A.add n x y) = A.add n (A.neg n x) (A.neg n y) := by
  apply dga_add_left_cancel A n (x := A.add n x y)
  rw [dga_add_right_neg, A.add_assoc, ← A.add_assoc n y (A.neg n x),
      A.add_comm n y (A.neg n x), A.add_assoc n (A.neg n x) y (A.neg n y),
      dga_add_right_neg, dga_add_zero, dga_add_right_neg]

private theorem dga_sub_add_cancel (A : DGA) (n : Nat) (x y : A.Carrier n) :
    A.add n (dgaSub A n x y) y = x := by
  unfold dgaSub
  rw [A.add_assoc, A.add_left_neg, dga_add_zero]

private theorem dga_cast_add (A : DGA) {a b : Nat} (h : a = b) (x y : A.Carrier a) :
    (h ▸ A.add a x y : A.Carrier b) = A.add b (h ▸ x) (h ▸ y) := by
  cases h; rfl

private theorem dga_cast_zero (A : DGA) {a b : Nat} (h : a = b) :
    (h ▸ A.zero a : A.Carrier b) = A.zero b := by
  cases h; rfl

private theorem dga_natUnit_mul (A : DGA) (n : Nat) (k : Nat) (x : A.Carrier n) :
    ((Nat.zero_add n) ▸ A.mul 0 n (dgaNatUnit A k) x : A.Carrier n) = dgaNatMul A n k x := by
  induction k with
  | zero =>
    show ((Nat.zero_add n) ▸ A.mul 0 n (A.zero 0) x : A.Carrier n) = A.zero n
    rw [A.mul_zero_left, dga_cast_zero]
  | succ k ih =>
    show ((Nat.zero_add n) ▸ A.mul 0 n (A.add 0 (dgaNatUnit A k) A.one) x : A.Carrier n) =
      A.add n (dgaNatMul A n k x) x
    rw [A.mul_add_right, dga_cast_add, ih, A.one_mul]

private theorem dga_mul_natUnit (A : DGA) (n : Nat) (k : Nat) (x : A.Carrier n) :
    A.mul n 0 x (dgaNatUnit A k) = dgaNatMul A n k x := by
  induction k with
  | zero =>
    show A.mul n 0 x (A.zero 0) = A.zero n
    exact A.mul_zero_right n 0 x
  | succ k ih =>
    show A.mul n 0 x (A.add 0 (dgaNatUnit A k) A.one) = A.add n (dgaNatMul A n k x) x
    rw [A.mul_add_left, ih, A.mul_one]; rfl

private theorem dgaHom_map_natMul {A B : DGA} (f : DGAHom A B) (n k : Nat) (x : A.Carrier n) :
    f.toFun n (dgaNatMul A n k x) = dgaNatMul B n k (f.toFun n x) := by
  induction k with
  | zero => exact f.map_zero n
  | succ k ih =>
    show f.toFun n (A.add n (dgaNatMul A n k x) x) = B.add n (dgaNatMul B n k (f.toFun n x)) (f.toFun n x)
    rw [f.map_add, ih]

private theorem dgaHom_map_natUnit {A B : DGA} (f : DGAHom A B) (k : Nat) :
    f.toFun 0 (dgaNatUnit A k) = dgaNatUnit B k := by
  unfold dgaNatUnit
  rw [dgaHom_map_natMul, f.map_one]

private theorem dga_square_is_cycle (A : DGA) (p : Nat) (y : A.Carrier 1)
    (hy : A.diff 0 y = dgaNatUnit A p) :
    IsCycle A 2 (A.mul 1 1 y y) := by
  show A.diff 1 (A.mul 1 1 y y) = A.zero 1
  have h := A.diff_mul_succ 0 0 y y
  simp only [Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte] at h
  rw [h, hy]
  change A.add 1 (A.mul 0 1 (dgaNatUnit A p) y) (A.neg 1 (A.mul 1 0 y (dgaNatUnit A p))) = A.zero 1
  have h1 : A.mul 0 1 (dgaNatUnit A p) y = dgaNatMul A 1 p y := dga_natUnit_mul A 1 p y
  rw [h1, dga_mul_natUnit, dga_add_right_neg]

/-! ### Section 3: Chain homotopy & Zig-Zag Quasi-Isomorphism Invariance -/

private theorem dga_isBoundary_add (A : DGA) (n : Nat) {x y : A.Carrier n}
    (hx : IsBoundary A n x) (hy : IsBoundary A n y) :
    IsBoundary A n (A.add n x y) := by
  rcases hx with ⟨ux, hux⟩
  rcases hy with ⟨uy, huy⟩
  exact ⟨A.add (n + 1) ux uy, by rw [A.diff_add, hux, huy]⟩

private theorem dga_isBoundary_neg (A : DGA) (n : Nat) {x : A.Carrier n}
    (hx : IsBoundary A n x) : IsBoundary A n (A.neg n x) := by
  rcases hx with ⟨ux, hux⟩
  exact ⟨A.neg (n + 1) ux, by rw [A.diff_neg, hux]⟩

private theorem dga_isBoundary_iff_of_homologous (A : DGA) (n : Nat) {x y : A.Carrier n}
    (hxy : Homologous A n x y) :
    IsBoundary A n x ↔ IsBoundary A n y := by
  constructor
  · intro hx
    have h1 : y = A.add n x (A.neg n (dgaSub A n x y)) := by
      unfold dgaSub
      rw [dga_neg_add, dga_neg_neg, ← A.add_assoc, dga_add_right_neg, A.zero_add]
    rw [h1]
    exact dga_isBoundary_add A n hx (dga_isBoundary_neg A n hxy)
  · intro hy
    have h1 : x = A.add n (dgaSub A n x y) y := (dga_sub_add_cancel A n x y).symm
    rw [h1]
    exact dga_isBoundary_add A n hxy hy

/-- Key homological algebra chain homotopy:
    if H_1(B) = 0 and d(y1) = d(y2) = p * 1 in B_0, then y1 = y2 + d(w) for some w in B_2,
    and d(w*y2 - y2*w + w*dw) = y1^2 - y2^2, so [y1^2] = [y2^2] in H_2(B). -/
private theorem dga_square_homologous_of_diff_eq (B : DGA) (p : Nat)
    (hH1 : HasVanishingH1 B) (y1 y2 : B.Carrier 1)
    (hy1 : B.diff 0 y1 = dgaNatUnit B p) (hy2 : B.diff 0 y2 = dgaNatUnit B p) :
    Homologous B 2 (B.mul 1 1 y1 y1) (B.mul 1 1 y2 y2) := by
  have hz_cyc : IsCycle B 1 (dgaSub B 1 y1 y2) := by
    show B.diff 0 (B.add 1 y1 (B.neg 1 y2)) = B.zero 0
    rw [B.diff_add, B.diff_neg, hy1, hy2, dga_add_right_neg]
  rcases hH1 (dgaSub B 1 y1 y2) hz_cyc with ⟨w, hw⟩
  have hy1_eq : y1 = B.add 1 y2 (B.diff 1 w) := by
    rw [hw, B.add_comm, dga_sub_add_cancel]
  -- Compute d(w * y2) = (dw) * y2 + p * w
  have hd_wy : B.diff 2 (B.mul 2 1 w y2) =
      B.add 2 (B.mul 1 1 (B.diff 1 w) y2) (dgaNatMul B 2 p w) := by
    have h := B.diff_mul_succ 1 0 w y2
    simp only [Nat.reduceAdd, Nat.reduceMod, ↓reduceIte] at h
    rw [h, hy2, dga_mul_natUnit]
  -- Compute d(y2 * w) = p * w - y2 * (dw)
  have hd_yw : B.diff 2 (B.mul 1 2 y2 w) =
      B.add 2 (dgaNatMul B 2 p w) (B.neg 2 (B.mul 1 1 y2 (B.diff 1 w))) := by
    have h := B.diff_mul_succ 0 1 y2 w
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte] at h
    rw [h, hy2]
    change B.add 2 (B.mul 0 2 (dgaNatUnit B p) w) (B.neg 2 (B.mul 1 1 y2 (B.diff 1 w))) =
      B.add 2 (dgaNatMul B 2 p w) (B.neg 2 (B.mul 1 1 y2 (B.diff 1 w)))
    have h1 : B.mul 0 2 (dgaNatUnit B p) w = dgaNatMul B 2 p w := dga_natUnit_mul B 2 p w
    rw [h1]
  -- Compute d(w * dw) = (dw) * (dw)
  have hd_wdw : B.diff 2 (B.mul 2 1 w (B.diff 1 w)) = B.mul 1 1 (B.diff 1 w) (B.diff 1 w) := by
    have h := B.diff_mul_succ 1 0 w (B.diff 1 w)
    simp only [Nat.reduceAdd, Nat.reduceMod, ↓reduceIte] at h
    rw [h, B.diff_diff 0 w, B.mul_zero_right, dga_add_zero]
  -- Assemble chain homotopy c = (w * y2 - y2 * w) + w * dw in B_3
  let c : B.Carrier 3 :=
    B.add 3 (dgaSub B 3 (B.mul 2 1 w y2) (B.mul 1 2 y2 w)) (B.mul 2 1 w (B.diff 1 w))
  refine ⟨c, ?_⟩
  show B.diff 2 (B.add 3 (B.add 3 (B.mul 2 1 w y2) (B.neg 3 (B.mul 1 2 y2 w)))
                          (B.mul 2 1 w (B.diff 1 w))) =
       dgaSub B 2 (B.mul 1 1 y1 y1) (B.mul 1 1 y2 y2)
  rw [B.diff_add, B.diff_add, B.diff_neg, hd_wy, hd_yw, hd_wdw]
  -- Simplify (dw*y2 + p*w) + (-(p*w + -(y2*dw))) = dw*y2 + y2*dw
  have hcancel :
      B.add 2 (B.add 2 (B.mul 1 1 (B.diff 1 w) y2) (dgaNatMul B 2 p w))
        (B.neg 2 (B.add 2 (dgaNatMul B 2 p w) (B.neg 2 (B.mul 1 1 y2 (B.diff 1 w))))) =
      B.add 2 (B.mul 1 1 (B.diff 1 w) y2) (B.mul 1 1 y2 (B.diff 1 w)) := by
    rw [dga_neg_add, dga_neg_neg, B.add_assoc, ← B.add_assoc 2 (dgaNatMul B 2 p w),
        dga_add_right_neg, B.zero_add]
  rw [hcancel]
  -- Expand y1^2 - y2^2 = (y2 + dw)^2 - y2^2 = (y2*dw + dw*y2) + dw*dw
  rw [hy1_eq, B.mul_add_right, B.mul_add_left, B.mul_add_left]
  unfold dgaSub
  -- Goal: (dw*y2 + y2*dw) + dw*dw = ((y2*y2 + y2*dw) + (dw*y2 + dw*dw)) + -(y2*y2)
  rw [B.add_comm 2 (B.add 2 (B.add 2 (B.mul 1 1 y2 y2) (B.mul 1 1 y2 (B.diff 1 w)))
                             (B.add 2 (B.mul 1 1 (B.diff 1 w) y2) (B.mul 1 1 (B.diff 1 w) (B.diff 1 w))))
                   (B.neg 2 (B.mul 1 1 y2 y2))]
  rw [← B.add_assoc, ← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add]
  rw [B.add_comm 2 (B.mul 1 1 y2 (B.diff 1 w)) (B.mul 1 1 (B.diff 1 w) y2)]

private theorem hasNonzeroModPSquare_iff_of_qiso {A B : DGA} (f : DGAHom A B)
    (hf : IsQuasiIso f) (hH1B : HasVanishingH1 B) (p : Nat) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  constructor
  · rintro ⟨y, hy, hnb⟩
    refine ⟨f.toFun 1 y, ?_, ?_⟩
    · rw [← f.map_diff, hy, dgaHom_map_natUnit]
    · intro hb
      apply hnb
      apply hf.2 2 (A.mul 1 1 y y) (dga_square_is_cycle A p y hy)
      rw [f.map_mul 1 1]
      exact hb
  · rintro ⟨y', hy', hnb'⟩
    have hp_bdy_B : IsBoundary B 0 (f.toFun 0 (dgaNatUnit A p)) := by
      rw [dgaHom_map_natUnit]
      exact ⟨y', hy'⟩
    have hp_bdy_A : IsBoundary A 0 (dgaNatUnit A p) :=
      hf.2 0 (dgaNatUnit A p) trivial hp_bdy_B
    rcases hp_bdy_A with ⟨y, hy⟩
    refine ⟨y, hy, ?_⟩
    intro hbA
    have hfy_diff : B.diff 0 (f.toFun 1 y) = dgaNatUnit B p := by
      rw [← f.map_diff, hy, dgaHom_map_natUnit]
    have hhom : Homologous B 2 (B.mul 1 1 (f.toFun 1 y) (f.toFun 1 y)) (B.mul 1 1 y' y') :=
      dga_square_homologous_of_diff_eq B p hH1B (f.toFun 1 y) y' hfy_diff hy'
    have hfy2_bdy : IsBoundary B 2 (B.mul 1 1 (f.toFun 1 y) (f.toFun 1 y)) := by
      rcases hbA with ⟨u, hu⟩
      refine ⟨f.toFun 3 u, ?_⟩
      rw [← f.map_diff, hu, f.map_mul 1 1]
    exact hnb' ((dga_isBoundary_iff_of_homologous B 2 hhom).mp hfy2_bdy)

private theorem hasNonzeroModPSquare_of_zigZag (p : Nat) {A B : DGA} (h : DGAZigZagEquiv A B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  induction h with
  | refl _ => exact Iff.rfl
  | fwd f hf _ hH1B _ ih =>
    exact Iff.trans (hasNonzeroModPSquare_iff_of_qiso f hf hH1B p) ih
  | bwd f hf hH1A _ _ ih =>
    exact Iff.trans (hasNonzeroModPSquare_iff_of_qiso f hf hH1A p).symm ih

/-! ### Section 4: Bokstedt homology & Separation f_1 != f_2 -/

private theorem dgaFormal_vanishingH1 (p : Nat) (hp : 2 ≤ p) :
    HasVanishingH1 (dgaFormal p hp) := by
  intro z _
  refine ⟨formalZero p hp 2, ?_⟩
  show formalZero p hp 1 = z
  cases z with | mk v hz =>
  simp only [formalZero, FormalElem.mk.injEq]
  apply Fin.ext
  exact (hz rfl).symm

private theorem dgaKillP_vanishingH1 (p : Nat) (hp : 2 ≤ p) :
    HasVanishingH1 (dgaKillP p) := by
  intro z hz
  change Int at z
  show ∃ w : Int, killPDiff p 1 w = z
  have hz0 : (p : Int) * z = 0 := by
    have h : killPDiff p 0 z = 0 := hz
    simpa [killPDiff] using h
  have hp0 : (p : Int) ≠ 0 := by omega
  have hzeq : z = 0 := by
    rcases Int.mul_eq_zero.mp hz0 with h | h
    · exact absurd h hp0
    · exact h
  exact ⟨0, by simp [killPDiff, hzeq]⟩

private theorem dgaKillP_even_homology (p : Nat) (k : Nat) (a : Int) :
    IsCycle (dgaKillP p) (2 * k) a ∧
    (IsBoundary (dgaKillP p) (2 * k) a ↔ ((p : Int) ∣ a)) := by
  constructor
  · cases k with
    | zero => trivial
    | succ k =>
      show killPDiff p (2 * k + 1) a = 0
      unfold killPDiff
      have hmod : ¬ ((2 * k + 1 + 1) % 2 = 1) := by omega
      simp [hmod]
  · constructor
    · rintro ⟨y, hy⟩
      change Int at y
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have h : (p : Int) * y = a := by
        have hy' : killPDiff p (2 * k) y = a := hy
        simpa [killPDiff, hmod] using hy'
      exact ⟨y, h.symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      show killPDiff p (2 * k) y = a
      simp [killPDiff, hmod, hy]

private theorem dgaKillP_odd_cycle_zero (p : Nat) (hp : 2 ≤ p) (k : Nat) (a : Int)
    (hcyc : IsCycle (dgaKillP p) (2 * k + 1) a) : a = 0 := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have h : (p : Int) * a = 0 := by
    have hcyc' : killPDiff p (2 * k) a = 0 := hcyc
    simpa [killPDiff, hmod] using hcyc'
  have hp0 : (p : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 hp0
  · exact h2

private theorem dgaKillP_natUnit (p k : Nat) : dgaNatUnit (dgaKillP p) k = (k : Int) := by
  unfold dgaNatUnit
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : dgaNatMul (dgaKillP p) 0 (k + 1) (dgaKillP p).one =
        (dgaKillP p).add 0 (dgaNatMul (dgaKillP p) 0 k (dgaKillP p).one) (dgaKillP p).one := rfl
    rw [hstep, ih]
    show (k : Int) + 1 = ((k + 1 : Nat) : Int)
    omega

private theorem dgaKillP_hasNonzeroModPSquare (p : Nat) (hp : 2 ≤ p) :
    HasNonzeroModPSquare (dgaKillP p) p := by
  refine ⟨(1 : Int), ?_, ?_⟩
  · show killPDiff p 0 1 = dgaNatUnit (dgaKillP p) p
    rw [dgaKillP_natUnit]
    simp [killPDiff]
  · intro hb
    have hdvd : (p : Int) ∣ (1 : Int) := (dgaKillP_even_homology p 1 1).2.mp hb
    rcases hdvd with ⟨q, hq⟩
    have hnat : p * q.natAbs = 1 := by
      have habs := congrArg Int.natAbs hq.symm
      simpa [Int.natAbs_mul] using habs
    rcases Nat.eq_zero_or_pos q.natAbs with hq0 | hqpos
    · rw [hq0, Nat.mul_zero] at hnat; omega
    · have hmul : p * 1 ≤ p * q.natAbs := Nat.mul_le_mul_left p hqpos
      omega

private theorem dgaFormal_not_hasNonzeroModPSquare (p : Nat) (hp : 2 ≤ p) :
    ¬ HasNonzeroModPSquare (dgaFormal p hp) p := by
  rintro ⟨y, _, hnb⟩
  apply hnb
  refine ⟨formalZero p hp 3, ?_⟩
  show formalZero p hp 2 = (dgaFormal p hp).mul 1 1 y y
  cases y with | mk v hz =>
  have hv0 : v.val = 0 := hz rfl
  simp only [dgaFormal, formalZero, FormalElem.mk.injEq]
  apply Fin.ext
  show 0 = (v.val * v.val) % p
  rw [hv0]; simp

private theorem dgaFp_natUnit (p : Nat) (hp : 2 ≤ p) (k : Nat) :
    (dgaNatUnit (dgaFp p hp) k).val.val = k % p := by
  unfold dgaNatUnit
  induction k with
  | zero =>
    show 0 = 0 % p
    simp
  | succ k ih =>
    show ((dgaNatMul (dgaFp p hp) 0 k (dgaFp p hp).one).val.val + 1) % p = (k + 1) % p
    rw [ih, Nat.mod_add_mod]

private theorem no_dgaHom_fp_to_killP (p : Nat) (hp : 2 ≤ p)
    (f : DGAHom (dgaFp p hp) (dgaKillP p)) : False := by
  have hp_zero : dgaNatUnit (dgaFp p hp) p = (dgaFp p hp).zero 0 := by
    have hv : (dgaNatUnit (dgaFp p hp) p).val.val = 0 := by
      rw [dgaFp_natUnit, Nat.mod_self]
    cases h : dgaNatUnit (dgaFp p hp) p with | mk v hz =>
    simp only [h] at hv
    simp only [dgaFp, fpZero, FpElem.mk.injEq]
    apply Fin.ext
    exact hv
  have h1 : (f.toFun 0 (dgaNatUnit (dgaFp p hp) p) : Int) = (p : Int) := by
    rw [dgaHom_map_natUnit, dgaKillP_natUnit]
  have h2 : (f.toFun 0 (dgaNatUnit (dgaFp p hp) p) : Int) = (0 : Int) := by
    rw [hp_zero, f.map_zero]; rfl
  have hp0 : (p : Int) = 0 := h1.symm.trans h2
  omega

/-! ### Section 5: Tate-Valued Frobenius Separation f_3 != f_2 -/

private theorem dgaKillP_frob_vanishing (p : Nat) (hp : 2 ≤ p) :
    ∃ eFrob : (dgaKillP p).Carrier 1,
      (dgaKillP p).diff 0 eFrob = dgaNatUnit (dgaKillP p) (p ^ p) ∧
      IsBoundary (dgaKillP p) 2 ((dgaKillP p).mul 1 1 eFrob eFrob) := by
  let eFrob : Int := ((p ^ (p - 1) : Nat) : Int)
  refine ⟨eFrob, ?_, ?_⟩
  · show killPDiff p 0 eFrob = dgaNatUnit (dgaKillP p) (p ^ p)
    rw [dgaKillP_natUnit]
    simp only [killPDiff, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte, eFrob]
    have hpow : p * p ^ (p - 1) = p ^ p := by
      have h1 : (p - 1) + 1 = p := by omega
      calc p * p ^ (p - 1) = p ^ (p - 1) * p := Nat.mul_comm _ _
        _ = p ^ ((p - 1) + 1) := (Nat.pow_succ p (p - 1)).symm
        _ = p ^ p := by rw [h1]
    exact_mod_cast hpow
  · refine ⟨((p ^ (2 * p - 3) : Nat) : Int), ?_⟩
    show killPDiff p 2 ((p ^ (2 * p - 3) : Nat) : Int) = eFrob * eFrob
    simp only [killPDiff, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte, eFrob]
    have hpow : p * p ^ (2 * p - 3) = p ^ (p - 1) * p ^ (p - 1) := by
      rw [← Nat.pow_add]
      have h1 : 1 + (2 * p - 3) = (p - 1) + (p - 1) := by omega
      calc p * p ^ (2 * p - 3) = p ^ 1 * p ^ (2 * p - 3) := by rw [Nat.pow_one]
        _ = p ^ (1 + (2 * p - 3)) := (Nat.pow_add p 1 (2 * p - 3)).symm
        _ = p ^ ((p - 1) + (p - 1)) := by rw [h1]
    exact_mod_cast hpow

/-! ### Section 6: Constructive p-adic integers Z_p & S^1-equivariance obstruction -/

private theorem ringHom_map_natCast {A B : RingObj} (g : RingHom A B) (k : Nat) :
    g.toFun (ringNatCast A k) = ringNatCast B k := by
  induction k with
  | zero => exact g.map_zero
  | succ k ih =>
    show g.toFun (A.add (ringNatCast A k) A.one) = B.add (ringNatCast B k) B.one
    rw [g.map_add, ih, g.map_one]

private theorem padic_natCast_coeff (p : Nat) (hp : 2 ≤ p) (k n : Nat) :
    ((ringNatCast (padicRing p hp) k).coeff n).val = k % (p ^ (n + 1)) := by
  induction k with
  | zero =>
    show 0 = 0 % (p ^ (n + 1))
    simp
  | succ k ih =>
    show (((ringNatCast (padicRing p hp) k).coeff n).val + 1 % (p ^ (n + 1))) % (p ^ (n + 1)) =
      (k + 1) % (p ^ (n + 1))
    rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem padic_pow_ne_zero (p : Nat) (hp : 2 ≤ p) (k : Nat) :
    ringNatCast (padicRing p hp) (p ^ k) ≠ (padicRing p hp).zero := by
  intro h
  have hc := congrArg (fun x : PadicInt p => (x.coeff k).val) h
  rw [padic_natCast_coeff p hp (p ^ k) k] at hc
  have hlt : p ^ k < p ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ k := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    have h1 : p ^ k * 1 < p ^ k * p := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp) hpos
    simpa [Nat.mul_one] using h1
  rw [Nat.mod_eq_of_lt hlt] at hc
  have hpos : 0 < p ^ k := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
  have h0 : p ^ k = 0 := hc
  omega

private theorem padic_to_fp_surj (p : Nat) (hp : 2 ≤ p) :
    ∃ proj : RingHom (padicRing p hp) (fpRing p hp),
      ∀ y : Fin p, ∃ x : PadicInt p, proj.toFun x = y := by
  have hp1 : p ^ 1 = p := Nat.pow_one p
  let proj : RingHom (padicRing p hp) (fpRing p hp) := {
    toFun := fun x => ⟨(x.coeff 0).val % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    map_zero := by apply Fin.ext; simp [padicRing, fpRing]
    map_one := by
      apply Fin.ext
      show ((1 % p ^ 1) % p) = 1
      rw [hp1, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hp)]
    map_add := by
      intro a b; apply Fin.ext
      have hmod : ∀ m : Nat, (m % p ^ 1) % p = m % p := fun m => by rw [hp1, Nat.mod_mod]
      show (((a.coeff 0).val + (b.coeff 0).val) % p ^ 1) % p =
        ((a.coeff 0).val % p + (b.coeff 0).val % p) % p
      rw [hmod, Nat.add_mod]
    map_mul := by
      intro a b; apply Fin.ext
      have hmod : ∀ m : Nat, (m % p ^ 1) % p = m % p := fun m => by rw [hp1, Nat.mod_mod]
      show (((a.coeff 0).val * (b.coeff 0).val) % p ^ 1) % p =
        ((a.coeff 0).val % p * ((b.coeff 0).val % p)) % p
      rw [hmod, Nat.mul_mod]
  }
  refine ⟨proj, fun y => ?_⟩
  let x : PadicInt p := {
    coeff := fun n =>
      ⟨y.val % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show (y.val % p ^ (n + 2)) % p ^ (n + 1) = y.val % p ^ (n + 1)
      exact Nat.mod_mod_of_dvd y.val ⟨p, by rw [Nat.pow_succ]⟩
  }
  refine ⟨x, ?_⟩
  apply Fin.ext
  show (y.val % p ^ 1) % p = y.val
  rw [hp1, Nat.mod_mod, Nat.mod_eq_of_lt y.isLt]

private theorem fp_natCast_val (p : Nat) (hp : 2 ≤ p) (k : Nat) :
    (ringNatCast (fpRing p hp) k).val = k % p := by
  induction k with
  | zero =>
    show 0 = 0 % p; simp
  | succ k ih =>
    show ((ringNatCast (fpRing p hp) k).val + 1) % p = (k + 1) % p
    rw [ih, Nat.mod_add_mod]

private theorem no_ringHom_fp_to_padic (p : Nat) (hp : 2 ≤ p)
    (g : RingHom (fpRing p hp) (padicRing p hp)) : False := by
  have hfp_p : ringNatCast (fpRing p hp) p = (fpRing p hp).zero := by
    apply Fin.ext
    rw [fp_natCast_val, Nat.mod_self]
    rfl
  have h1 : ringNatCast (padicRing p hp) p = (padicRing p hp).zero := by
    calc ringNatCast (padicRing p hp) p
        = g.toFun (ringNatCast (fpRing p hp) p) := (ringHom_map_natCast g p).symm
      _ = g.toFun (fpRing p hp).zero := by rw [hfp_p]
      _ = (padicRing p hp).zero := g.map_zero
  have hne := padic_pow_ne_zero p hp 1
  rw [Nat.pow_one] at hne
  exact hne h1

end OMA.S_mo_334371

theorem OMA.solution : type_of% @OMA.S_mo_334371.main :=
  ⟨⟨OMA.S_mo_334371.prime_2, OMA.S_mo_334371.prime_3, OMA.S_mo_334371.prime_5⟩,
   fun p hp =>
     ⟨OMA.S_mo_334371.dgaFormal_vanishingH1 p hp.1,
      OMA.S_mo_334371.dgaKillP_vanishingH1 p hp.1,
      OMA.S_mo_334371.dgaKillP_even_homology p,
      OMA.S_mo_334371.dgaKillP_odd_cycle_zero p hp.1,
      fun _ _ hzz => OMA.S_mo_334371.hasNonzeroModPSquare_of_zigZag p hzz,
      OMA.S_mo_334371.dgaKillP_hasNonzeroModPSquare p hp.1,
      OMA.S_mo_334371.dgaFormal_not_hasNonzeroModPSquare p hp.1,
      fun hzz =>
        OMA.S_mo_334371.dgaFormal_not_hasNonzeroModPSquare p hp.1
          ((OMA.S_mo_334371.hasNonzeroModPSquare_of_zigZag p hzz).mpr
            (OMA.S_mo_334371.dgaKillP_hasNonzeroModPSquare p hp.1)),
      OMA.S_mo_334371.no_dgaHom_fp_to_killP p hp.1,
      OMA.S_mo_334371.dgaKillP_frob_vanishing p hp.1,
      OMA.S_mo_334371.padic_pow_ne_zero p hp.1,
      OMA.S_mo_334371.padic_to_fp_surj p hp.1,
      OMA.S_mo_334371.no_ringHom_fp_to_padic p hp.1⟩⟩
