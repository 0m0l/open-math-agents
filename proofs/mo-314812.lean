import OMAStatements.S_mo_314812

open OMA.S_mo_314812

private lemma part1_steinitz_swan {R : Type*} [Ring R] (I J : R → Prop)
    (hIadd : ∀ x y, I x → I y → I (x + y))
    (hImul : ∀ r x, I x → I (r * x))
    (hJadd : ∀ x y, J x → J y → J (x + y))
    (hJmul : ∀ r x, J x → J (r * x))
    (hcomax : ∃ a b : R, I a ∧ J b ∧ a + b = 1) :
    ∃ Φ : {x : R // I x} × {y : R // J y} → R × {z : R // I z ∧ J z},
      Function.Injective Φ ∧ Function.Surjective Φ ∧
      (∀ r : R, ∀ p : {x : R // I x} × {y : R // J y},
        (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
            ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).1 = r * (Φ p).1 ∧
        (Φ (⟨r * p.1.1, hImul r p.1.1 p.1.2⟩,
            ⟨r * p.2.1, hJmul r p.2.1 p.2.2⟩)).2.1 = r * (Φ p).2.1) := by
  rcases hcomax with ⟨a, b, ha, hb, hab⟩
  have hIsub : ∀ x y, I x → I y → I (x - y) := by
    intro x y hx hy
    rw [sub_eq_add_neg, ← neg_one_mul y]
    exact hIadd x ((-1) * y) hx (hImul (-1) y hy)
  have hJsub : ∀ x y, J x → J y → J (x - y) := by
    intro x y hx hy
    rw [sub_eq_add_neg, ← neg_one_mul y]
    exact hJadd x ((-1) * y) hx (hJmul (-1) y hy)
  have hb_eq : b = 1 - a := by
    have h := congrArg ((-a) + ·) hab
    rw [← add_assoc, neg_add_cancel, zero_add] at h
    rw [h, sub_eq_add_neg, add_comm]
  have ha_eq : a = 1 - b := by
    have h := congrArg (· + (-b)) hab
    rw [add_assoc, add_neg_cancel, add_zero] at h
    rw [h, sub_eq_add_neg]
  have hab_comm : a * b = b * a := by
    rw [hb_eq, mul_sub, sub_mul, mul_one, one_mul]
  have hmem : ∀ (x y : R), I x → J y → I (x * b - y * a) ∧ J (x * b - y * a) := by
    intro x y hx hy
    constructor
    · have heq : x * b - y * a = x - (x + y) * a := by
        rw [hb_eq, mul_sub, mul_one, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add_rev, add_comm (-(y * a)) (-(x * a)), ← add_assoc]
      rw [heq]
      exact hIsub x ((x + y) * a) hx (hImul (x + y) a ha)
    · have heq : x * b - y * a = (x + y) * b - y := by
        rw [ha_eq, mul_sub, mul_one, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add_rev, neg_neg, add_assoc]
      rw [heq]
      exact hJsub ((x + y) * b) y (hJmul (x + y) b hb) hy
  let Φ : {x : R // I x} × {y : R // J y} → R × {z : R // I z ∧ J z} :=
    fun p => (p.1.1 + p.2.1, ⟨p.1.1 * b - p.2.1 * a, hmem p.1.1 p.2.1 p.1.2 p.2.2⟩)
  let Ψ : R × {z : R // I z ∧ J z} → {x : R // I x} × {y : R // J y} :=
    fun q => (⟨q.1 * a + q.2.1, hIadd _ _ (hImul q.1 a ha) q.2.2.1⟩,
              ⟨q.1 * b - q.2.1, hJsub _ _ (hJmul q.1 b hb) q.2.2.2⟩)
  have hleft : ∀ p, Ψ (Φ p) = p := by
    intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      change (x + y) * a + (x * b - y * a) = x
      rw [add_mul, sub_eq_add_neg, add_assoc, add_comm (x * b) (-(y * a)), ← add_assoc,
        ← add_assoc (x * a + y * a), add_assoc (x * a) (y * a) (-(y * a)), add_neg_cancel, add_zero, ← mul_add, hab, mul_one]
    · apply Subtype.ext
      change (x + y) * b - (x * b - y * a) = y
      rw [add_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc (x * b) (y * b), add_comm (y * a) (-(x * b)), ← add_assoc (y * b),
        add_comm (y * b) (-(x * b)), ← add_assoc (x * b), ← add_assoc (x * b) (-(x * b)),
        add_neg_cancel, zero_add, ← mul_add, add_comm b a, hab, mul_one]
  have hright : ∀ q, Φ (Ψ q) = q := by
    intro ⟨r, ⟨z, hz⟩⟩
    apply Prod.ext
    · change (r * a + z) + (r * b - z) = r
      rw [sub_eq_add_neg, add_assoc (r * a) z, add_comm (r * b) (-z), ← add_assoc z (-z),
        add_neg_cancel, zero_add, ← mul_add, hab, mul_one]
    · apply Subtype.ext
      change (r * a + z) * b - (r * b - z) * a = z
      rw [add_mul, sub_mul, mul_assoc r a b, hab_comm, ← mul_assoc r b a]
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc (r * b * a) (z * b), add_comm (z * a) (-(r * b * a)),
        ← add_assoc (z * b), add_comm (z * b) (-(r * b * a)), ← add_assoc (r * b * a),
        ← add_assoc (r * b * a) (-(r * b * a)), add_neg_cancel, zero_add, ← mul_add, add_comm b a, hab, mul_one]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro p₁ p₂ h
    have h' := congrArg Ψ h
    rw [hleft p₁, hleft p₂] at h'
    exact h'
  · intro q
    exact ⟨Ψ q, hright q⟩
  · intro r ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    constructor
    · change r * x + r * y = r * (x + y)
      rw [mul_add]
    · change r * x * b - r * y * a = r * (x * b - y * a)
      rw [mul_sub, mul_assoc, mul_assoc]

private lemma hurwitz_decomp {p : ℤ × ℤ × ℤ × ℤ} (hp : isHurwitz p) :
    ∃ (x0 x1 x2 x3 s : ℤ), (s = 0 ∨ s = 1) ∧
      p = (2 * x0 + s, 2 * x1 + s, 2 * x2 + s, 2 * x3 + s) := by
  rcases p with ⟨a0, a1, a2, a3⟩
  rcases hp with ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  refine ⟨a0 / 2, a1 / 2, a2 / 2, a3 / 2, a0 % 2, ?_, ?_⟩
  · omega
  · have e0 : a0 = 2 * (a0 / 2) + a0 % 2 := by omega
    have e1 : a1 = 2 * (a1 / 2) + a0 % 2 := by omega
    have e2 : a2 = 2 * (a2 / 2) + a0 % 2 := by omega
    have e3 : a3 = 2 * (a3 / 2) + a0 % 2 := by omega
    exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))

private lemma hMul_raw_even {p q : ℤ × ℤ × ℤ × ℤ} (hp : isHurwitz p) (hq : isHurwitz q) :
    let (a0, a1, a2, a3) := p
    let (b0, b1, b2, b3) := q
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) % 2 = 0 ∧
    (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) % 2 = 0 ∧
    (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) % 2 = 0 ∧
    (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) % 2 = 0 := by
  rcases hurwitz_decomp hp with ⟨x0, x1, x2, x3, sp, hsp, rfl⟩
  rcases hurwitz_decomp hq with ⟨y0, y1, y2, y3, sq, hsq, rfl⟩
  dsimp only
  have h22 : ∀ u v : ℤ, (2 * u) * (2 * v) = 4 * (u * v) := by
    intro u v
    rw [Int.mul_assoc 2 u (2 * v), ← Int.mul_assoc u 2 v, Int.mul_comm u 2,
      Int.mul_assoc 2 u v, ← Int.mul_assoc 2 2]
    rfl
  rcases hsp with rfl | rfl <;> rcases hsq with rfl | rfl <;>
  · simp only [Int.add_zero, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, h22]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma hMul_isHurwitz {p q : ℤ × ℤ × ℤ × ℤ} (hp : isHurwitz p) (hq : isHurwitz q) :
    isHurwitz (hMul p q) := by
  rcases hurwitz_decomp hp with ⟨x0, x1, x2, x3, sp, hsp, rfl⟩
  rcases hurwitz_decomp hq with ⟨y0, y1, y2, y3, sq, hsq, rfl⟩
  unfold isHurwitz hMul
  dsimp only
  have h22 : ∀ u v : ℤ, (2 * u) * (2 * v) = 4 * (u * v) := by
    intro u v
    rw [Int.mul_assoc 2 u (2 * v), ← Int.mul_assoc u 2 v, Int.mul_comm u 2,
      Int.mul_assoc 2 u v, ← Int.mul_assoc 2 2]
    rfl
  rcases hsp with rfl | rfl <;> rcases hsq with rfl | rfl <;>
  · simp only [Int.add_zero, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, h22]
    refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma hNorm_mul4 {q : ℤ × ℤ × ℤ × ℤ} (hq : isHurwitz q) :
    4 * hNorm q = q.1 * q.1 + q.2.1 * q.2.1 + q.2.2.1 * q.2.2.1 + q.2.2.2 * q.2.2.2 := by
  rcases hurwitz_decomp hq with ⟨x0, x1, x2, x3, s, hs, rfl⟩
  unfold hNorm
  dsimp only
  rcases hs with rfl | rfl
  · have hsum : (2 * x0 + 0) * (2 * x0 + 0) + (2 * x1 + 0) * (2 * x1 + 0) +
        (2 * x2 + 0) * (2 * x2 + 0) + (2 * x3 + 0) * (2 * x3 + 0) =
        4 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) := by
      simp only [Int.add_zero, Int.mul_add, Int.mul_assoc]
      have e : ∀ z : ℤ, 2 * (z * (2 * z)) = 4 * (z * z) := by
        intro z
        rw [← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc 2 z z, ← Int.mul_assoc 2 2]
        rfl
      rw [e x0, e x1, e x2, e x3]
    omega
  · have hsq : ∀ z : ℤ, (2 * z + 1) * (2 * z + 1) = 4 * (z * z + z) + 1 := by
      intro z
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc 2 z (2 * z),
        ← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc 2 z z, ← Int.mul_assoc 2 2 (z * z)]
      have h4 : (2 : ℤ) * 2 = 4 := rfl
      rw [h4]
      omega
    rw [hsq x0, hsq x1, hsq x2, hsq x3]
    omega

private lemma euler_four_square (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) :
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) * (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) +
    (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) * (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) +
    (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) * (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) +
    (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) * (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
    (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) := by
  have h1 : ∀ u v w x : ℤ, (u * v) * (w * x) = (u * w) * (v * x) := by
    intro u v w x
    rw [Int.mul_assoc, ← Int.mul_assoc v w x, Int.mul_comm v w, Int.mul_assoc w v x, ← Int.mul_assoc]
  have h2 : ∀ u v : ℤ, u * v = v * u := Int.mul_comm
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, h1]
  rw [h2 a1 a0, h2 a2 a0, h2 a3 a0, h2 a2 a1, h2 a3 a1, h2 a3 a2,
      h2 b1 b0, h2 b2 b0, h2 b3 b0, h2 b2 b1, h2 b3 b1, h2 b3 b2]
  omega

private lemma hNorm_hMul {p q : ℤ × ℤ × ℤ × ℤ} (hp : isHurwitz p) (hq : isHurwitz q) :
    hNorm (hMul p q) = hNorm p * hNorm q := by
  have hpq := hMul_isHurwitz hp hq
  have heven := hMul_raw_even hp hq
  rcases p with ⟨a0, a1, a2, a3⟩
  rcases q with ⟨b0, b1, b2, b3⟩
  have hnp := hNorm_mul4 hp
  have hnq := hNorm_mul4 hq
  have hnpq := hNorm_mul4 hpq
  dsimp only [hMul] at hnpq
  dsimp only at heven hnp hnq
  let r0 := a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
  let r1 := a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
  let r2 := a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
  let r3 := a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0
  have hd0 : 2 * (r0 / 2) = r0 := by omega
  have hd1 : 2 * (r1 / 2) = r1 := by omega
  have hd2 : 2 * (r2 / 2) = r2 := by omega
  have hd3 : 2 * (r3 / 2) = r3 := by omega
  have h16 : 16 * hNorm (hMul (a0, a1, a2, a3) (b0, b1, b2, b3)) =
      r0 * r0 + r1 * r1 + r2 * r2 + r3 * r3 := by
    have h4mul : 4 * (4 * hNorm (hMul (a0, a1, a2, a3) (b0, b1, b2, b3))) =
        4 * ((r0 / 2) * (r0 / 2) + (r1 / 2) * (r1 / 2) + (r2 / 2) * (r2 / 2) + (r3 / 2) * (r3 / 2)) :=
      congrArg (4 * ·) hnpq
    have hsq : ∀ z : ℤ, 4 * (z * z) = (2 * z) * (2 * z) := by
      intro z
      rw [Int.mul_assoc 2 z (2 * z), ← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc 2 z z, ← Int.mul_assoc 2 2]
      rfl
    rw [Int.mul_add, Int.mul_add, Int.mul_add, hsq, hsq, hsq, hsq, hd0, hd1, hd2, hd3] at h4mul
    omega
  have hrhs : 16 * (hNorm (a0, a1, a2, a3) * hNorm (b0, b1, b2, b3)) =
      (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) := by
    rw [← hnp, ← hnq]
    rw [Int.mul_assoc 4 (hNorm _) (4 * hNorm _), ← Int.mul_assoc (hNorm _) 4 (hNorm _),
      Int.mul_comm (hNorm _) 4, Int.mul_assoc 4 (hNorm _) (hNorm _), ← Int.mul_assoc 4 4]
    rfl
  have heul := euler_four_square a0 a1 a2 a3 b0 b1 b2 b3
  have h16eq : 16 * hNorm (hMul (a0, a1, a2, a3) (b0, b1, b2, b3)) =
      16 * (hNorm (a0, a1, a2, a3) * hNorm (b0, b1, b2, b3)) := by
    rw [h16, hrhs]
    exact heul
  omega

private lemma int_sq_nonneg (x : ℤ) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hm
    exact hm

private lemma hNorm_pos_def {q : ℤ × ℤ × ℤ × ℤ} (hq : isHurwitz q) :
    0 ≤ hNorm q ∧ (hNorm q = 0 ↔ q = (0, 0, 0, 0)) := by
  have h4 := hNorm_mul4 hq
  rcases q with ⟨a0, a1, a2, a3⟩
  dsimp only at h4
  have s0 : 0 ≤ a0 * a0 := int_sq_nonneg a0
  have s1 : 0 ≤ a1 * a1 := int_sq_nonneg a1
  have s2 : 0 ≤ a2 * a2 := int_sq_nonneg a2
  have s3 : 0 ≤ a3 * a3 := int_sq_nonneg a3
  constructor
  · omega
  · constructor
    · intro h0
      have z0 : a0 * a0 = 0 := by omega
      have z1 : a1 * a1 = 0 := by omega
      have z2 : a2 * a2 = 0 := by omega
      have z3 : a3 * a3 = 0 := by omega
      have e0 : a0 = 0 := (Int.mul_eq_zero.mp z0).elim id id
      have e1 : a1 = 0 := (Int.mul_eq_zero.mp z1).elim id id
      have e2 : a2 = 0 := (Int.mul_eq_zero.mp z2).elim id id
      have e3 : a3 = 0 := (Int.mul_eq_zero.mp z3).elim id id
      rw [e0, e1, e2, e3]
    · intro hq0
      rw [hq0]
      rfl

private def hConj (q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (q.1, -q.2.1, -q.2.2.1, -q.2.2.2)

private lemma hConj_isHurwitz {q : ℤ × ℤ × ℤ × ℤ} (hq : isHurwitz q) :
    isHurwitz (hConj q) := by
  rcases q with ⟨a0, a1, a2, a3⟩
  rcases hq with ⟨h1, h2, h3⟩
  unfold isHurwitz hConj
  dsimp only at h1 h2 h3 ⊢
  omega

private lemma hNorm_hConj (q : ℤ × ℤ × ℤ × ℤ) : hNorm (hConj q) = hNorm q := by
  rcases q with ⟨a0, a1, a2, a3⟩
  unfold hNorm hConj
  dsimp only
  rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg]

private lemma hSub_isHurwitz {p q : ℤ × ℤ × ℤ × ℤ} (hp : isHurwitz p) (hq : isHurwitz q) :
    isHurwitz (hSub p q) := by
  rcases p with ⟨a0, a1, a2, a3⟩
  rcases q with ⟨b0, b1, b2, b3⟩
  rcases hp with ⟨h1, h2, h3⟩
  rcases hq with ⟨k1, k2, k3⟩
  unfold isHurwitz hSub
  dsimp only at h1 h2 h3 k1 k2 k3 ⊢
  omega

private lemma hAdd_hSub_cancel (u x : ℤ × ℤ × ℤ × ℤ) : hAdd x (hSub u x) = u := by
  rcases u with ⟨a0, a1, a2, a3⟩
  rcases x with ⟨b0, b1, b2, b3⟩
  unfold hAdd hSub
  dsimp only
  refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

private lemma hMul_sub_right {u x v : ℤ × ℤ × ℤ × ℤ}
    (hu : isHurwitz u) (hx : isHurwitz x) (hv : isHurwitz v) :
    hMul (hSub u x) v = hSub (hMul u v) (hMul x v) := by
  have he1 := hMul_raw_even (hSub_isHurwitz hu hx) hv
  have he2 := hMul_raw_even hu hv
  have he3 := hMul_raw_even hx hv
  rcases u with ⟨a0, a1, a2, a3⟩
  rcases x with ⟨c0, c1, c2, c3⟩
  rcases v with ⟨b0, b1, b2, b3⟩
  unfold hMul hSub
  dsimp only at he1 he2 he3 ⊢
  simp only [Int.sub_mul] at he1 ⊢
  refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

private lemma hMul_mul_conj {q v : ℤ × ℤ × ℤ × ℤ} (hq : isHurwitz q) (hv : isHurwitz v) :
    hMul (hMul q v) (hConj v) =
      (hNorm v * q.1, hNorm v * q.2.1, hNorm v * q.2.2.1, hNorm v * q.2.2.2) := by
  have hqv := hMul_isHurwitz hq hv
  have hvc := hConj_isHurwitz hv
  have he1 := hMul_raw_even hq hv
  have he2 := hMul_raw_even hqv hvc
  have hnv := hNorm_mul4 hv
  rcases q with ⟨a0, a1, a2, a3⟩
  rcases v with ⟨b0, b1, b2, b3⟩
  dsimp only at he1 he2 hnv
  unfold hMul hConj
  dsimp only
  have hd0 : 2 * ((a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) / 2) =
      a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 := by omega
  have hd1 : 2 * ((a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) / 2) =
      a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2 := by omega
  have hd2 : 2 * ((a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) / 2) =
      a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1 := by omega
  have hd3 : 2 * ((a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) / 2) =
      a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0 := by omega
  have hnorm_eq : b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 = 4 * hNorm (b0, b1, b2, b3) := hnv.symm
  have hcomm : ∀ x y : ℤ, x * y = y * x := Int.mul_comm
  have hassoc : ∀ x y z : ℤ, x * y * z = x * (y * z) := Int.mul_assoc
  have step : ∀ (lhs : ℤ) (a : ℤ),
      2 * lhs = a * (b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3) →
      lhs / 2 = hNorm (b0, b1, b2, b3) * a := by
    intro lhs a hlhs
    rw [hnorm_eq] at hlhs
    have h4 : a * (4 * hNorm (b0, b1, b2, b3)) = 4 * (hNorm (b0, b1, b2, b3) * a) := by
      rw [Int.mul_comm a, Int.mul_assoc]
    rw [h4] at hlhs
    omega
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply step _ a0
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, hd0, hd1, hd2, hd3]
    simp only [Int.add_mul, Int.sub_mul, hassoc]
    rw [hcomm b1 b0, hcomm b2 b0, hcomm b3 b0, hcomm b2 b1, hcomm b3 b1, hcomm b3 b2]
    omega
  · apply step _ a1
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, hd0, hd1, hd2, hd3]
    simp only [Int.add_mul, Int.sub_mul, hassoc]
    rw [hcomm b1 b0, hcomm b2 b0, hcomm b3 b0, hcomm b2 b1, hcomm b3 b1, hcomm b3 b2]
    omega
  · apply step _ a2
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, hd0, hd1, hd2, hd3]
    simp only [Int.add_mul, Int.sub_mul, hassoc]
    rw [hcomm b1 b0, hcomm b2 b0, hcomm b3 b0, hcomm b2 b1, hcomm b3 b1, hcomm b3 b2]
    omega
  · apply step _ a3
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, ← Int.mul_assoc, hd0, hd1, hd2, hd3]
    simp only [Int.add_mul, Int.sub_mul, hassoc]
    rw [hcomm b1 b0, hcomm b2 b0, hcomm b3 b0, hcomm b2 b1, hcomm b3 b1, hcomm b3 b2]
    omega

private lemma int_sq_le_sq {x m : ℤ} (h1 : -m ≤ x) (h2 : x ≤ m) :
    x * x ≤ m * m := by
  have hprod : 0 ≤ (m - x) * (m + x) := Int.mul_nonneg (by omega) (by omega)
  have hexp : (m - x) * (m + x) = m * m - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x m]
    omega
  omega

private lemma int_sq_lt_sq {x m : ℤ} (h1 : -m < x) (h2 : x < m) :
    x * x < m * m := by
  have hprod : 0 < (m - x) * (m + x) := Int.mul_pos (by omega) (by omega)
  have hexp : (m - x) * (m + x) = m * m - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x m]
    omega
  omega

private lemma hurwitz_left_euclidean {u v : ℤ × ℤ × ℤ × ℤ}
    (hu : isHurwitz u) (hv : isHurwitz v) (hv0 : v ≠ (0, 0, 0, 0)) :
    ∃ q r, isHurwitz q ∧ isHurwitz r ∧ u = hAdd (hMul q v) r ∧
      0 ≤ hNorm r ∧ hNorm r < hNorm v := by
  have hpos := hNorm_pos_def hv
  have hm_pos : 0 < hNorm v := by
    have hne : hNorm v ≠ 0 := fun h => hv0 (hpos.2.mp h)
    omega
  let m : ℤ := hNorm v
  let w := hMul u (hConj v)
  have hw : isHurwitz w := hMul_isHurwitz hu (hConj_isHurwitz hv)
  let c0 : ℤ := (w.1 + m) / (2 * m)
  let c1 : ℤ := (w.2.1 + m) / (2 * m)
  let c2 : ℤ := (w.2.2.1 + m) / (2 * m)
  let c3 : ℤ := (w.2.2.2 + m) / (2 * m)
  have hrem : ∀ z : ℤ, -m ≤ z - m * (2 * ((z + m) / (2 * m))) ∧
      z - m * (2 * ((z + m) / (2 * m))) < m := by
    intro z
    have hmod1 : 0 ≤ (z + m) % (2 * m) := Int.emod_nonneg (z + m) (by omega)
    have hmod2 : (z + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos (z + m) (by omega)
    have hdiv : 2 * m * ((z + m) / (2 * m)) + (z + m) % (2 * m) = z + m :=
      Int.mul_ediv_add_emod (z + m) (2 * m)
    have hcomm : m * (2 * ((z + m) / (2 * m))) = 2 * m * ((z + m) / (2 * m)) := by
      rw [← Int.mul_assoc, Int.mul_comm m 2]
    omega
  have hr0 : -m ≤ w.1 - m * (2 * c0) ∧ w.1 - m * (2 * c0) < m := hrem w.1
  have hr1 : -m ≤ w.2.1 - m * (2 * c1) ∧ w.2.1 - m * (2 * c1) < m := hrem w.2.1
  have hr2 : -m ≤ w.2.2.1 - m * (2 * c2) ∧ w.2.2.1 - m * (2 * c2) < m := hrem w.2.2.1
  have hr3 : -m ≤ w.2.2.2 - m * (2 * c3) ∧ w.2.2.2 - m * (2 * c3) < m := hrem w.2.2.2
  have hm_pos' : 0 < m := hm_pos
  have finish : ∀ q : ℤ × ℤ × ℤ × ℤ, isHurwitz q →
      (w.1 - m * q.1) * (w.1 - m * q.1) +
      (w.2.1 - m * q.2.1) * (w.2.1 - m * q.2.1) +
      (w.2.2.1 - m * q.2.2.1) * (w.2.2.1 - m * q.2.2.1) +
      (w.2.2.2 - m * q.2.2.2) * (w.2.2.2 - m * q.2.2.2) < 4 * (m * m) →
      ∃ q r, isHurwitz q ∧ isHurwitz r ∧ u = hAdd (hMul q v) r ∧
        0 ≤ hNorm r ∧ hNorm r < hNorm v := by
    intro q hq hlt
    let r := hSub u (hMul q v)
    have hr_hurw : isHurwitz r := hSub_isHurwitz hu (hMul_isHurwitz hq hv)
    have hr_nonneg : 0 ≤ hNorm r := (hNorm_pos_def hr_hurw).1
    have hr_mul : hMul r (hConj v) =
        (w.1 - m * q.1, w.2.1 - m * q.2.1, w.2.2.1 - m * q.2.2.1, w.2.2.2 - m * q.2.2.2) := by
      dsimp only [r]
      rw [hMul_sub_right hu (hMul_isHurwitz hq hv) (hConj_isHurwitz hv), hMul_mul_conj hq hv]
      rfl
    have h4 : 4 * (hNorm r * m) < 4 * (m * m) := by
      have hnm : hNorm r * m = hNorm (hMul r (hConj v)) := by
        rw [hNorm_hMul hr_hurw (hConj_isHurwitz hv), hNorm_hConj]
      rw [hnm, hNorm_mul4 (hMul_isHurwitz hr_hurw (hConj_isHurwitz hv)), hr_mul]
      exact hlt
    have hrm_lt : hNorm r * m < m * m := by omega
    have hr_lt : hNorm r < m := by
      apply Classical.byContradiction
      intro hge
      have hge' : m ≤ hNorm r := by omega
      have hmul_ge : m * m ≤ hNorm r * m := Int.mul_le_mul_of_nonneg_right hge' (by omega)
      omega
    exact ⟨q, r, hq, hr_hurw, (hAdd_hSub_cancel u (hMul q v)).symm, hr_nonneg, hr_lt⟩
  by_cases hall :
      w.1 - m * (2 * c0) = -m ∧
      w.2.1 - m * (2 * c1) = -m ∧
      w.2.2.1 - m * (2 * c2) = -m ∧
      w.2.2.2 - m * (2 * c3) = -m
  · rcases hall with ⟨e0, e1, e2, e3⟩
    apply finish (2 * c0 - 1, 2 * c1 - 1, 2 * c2 - 1, 2 * c3 - 1)
    · unfold isHurwitz; dsimp only; omega
    · dsimp only
      have z0 : w.1 - m * (2 * c0 - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      have z1 : w.2.1 - m * (2 * c1 - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      have z2 : w.2.2.1 - m * (2 * c2 - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      have z3 : w.2.2.2 - m * (2 * c3 - 1) = 0 := by rw [Int.mul_sub, Int.mul_one]; omega
      rw [z0, z1, z2, z3]
      have hmm : 0 < m * m := Int.mul_pos hm_pos hm_pos
      omega
  · apply finish (2 * c0, 2 * c1, 2 * c2, 2 * c3)
    · unfold isHurwitz; dsimp only; omega
    · dsimp only
      have le0 := int_sq_le_sq hr0.1 (by omega)
      have le1 := int_sq_le_sq hr1.1 (by omega)
      have le2 := int_sq_le_sq hr2.1 (by omega)
      have le3 := int_sq_le_sq hr3.1 (by omega)
      by_cases h0 : w.1 - m * (2 * c0) = -m
      · by_cases h1 : w.2.1 - m * (2 * c1) = -m
        · by_cases h2 : w.2.2.1 - m * (2 * c2) = -m
          · have h3 : w.2.2.2 - m * (2 * c3) ≠ -m := fun h => hall ⟨h0, h1, h2, h⟩
            have lt3 := int_sq_lt_sq (by omega) hr3.2
            omega
          · have lt2 := int_sq_lt_sq (by omega) hr2.2
            omega
        · have lt1 := int_sq_lt_sq (by omega) hr1.2
          omega
      · have lt0 := int_sq_lt_sq (by omega) hr0.2
        omega

private lemma hurwitz_pid (I : (ℤ × ℤ × ℤ × ℤ) → Prop)
    (hI_sub : ∀ x, I x → isHurwitz x)
    (hI_zero : I (0, 0, 0, 0))
    (hI_diff : ∀ x y, I x → I y → I (hSub x y))
    (hI_mul : ∀ q x, isHurwitz q → I x → I (hMul q x)) :
    ∃ d, I d ∧ ∀ x, I x → ∃ q, isHurwitz q ∧ x = hMul q d := by
  by_cases htriv : ∀ x, I x → x = (0, 0, 0, 0)
  · refine ⟨(0, 0, 0, 0), hI_zero, fun x hx => ⟨(0, 0, 0, 0), ?_, ?_⟩⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rw [htriv x hx]; rfl
  · have hex : ∃ x, I x ∧ x ≠ (0, 0, 0, 0) := by
      apply Classical.byContradiction
      intro h
      apply htriv
      intro x hx
      apply Classical.byContradiction
      intro hx0
      exact h ⟨x, hx, hx0⟩
    have hmin_aux : ∀ (n : ℕ), (∃ x, I x ∧ x ≠ (0, 0, 0, 0) ∧ (hNorm x).toNat ≤ n) →
        ∃ d, I d ∧ d ≠ (0, 0, 0, 0) ∧ ∀ y, I y → y ≠ (0, 0, 0, 0) → hNorm d ≤ hNorm y := by
      intro n
      induction n with
      | zero =>
        rintro ⟨x, hx, hx0, hle⟩
        have hpos := hNorm_pos_def (hI_sub x hx)
        have hgt : 0 < hNorm x := by
          have hne : hNorm x ≠ 0 := fun h => hx0 (hpos.2.mp h)
          omega
        omega
      | succ n ih =>
        intro h
        by_cases hlt : ∃ x, I x ∧ x ≠ (0, 0, 0, 0) ∧ (hNorm x).toNat ≤ n
        · exact ih hlt
        · rcases h with ⟨d, hd, hd0, hdle⟩
          refine ⟨d, hd, hd0, fun y hy hy0 => ?_⟩
          have hy_pos := (hNorm_pos_def (hI_sub y hy)).1
          have hd_pos := (hNorm_pos_def (hI_sub d hd)).1
          have hynot : ¬ (hNorm y).toNat ≤ n := fun hle => hlt ⟨y, hy, hy0, hle⟩
          omega
    rcases hex with ⟨x0, hx0, hx0ne⟩
    rcases hmin_aux (hNorm x0).toNat ⟨x0, hx0, hx0ne, Nat.le_refl _⟩ with ⟨d, hd, hd0, hmin⟩
    refine ⟨d, hd, fun x hx => ?_⟩
    rcases hurwitz_left_euclidean (hI_sub x hx) (hI_sub d hd) hd0 with
      ⟨q, r, hq, hr, hxeq, hr_nn, hr_lt⟩
    have hr_eq : r = hSub x (hMul q d) := by
      rw [hxeq]
      rcases hMul q d with ⟨a0, a1, a2, a3⟩
      rcases r with ⟨b0, b1, b2, b3⟩
      unfold hAdd hSub
      dsimp only
      refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))
    have hrI : I r := by
      rw [hr_eq]
      exact hI_diff x (hMul q d) hx (hI_mul q d hq hd)
    have hr0 : r = (0, 0, 0, 0) := by
      apply Classical.byContradiction
      intro hne
      have hle := hmin r hrI hne
      omega
    refine ⟨q, hq, ?_⟩
    rw [hxeq, hr0]
    rcases hMul q d with ⟨a0, a1, a2, a3⟩
    unfold hAdd
    dsimp only
    refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

private lemma part3_lipschitz_sharpness :
    (∀ q, isLipschitz q →
        hNorm (4, 0, 0, 0) ≤ hNorm (hSub (2, 2, 2, 2) (hMul q (4, 0, 0, 0)))) ∧
    (let I_lip (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
       ∃ a b, isLipschitz a ∧ isLipschitz b ∧
         x = hAdd (hMul a (4, 0, 0, 0)) (hMul b (2, 2, 2, 2))
     ¬ ∃ d, I_lip d ∧
       (∃ q1, isLipschitz q1 ∧ (4, 0, 0, 0) = hMul q1 d) ∧
       (∃ q2, isLipschitz q2 ∧ (2, 2, 2, 2) = hMul q2 d)) ∧
    (isHurwitz (1, 1, 1, 1) ∧ (2, 2, 2, 2) = hMul (1, 1, 1, 1) (4, 0, 0, 0)) := by
  have hlip_hurw : ∀ q, isLipschitz q → isHurwitz q := by
    intro q ⟨h0, h1, h2, h3⟩
    unfold isHurwitz
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases q with ⟨a0, a1, a2, a3⟩
    rcases hq with ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    unfold hMul hSub hNorm
    dsimp only
    have e0 : (a0 * 4 - a1 * 0 - a2 * 0 - a3 * 0) / 2 = 2 * a0 := by omega
    have e1 : (a0 * 0 + a1 * 4 + a2 * 0 - a3 * 0) / 2 = 2 * a1 := by omega
    have e2 : (a0 * 0 - a1 * 0 + a2 * 4 + a3 * 0) / 2 = 2 * a2 := by omega
    have e3 : (a0 * 0 + a1 * 0 - a2 * 0 + a3 * 4) / 2 = 2 * a3 := by omega
    rw [e0, e1, e2, e3]
    have sq_ge4 : ∀ z : ℤ, z % 2 = 0 → 4 ≤ (2 - 2 * z) * (2 - 2 * z) := by
      intro z hz
      have hge : 2 ≤ 2 - 2 * z ∨ 2 - 2 * z ≤ -2 := by omega
      rcases hge with h | h
      · exact Int.mul_le_mul h h (by omega) (by omega)
      · have h' : 2 ≤ -(2 - 2 * z) := by omega
        have hm := Int.mul_le_mul h' h' (by omega) (by omega)
        rw [Int.neg_mul_neg] at hm
        exact hm
    have s0 := sq_ge4 a0 h0
    have s1 := sq_ge4 a1 h1
    have s2 := sq_ge4 a2 h2
    have s3 := sq_ge4 a3 h3
    omega
  · intro I_lip ⟨d, ⟨a, b, ha, hb, hd_eq⟩, ⟨q1, hq1, hv_eq⟩, ⟨q2, hq2, hu_eq⟩⟩
    have hd_mod4 : (d.1 % 4 = 0 ∧ d.2.1 % 4 = 0 ∧ d.2.2.1 % 4 = 0 ∧ d.2.2.2 % 4 = 0) ∨
        (d.1 % 4 = 2 ∧ d.2.1 % 4 = 2 ∧ d.2.2.1 % 4 = 2 ∧ d.2.2.2 % 4 = 2) := by
      rw [hd_eq]
      rcases a with ⟨a0, a1, a2, a3⟩
      rcases b with ⟨b0, b1, b2, b3⟩
      rcases ha with ⟨ha0, ha1, ha2, ha3⟩
      rcases hb with ⟨hb0, hb1, hb2, hb3⟩
      dsimp only at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
      unfold hAdd hMul
      dsimp only
      omega
    have hd_hurw : isHurwitz d := by
      unfold isHurwitz
      rcases hd_mod4 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> omega
    have hnd_div4 : hNorm d % 4 = 0 := by
      have h4 := hNorm_mul4 hd_hurw
      rcases d with ⟨d0, d1, d2, d3⟩
      dsimp only at h4 hd_mod4
      rcases hd_mod4 with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · have hsq4 : ∀ z : ℤ, z % 4 = 0 → (z * z) % 16 = 0 := by
          intro z hz
          have ez : z = 4 * (z / 4) := by omega
          rw [ez, Int.mul_assoc 4 (z / 4) (4 * (z / 4)), ← Int.mul_assoc (z / 4) 4, Int.mul_comm (z / 4) 4,
            Int.mul_assoc 4 (z / 4), ← Int.mul_assoc 4 4]
          have h16 : (4 : ℤ) * 4 = 16 := rfl
          rw [h16]
          omega
        have s0 := hsq4 d0 h0
        have s1 := hsq4 d1 h1
        have s2 := hsq4 d2 h2
        have s3 := hsq4 d3 h3
        omega
      · have hsq2 : ∀ z : ℤ, z % 4 = 2 → (z * z) % 16 = 4 := by
          intro z hz
          have ez : z = 4 * (z / 4) + 2 := by omega
          rw [ez, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 4 (z / 4) (4 * (z / 4)),
            ← Int.mul_assoc (z / 4) 4, Int.mul_comm (z / 4) 4, Int.mul_assoc 4 (z / 4), ← Int.mul_assoc 4 4]
          have h16 : (4 : ℤ) * 4 = 16 := rfl
          rw [h16]
          omega
        have s0 := hsq2 d0 h0
        have s1 := hsq2 d1 h1
        have s2 := hsq2 d2 h2
        have s3 := hsq2 d3 h3
        omega
    have hnorm_v : hNorm (4, 0, 0, 0) = hNorm q1 * hNorm d := by
      rw [hv_eq]
      exact hNorm_hMul (hlip_hurw q1 hq1) hd_hurw
    have hnd_nn : 0 ≤ hNorm d := (hNorm_pos_def hd_hurw).1
    have hnq1_nn : 0 ≤ hNorm q1 := (hNorm_pos_def (hlip_hurw q1 hq1)).1
    have hnv4 : hNorm (4, 0, 0, 0) = 4 := rfl
    rw [hnv4] at hnorm_v
    have hnd4 : hNorm d = 4 := by
      have hne0 : hNorm d ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hnorm_v; omega
      have hge4 : 4 ≤ hNorm d := by omega
      have hq1_pos : 1 ≤ hNorm q1 := by
        apply Classical.byContradiction
        intro h0
        have hz : hNorm q1 = 0 := by omega
        rw [hz, Int.zero_mul] at hnorm_v
        omega
      have hmul_ge : 1 * hNorm d ≤ hNorm q1 * hNorm d :=
        Int.mul_le_mul_of_nonneg_right hq1_pos hnd_nn
      omega
    have hnq1_1 : hNorm q1 = 1 := by
      rw [hnd4] at hnorm_v
      omega
    have hd_all4 : d.1 % 4 = 0 ∧ d.2.1 % 4 = 0 ∧ d.2.2.1 % 4 = 0 ∧ d.2.2.2 % 4 = 0 := by
      rcases hd_mod4 with h0 | ⟨h0, h1, h2, h3⟩
      · exact h0
      · exfalso
        have hq1_4 := hNorm_mul4 (hlip_hurw q1 hq1)
        rw [hnq1_1] at hq1_4
        rcases q1 with ⟨x0, x1, x2, x3⟩
        rcases hq1 with ⟨hx0, hx1, hx2, hx3⟩
        dsimp only at hq1_4 hx0 hx1 hx2 hx3
        have sq_pos : ∀ z : ℤ, z % 2 = 0 → z = 0 ∨ z = 2 ∨ z = -2 ∨ 16 ≤ z * z := by
          intro z hz
          by_cases hlt : -2 ≤ z ∧ z ≤ 2
          · omega
          · right; right; right
            have hge : 4 ≤ z ∨ z ≤ -4 := by omega
            rcases hge with h | h
            · exact Int.mul_le_mul h h (by omega) (by omega)
            · have h' : 4 ≤ -z := by omega
              have hm := Int.mul_le_mul h' h' (by omega) (by omega)
              rw [Int.neg_mul_neg] at hm
              exact hm
        have p0 := sq_pos x0 hx0
        have p1 := sq_pos x1 hx1
        have p2 := sq_pos x2 hx2
        have p3 := sq_pos x3 hx3
        have s0 := int_sq_nonneg x0
        have s1 := int_sq_nonneg x1
        have s2 := int_sq_nonneg x2
        have s3 := int_sq_nonneg x3
        have hmul_d : hMul (hConj (x0, x1, x2, x3)) (4, 0, 0, 0) = d := by
          have h1' : hMul (hConj (x0, x1, x2, x3)) (hMul (x0, x1, x2, x3) d) =
              (hNorm (x0, x1, x2, x3) * d.1, hNorm (x0, x1, x2, x3) * d.2.1,
               hNorm (x0, x1, x2, x3) * d.2.2.1, hNorm (x0, x1, x2, x3) * d.2.2.2) := by
            rcases d with ⟨d0, d1, d2, d3⟩
            have hq_unit : (x0 = 2 ∨ x0 = -2) ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∨
                           x0 = 0 ∧ (x1 = 2 ∨ x1 = -2) ∧ x2 = 0 ∧ x3 = 0 ∨
                           x0 = 0 ∧ x1 = 0 ∧ (x2 = 2 ∨ x2 = -2) ∧ x3 = 0 ∨
                           x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ (x3 = 2 ∨ x3 = -2) := by
              rcases p0 with rfl | rfl | rfl | g0 <;>
              rcases p1 with rfl | rfl | rfl | g1 <;>
              rcases p2 with rfl | rfl | rfl | g2 <;>
              rcases p3 with rfl | rfl | rfl | g3 <;> omega
            rcases hq_unit with
              ⟨rfl | rfl, rfl, rfl, rfl⟩ |
              ⟨rfl, rfl | rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl | rfl, rfl⟩ |
              ⟨rfl, rfl, rfl, rfl | rfl⟩ <;>
            · unfold hMul hConj hNorm
              dsimp only
              refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))
          rw [← hv_eq, hnq1_1, Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul] at h1'
          exact h1'
        rw [← hmul_d] at h0
        unfold hMul hConj at h0
        dsimp only at h0
        omega
    rcases q2 with ⟨y0, y1, y2, y3⟩
    rcases d with ⟨d0, d1, d2, d3⟩
    rcases hq2 with ⟨hy0, hy1, hy2, hy3⟩
    rcases hd_all4 with ⟨hd0, hd1, hd2, hd3⟩
    dsimp only at hy0 hy1 hy2 hy3 hd0 hd1 hd2 hd3
    have hcoord := congrArg Prod.fst hu_eq
    unfold hMul at hcoord
    dsimp only at hcoord
    have m8 : ∀ y d : ℤ, y % 2 = 0 → d % 4 = 0 → (y * d) % 8 = 0 := by
      intro y d hy hd
      have ey : y = 2 * (y / 2) := by omega
      have ed : d = 4 * (d / 4) := by omega
      rw [ey, ed, Int.mul_assoc 2 (y / 2) (4 * (d / 4)), ← Int.mul_assoc (y / 2) 4 (d / 4),
        Int.mul_comm (y / 2) 4, Int.mul_assoc 4 (y / 2) (d / 4), ← Int.mul_assoc 2 4]
      have h8 : (2 : ℤ) * 4 = 8 := rfl
      rw [h8]
      omega
    have p0 := m8 y0 d0 hy0 hd0
    have p1 := m8 y1 d1 hy1 hd1
    have p2 := m8 y2 d2 hy2 hd2
    have p3 := m8 y3 d3 hy3 hd3
    omega
  · constructor
    · exact ⟨rfl, rfl, rfl⟩
    · rfl

theorem OMA.solution : type_of% @OMA.S_mo_314812.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ I J hIadd hImul hJadd hJmul hcomax
    exact part1_steinitz_swan I J hIadd hImul hJadd hJmul hcomax
  · refine ⟨fun p q hp hq => ⟨hMul_isHurwitz hp hq, hNorm_hMul hp hq⟩,
      fun q hq => hNorm_pos_def hq,
      fun u v hu hv hv0 => hurwitz_left_euclidean hu hv hv0,
      fun I hsub h0 hdiff hmul => hurwitz_pid I hsub h0 hdiff hmul⟩
  · exact part3_lipschitz_sharpness
