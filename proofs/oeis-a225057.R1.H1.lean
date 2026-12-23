import OMAReductions.R_oeis_a225057_R1

open OMA.S_oeis_a225057

private def qmul (D m x y : ℕ) : ℕ :=
  let a1 := x % m
  let b1 := x / m
  let a2 := y % m
  let b2 := y / m
  ((a1 * a2 + D * b1 * b2) % m) + ((a1 * b2 + b1 * a2) % m) * m

private def qsq1 (D m x : ℕ) : ℕ := qmul D m x x
private def qsq4 (D m x : ℕ) : ℕ := qsq1 D m (qsq1 D m (qsq1 D m (qsq1 D m x)))
private def qsq8 (D m x : ℕ) : ℕ := qsq4 D m (qsq4 D m x)
private def qsq16 (D m x : ℕ) : ℕ := qsq8 D m (qsq8 D m x)

private def qpowBase (D m base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e == 0 then 1 % m
    else
      let h := qpowBase D m base k (e / 2)
      let s := qmul D m h h
      if e % 2 == 1 then qmul D m s base else s

private def qpow16 (D m base c : ℕ) : ℕ :=
  qmul D m (qsq8 D m (qpowBase D m base 8 (c / 256))) (qpowBase D m base 8 (c % 256))

private def step1 (D m base vPrev ch vNext : ℕ) : Bool :=
  ch < 65536 && qmul D m (qsq16 D m vPrev) (qpow16 D m base ch) == vNext

private def checkSteps (D m base : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | v0, [(c1, v1)] => step1 D m base v0 c1 v1
  | v0, [(c1, v1), (c2, v2)] => step1 D m base v0 c1 v1 && step1 D m base v1 c2 v2
  | v0, [(c1, v1), (c2, v2), (c3, v3)] =>
      step1 D m base v0 c1 v1 && step1 D m base v1 c2 v2 && step1 D m base v2 c3 v3
  | v0, (c1, v1) :: (c2, v2) :: (c3, v3) :: (c4, v4) :: rest =>
      if step1 D m base v0 c1 v1 && step1 D m base v1 c2 v2 &&
         step1 D m base v2 c3 v3 && step1 D m base v3 c4 v4 then
        checkSteps D m base v4 rest
      else false

private def evalExp : ℕ → List (ℕ × ℕ) → ℕ
  | acc, [] => acc
  | acc, (c, _) :: rest => evalExp (acc * 65536 + c) rest

private def lastVal : ℕ → List (ℕ × ℕ) → ℕ
  | v, [] => v
  | _, (_, v) :: rest => lastVal v rest

private structure QE (r D : ℕ) where
  a : ZMod r
  b : ZMod r

private lemma QE.mk_eq {r D : ℕ} {x y : QE r D} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

private def QE.zero (r D : ℕ) : QE r D := ⟨0, 0⟩
private def QE.one (r D : ℕ) : QE r D := ⟨1, 0⟩
private def QE.add {r D : ℕ} (x y : QE r D) : QE r D := ⟨x.a + y.a, x.b + y.b⟩
private def QE.neg {r D : ℕ} (x : QE r D) : QE r D := ⟨-x.a, -x.b⟩
private def QE.sub {r D : ℕ} (x y : QE r D) : QE r D := ⟨x.a - y.a, x.b - y.b⟩
private def QE.mul {r D : ℕ} (x y : QE r D) : QE r D :=
  ⟨x.a * y.a + (D : ZMod r) * x.b * y.b, x.a * y.b + x.b * y.a⟩

private instance (r D : ℕ) : Zero (QE r D) := ⟨QE.zero r D⟩
private instance (r D : ℕ) : One (QE r D) := ⟨QE.one r D⟩
private instance (r D : ℕ) : Add (QE r D) := ⟨QE.add⟩
private instance (r D : ℕ) : Neg (QE r D) := ⟨QE.neg⟩
private instance (r D : ℕ) : Sub (QE r D) := ⟨QE.sub⟩
private instance (r D : ℕ) : Mul (QE r D) := ⟨QE.mul⟩

private instance (r D : ℕ) : CommRing (QE r D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by apply QE.mk_eq <;> change _ + _ + _ = _ + (_ + _) <;> ring
  zero_add x := by apply QE.mk_eq <;> change 0 + _ = _ <;> ring
  add_zero x := by apply QE.mk_eq <;> change _ + 0 = _ <;> ring
  add_comm x y := by apply QE.mk_eq <;> change _ + _ = _ + _ <;> ring
  neg_add_cancel x := by apply QE.mk_eq <;> change -_ + _ = 0 <;> ring
  sub_eq_add_neg x y := by apply QE.mk_eq <;> change _ - _ = _ + -_ <;> ring
  mul_assoc x y z := by
    apply QE.mk_eq
    · change (x.a * y.a + (D : ZMod r) * x.b * y.b) * z.a +
          (D : ZMod r) * (x.a * y.b + x.b * y.a) * z.b =
          x.a * (y.a * z.a + (D : ZMod r) * y.b * z.b) +
          (D : ZMod r) * x.b * (y.a * z.b + y.b * z.a)
      ring
    · change (x.a * y.a + (D : ZMod r) * x.b * y.b) * z.b +
          (x.a * y.b + x.b * y.a) * z.a =
          x.a * (y.a * z.b + y.b * z.a) +
          x.b * (y.a * z.a + (D : ZMod r) * y.b * z.b)
      ring
  one_mul x := by
    apply QE.mk_eq
    · change 1 * x.a + (D : ZMod r) * 0 * x.b = x.a; ring
    · change 1 * x.b + 0 * x.a = x.b; ring
  mul_one x := by
    apply QE.mk_eq
    · change x.a * 1 + (D : ZMod r) * x.b * 0 = x.a; ring
    · change x.a * 0 + x.b * 1 = x.b; ring
  left_distrib x y z := by
    apply QE.mk_eq
    · change x.a * (y.a + z.a) + (D : ZMod r) * x.b * (y.b + z.b) =
          (x.a * y.a + (D : ZMod r) * x.b * y.b) + (x.a * z.a + (D : ZMod r) * x.b * z.b)
      ring
    · change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
          (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
      ring
  right_distrib x y z := by
    apply QE.mk_eq
    · change (x.a + y.a) * z.a + (D : ZMod r) * (x.b + y.b) * z.b =
          (x.a * z.a + (D : ZMod r) * x.b * z.b) + (y.a * z.a + (D : ZMod r) * y.b * z.b)
      ring
    · change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
          (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a)
      ring
  zero_mul x := by
    apply QE.mk_eq
    · change 0 * x.a + (D : ZMod r) * 0 * x.b = 0; ring
    · change 0 * x.b + 0 * x.a = 0; ring
  mul_zero x := by
    apply QE.mk_eq
    · change x.a * 0 + (D : ZMod r) * x.b * 0 = 0; ring
    · change x.a * 0 + x.b * 0 = 0; ring
  mul_comm x y := by
    apply QE.mk_eq
    · change x.a * y.a + (D : ZMod r) * x.b * y.b = y.a * x.a + (D : ZMod r) * y.b * x.b; ring
    · change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring

private def ofNatQ (r D m x : ℕ) : QE r D := ⟨((x % m : ℕ) : ZMod r), ((x / m : ℕ) : ZMod r)⟩

private lemma ofNatQ_qmul {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) (x y : ℕ) :
    ofNatQ r D m (qmul D m x y) = ofNatQ r D m x * ofNatQ r D m y := by
  have hmod : qmul D m x y % m = (x % m * (y % m) + D * (x / m) * (y / m)) % m := by
    simp only [qmul]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hdiv : qmul D m x y / m = (x % m * (y / m) + x / m * (y % m)) % m := by
    simp only [qmul]
    have hlt : (x % m * (y % m) + D * (x / m) * (y / m)) % m < m := Nat.mod_lt _ hm
    rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
  apply QE.mk_eq
  · change ((qmul D m x y % m : ℕ) : ZMod r) =
      ((x % m : ℕ) : ZMod r) * ((y % m : ℕ) : ZMod r) +
      (D : ZMod r) * ((x / m : ℕ) : ZMod r) * ((y / m : ℕ) : ZMod r)
    rw [hmod]
    have hm' : (((x % m * (y % m) + D * (x / m) * (y / m)) % m : ℕ) : ZMod r) =
        ((x % m * (y % m) + D * (x / m) * (y / m) : ℕ) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd _ hr
    rw [hm']; push_cast; ring
  · change ((qmul D m x y / m : ℕ) : ZMod r) =
      ((x % m : ℕ) : ZMod r) * ((y / m : ℕ) : ZMod r) +
      ((x / m : ℕ) : ZMod r) * ((y % m : ℕ) : ZMod r)
    rw [hdiv]
    have hm' : (((x % m * (y / m) + x / m * (y % m)) % m : ℕ) : ZMod r) =
        ((x % m * (y / m) + x / m * (y % m) : ℕ) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd _ hr
    rw [hm']; push_cast; ring

private lemma ofNatQ_qsq1 {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) (x : ℕ) :
    ofNatQ r D m (qsq1 D m x) = (ofNatQ r D m x) ^ 2 := by
  rw [qsq1, ofNatQ_qmul hm hr, sq]

private lemma ofNatQ_qsq4 {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) (x : ℕ) :
    ofNatQ r D m (qsq4 D m x) = (ofNatQ r D m x) ^ (2 ^ 4) := by
  simp only [qsq4, ofNatQ_qsq1 hm hr, ← pow_mul]; rfl

private lemma ofNatQ_qsq8 {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) (x : ℕ) :
    ofNatQ r D m (qsq8 D m x) = (ofNatQ r D m x) ^ (2 ^ 8) := by
  simp only [qsq8, ofNatQ_qsq4 hm hr, ← pow_mul]; rfl

private lemma ofNatQ_qsq16 {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) (x : ℕ) :
    ofNatQ r D m (qsq16 D m x) = (ofNatQ r D m x) ^ (2 ^ 16) := by
  simp only [qsq16, ofNatQ_qsq8 hm hr, ← pow_mul]; rfl

private lemma ofNatQ_one {r D m : ℕ} (hm : 0 < m) (hr : r ∣ m) :
    ofNatQ r D m (1 % m) = 1 := by
  apply QE.mk_eq
  · change (((1 % m) % m : ℕ) : ZMod r) = 1
    rw [Nat.mod_mod]
    have h1 : (((1 % m : ℕ) : ZMod r)) = ((1 : ℕ) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd _ hr
    simpa using h1
  · change (((1 % m) / m : ℕ) : ZMod r) = 0
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ hm)]
    simp

private lemma ofNatQ_gen {r D m c : ℕ} (hm : 0 < m) (hr : r ∣ m) :
    ofNatQ r D m (c % m + (1 % m) * m) = ⟨(c : ZMod r), 1⟩ := by
  apply QE.mk_eq
  · change (((c % m + (1 % m) * m) % m : ℕ) : ZMod r) = (c : ZMod r)
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod, ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod_of_dvd _ hr
  · change (((c % m + (1 % m) * m) / m : ℕ) : ZMod r) = 1
    rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), zero_add]
    have h1 : (((1 % m : ℕ) : ZMod r)) = ((1 : ℕ) : ZMod r) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact Nat.mod_mod_of_dvd _ hr
    simpa using h1

private lemma ofNatQ_qpowBase {r D m base : ℕ} (hm : 0 < m) (hr : r ∣ m) :
    ∀ k e, e < 2 ^ k →
      ofNatQ r D m (qpowBase D m base k e) = (ofNatQ r D m base) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [qpowBase, ofNatQ_one hm hr]
  | succ k ih =>
    intro e he
    simp only [qpowBase]
    by_cases h0 : e = 0
    · subst h0; simp [ofNatQ_one hm hr]
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ k := by rw [pow_succ'] at he; omega
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [ofNatQ_qmul hm hr, ofNatQ_qmul hm hr, ih (e / 2) hdiv]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, two_mul, pow_add]
      · simp only [hodd, ↓reduceIte]
        rw [ofNatQ_qmul hm hr, ih (e / 2) hdiv]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, two_mul, pow_add]

private lemma ofNatQ_qpow16 {r D m base c : ℕ} (hm : 0 < m) (hr : r ∣ m) (hc : c < 65536) :
    ofNatQ r D m (qpow16 D m base c) = (ofNatQ r D m base) ^ c := by
  simp only [qpow16]
  rw [ofNatQ_qmul hm hr, ofNatQ_qsq8 hm hr,
      ofNatQ_qpowBase hm hr 8 (c / 256) (by omega),
      ofNatQ_qpowBase hm hr 8 (c % 256) (by omega)]
  have h8 : (2 ^ 8 : ℕ) = 256 := by norm_num
  have heq : c / 256 * 256 + c % 256 = c := by omega
  rw [← pow_mul, h8, ← pow_add, heq]

private lemma step1_sound {r D m base vPrev ch vNext eAcc : ℕ} (hm : 0 < m) (hr : r ∣ m)
    (hv : ofNatQ r D m vPrev = (ofNatQ r D m base) ^ eAcc)
    (hs : step1 D m base vPrev ch vNext = true) :
    ofNatQ r D m vNext = (ofNatQ r D m base) ^ (eAcc * 65536 + ch) := by
  simp only [step1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  rw [← hs.2, ofNatQ_qmul hm hr, ofNatQ_qsq16 hm hr, ofNatQ_qpow16 hm hr hs.1, hv]
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  rw [← pow_mul, h16, ← pow_add]

private lemma checkSteps_sound {r D m base : ℕ} (hm : 0 < m) (hr : r ∣ m) :
    ∀ (steps : List (ℕ × ℕ)) (eAcc vPrev : ℕ),
      ofNatQ r D m vPrev = (ofNatQ r D m base) ^ eAcc →
      checkSteps D m base vPrev steps = true →
      ofNatQ r D m (lastVal vPrev steps) = (ofNatQ r D m base) ^ (evalExp eAcc steps)
  | [], eAcc, vPrev, hv, _ => by simpa [lastVal, evalExp] using hv
  | [(c1, v1)], eAcc, vPrev, hv, h => by
      simp only [checkSteps, lastVal, evalExp] at h ⊢
      exact step1_sound hm hr hv h
  | [(c1, v1), (c2, v2)], eAcc, vPrev, hv, h => by
      simp only [checkSteps, Bool.and_eq_true, lastVal, evalExp] at h ⊢
      exact step1_sound hm hr (step1_sound hm hr hv h.1) h.2
  | [(c1, v1), (c2, v2), (c3, v3)], eAcc, vPrev, hv, h => by
      simp only [checkSteps, Bool.and_eq_true, lastVal, evalExp] at h ⊢
      exact step1_sound hm hr (step1_sound hm hr (step1_sound hm hr hv h.1.1) h.1.2) h.2
  | (c1, v1) :: (c2, v2) :: (c3, v3) :: (c4, v4) :: rest, eAcc, vPrev, hv, h => by
      simp only [checkSteps] at h
      split_ifs at h with h4
      simp only [Bool.and_eq_true] at h4
      have h1 := step1_sound hm hr hv h4.1.1.1
      have h2 := step1_sound hm hr h1 h4.1.1.2
      have h3 := step1_sound hm hr h2 h4.1.2
      have h4' := step1_sound hm hr h3 h4.2
      simpa [lastVal, evalExp] using checkSteps_sound hm hr rest _ v4 h4' h
termination_by steps => steps.length

private lemma qe_charP (r D : ℕ) [Fact r.Prime] : CharP (QE r D) r := by
  constructor
  intro n
  have hnat : ∀ k : ℕ, (k : QE r D) = ⟨(k : ZMod r), 0⟩ := by
    intro k
    induction k with
    | zero => apply QE.mk_eq <;> change (0 : ZMod r) = _ <;> simp
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      apply QE.mk_eq
      · change (k : ZMod r) + 1 = ((k + 1 : ℕ) : ZMod r); push_cast; rfl
      · change (0 : ZMod r) + 0 = 0; simp
  rw [hnat]
  constructor
  · intro hn
    have ha : (n : ZMod r) = 0 := congrArg QE.a hn
    exact (ZMod.natCast_eq_zero_iff n r).mp ha
  · intro hdvd
    apply QE.mk_eq
    · change (n : ZMod r) = 0
      exact (ZMod.natCast_eq_zero_iff n r).mpr hdvd
    · rfl

private lemma qe_fst_pow {r D : ℕ} (x : ZMod r) :
    ∀ k : ℕ, (⟨x, 0⟩ : QE r D) ^ k = ⟨x ^ k, 0⟩ := by
  intro k
  induction k with
  | zero => simp only [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    apply QE.mk_eq
    · change x ^ k * x + (D : ZMod r) * 0 * 0 = x ^ k * x; ring
    · change x ^ k * 0 + 0 * x = 0; ring

private lemma qe_snd_pow_even {r D : ℕ} :
    ∀ k : ℕ, (⟨0, 1⟩ : QE r D) ^ (2 * k) = ⟨(D : ZMod r) ^ k, 0⟩ := by
  intro k
  induction k with
  | zero => simp only [Nat.mul_zero, pow_zero]; rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, pow_succ, pow_one, pow_succ]
    apply QE.mk_eq
    · change (D : ZMod r) ^ k * (0 * 0 + (D : ZMod r) * 1 * 1) +
          (D : ZMod r) * 0 * (0 * 1 + 1 * 0) = (D : ZMod r) ^ k * (D : ZMod r)
      ring
    · change (D : ZMod r) ^ k * (0 * 1 + 1 * 0) +
          0 * (0 * 0 + (D : ZMod r) * 1 * 1) = 0
      ring

private def prodQFacs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodQFacs rest

private def radQFacs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, _, _) :: rest => q * radQFacs rest

private def sortedQ (prev : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (q, _, _) :: rest => if prev < q then sortedQ q rest else false

private lemma sortedQ_gt :
    ∀ (prev : ℕ) (l : List (ℕ × ℕ × ℕ)), sortedQ prev l = true →
      ∀ x ∈ l, prev < x.1 := by
  intro prev l
  induction l generalizing prev with
  | nil => intro _ _ hx; simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨q, e, u⟩
    intro h x hx
    simp only [sortedQ] at h
    split_ifs at h with hlt
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hlt
    · exact lt_trans hlt (ih q h x hx)

private lemma prodQFacs_dvd_of_forall {d : ℕ} :
    ∀ (prev : ℕ) (l : List (ℕ × ℕ × ℕ)),
      sortedQ prev l = true →
      (∀ x ∈ l, x.1.Prime ∧ x.1 ^ x.2.1 ∣ d) →
      prodQFacs l ∣ d := by
  intro prev l
  induction l generalizing prev with
  | nil => intro _ _; simp [prodQFacs]
  | cons hd tl ih =>
    rcases hd with ⟨q, e, u⟩
    intro hsort hall
    simp only [sortedQ] at hsort
    split_ifs at hsort with hlt
    have hqe := hall (q, e, u) (by simp)
    have htl := ih q hsort (fun x hx => hall x (by simp [hx]))
    have hcop : Nat.Coprime (q ^ e) (prodQFacs tl) := by
      have hcop_base : ∀ (m : List (ℕ × ℕ × ℕ)),
          (∀ x ∈ m, q < x.1 ∧ x.1.Prime) → Nat.Coprime q (prodQFacs m) := by
        intro m
        induction m with
        | nil => intro _; simp [prodQFacs]
        | cons y ys ihy =>
          intro hm
          rcases y with ⟨qy, ey, uy⟩
          have hy := hm (qy, ey, uy) (by simp)
          have h1 : Nat.Coprime q qy := (Nat.coprime_primes hqe.1 hy.2).mpr (ne_of_lt hy.1)
          exact (h1.pow_right ey).mul_right (ihy (fun z hz => hm z (by simp [hz])))
      exact (hcop_base tl (fun x hx =>
        ⟨sortedQ_gt q tl hsort x hx, (hall x (by simp [hx])).1⟩)).pow_left e
    simp only [prodQFacs]
    exact hcop.mul_dvd_of_dvd_of_dvd hqe.2 htl

private lemma pow_dvd_prodQFacs_of_mem :
    ∀ (l : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ),
      x ∈ l → x.1 ^ x.2.1 ∣ prodQFacs l := by
  intro l x hx
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨q, e, u⟩
    simp only [List.mem_cons] at hx
    simp only [prodQFacs]
    rcases hx with rfl | hx
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hx) _

private lemma dvd_radQFacs_of_mem :
    ∀ (l : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ),
      x ∈ l → x.1 ∣ radQFacs l := by
  intro l x hx
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨q, e, u⟩
    simp only [List.mem_cons] at hx
    simp only [radQFacs]
    rcases hx with rfl | hx
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hx) _

private def noDivSmall (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDivSmall p fuel (d + 1)

private lemma noDivSmall_sound (p : ℕ) :
    ∀ fuel d, noDivSmall p fuel d = true → p < (d + fuel) * (d + fuel) →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ hlt k hdk hkk; nlinarith
  | succ fuel ih =>
    intro d hnd hlt k hdk hkk hdvd
    simp only [noDivSmall] at hnd
    split_ifs at hnd with h1 h2
    · nlinarith
    · by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at h2
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hnd (by ring_nf at hlt ⊢; omega) k (by omega) hkk hdvd

private lemma prime_of_small {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 400)
    (hnd : noDivSmall p 20 2 = true) : p.Prime := by
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrd : p.minFac ∣ p := Nat.minFac_dvd p
  have hrsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hcomp
    nlinarith
  exact noDivSmall_sound p 20 2 hnd (by omega) p.minFac hr.two_le hrsq hrd

private def checkQFacs (p D R w0 : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (q, _, uq) :: rest =>
    if 2 ≤ q && q < 400 && noDivSmall q 20 2 then
      let vq := qpowBase D p w0 8 (R / q)
      let xa := vq % p
      let xb := vq / p
      if (uq * (xa + p - 1)) % p == 1 || (uq * xb) % p == 1 then
        checkQFacs p D R w0 rest
      else false
    else false

private def checkMorrison (p c uD w0 : ℕ) (steps : List (ℕ × ℕ))
    (facs : List (ℕ × ℕ × ℕ)) : Bool :=
  let D := c * c - 1
  let F := prodQFacs facs
  let R := radQFacs facs
  let base := c % p + (1 % p) * p
  if 3 < p && p % 2 == 1 && 2 ≤ c && (uD * D) % p == 1 &&
     (p + 1) % F == 0 && (p + 1) % R == 0 && 0 < R && R < 256 &&
     1 ≤ F && p < (F - 1) * (F - 1) && sortedQ 0 facs &&
     evalExp 0 steps == (p + 1) / R &&
     lastVal (1 % p) steps == w0 &&
     checkSteps D p base (1 % p) steps &&
     qpowBase D p w0 8 R == 1 % p then
    checkQFacs p D R w0 facs
  else false

private lemma checkMorrison_sound {p c uD w0 : ℕ} {steps : List (ℕ × ℕ)}
    {facs : List (ℕ × ℕ × ℕ)}
    (h : checkMorrison p c uD w0 steps facs = true) : p.Prime := by
  simp only [checkMorrison] at h
  split_ifs at h with hcond
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp3, hpodd⟩, hc2⟩, huD⟩, hFdvd⟩, hRdvd⟩, hRpos⟩, hRlt⟩, hF1⟩, hFsq⟩, hsort⟩, hevalE⟩, hlastV⟩, hsteps⟩, hwR⟩
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  have hp_pos : 0 < p := by omega
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime hp1
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hcomp
  have hrodd : r % 2 = 1 := by
    have hne2 : r ≠ 2 := by
      intro h2
      rw [h2] at hrp
      have := Nat.mod_eq_zero_of_dvd hrp
      omega
    rcases hr.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · exact hodd
  have _ : Fact r.Prime := ⟨hr⟩
  have _ : CharP (QE r (c * c - 1)) r := qe_charP r (c * c - 1)
  let D := c * c - 1
  let R := radQFacs facs
  have hD_add : D + 1 = c * c := by
    have : 4 ≤ c * c := by nlinarith
    omega
  let α : QE r D := ⟨(c : ZMod r), 1⟩
  let αb : QE r D := ⟨(c : ZMod r), -1⟩
  have hα_mul : α * αb = 1 := by
    apply QE.mk_eq
    · change (c : ZMod r) * (c : ZMod r) + (D : ZMod r) * 1 * (-1) = 1
      have hcast : ((D + 1 : ℕ) : ZMod r) = ((c * c : ℕ) : ZMod r) := congrArg Nat.cast hD_add
      push_cast at hcast
      linear_combination -hcast
    · change (c : ZMod r) * (-1) + 1 * (c : ZMod r) = 0; ring
  have hα_mul' : αb * α = 1 := by rw [mul_comm]; exact hα_mul
  let u : (QE r D)ˣ := ⟨α, αb, hα_mul, hα_mul'⟩
  have hw0_eq : α ^ ((p + 1) / R) = ofNatQ r D p w0 := by
    have hcs := checkSteps_sound (r := r) (D := D) (m := p) (base := c % p + (1 % p) * p)
      hp_pos hrp steps 0 (1 % p) (by simp [ofNatQ_one hp_pos hrp]) hsteps
    rw [hevalE, hlastV, ofNatQ_gen hp_pos hrp] at hcs
    exact hcs.symm
  have hR_mul : (p + 1) / R * R = p + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hRdvd)
  have hu_pow_p1 : u ^ (p + 1) = 1 := by
    apply Units.ext
    change α ^ (p + 1) = 1
    rw [← hR_mul, pow_mul, hw0_eq, ← ofNatQ_qpowBase hp_pos hrp 8 R (by omega), hwR,
        ofNatQ_one hp_pos hrp]
  let d := orderOf u
  have hd_dvd_p1 : d ∣ p + 1 := orderOf_dvd_of_pow_eq_one hu_pow_p1
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hd_dvd_p1
    have := zero_dvd_iff.mp hd_dvd_p1
    omega)
  have hD_ne0 : (D : ZMod r) ≠ 0 := by
    intro h0
    have hrD : r ∣ D := (ZMod.natCast_eq_zero_iff D r).mp h0
    have hr_uD : r ∣ uD * D := dvd_mul_of_dvd_right hrD uD
    have huD' : uD * D % p = 1 := huD
    have hsplit : uD * D = p * (uD * D / p) + 1 := by
      have := Nat.div_add_mod (uD * D) p; omega
    have hr_1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrp _)).mp (hsplit ▸ hr_uD)
    exact hr.not_dvd_one hr_1
  have hα_frob : α ^ r = ⟨(c : ZMod r), (D : ZMod r) ^ ((r - 1) / 2)⟩ := by
    have hsplit : α = ⟨(c : ZMod r), 0⟩ + ⟨0, 1⟩ := by
      apply QE.mk_eq
      · change (c : ZMod r) = (c : ZMod r) + 0; ring
      · change (1 : ZMod r) = 0 + 1; ring
    rw [hsplit, add_pow_char, qe_fst_pow, ZMod.pow_card]
    have hr_eq : r = 2 * ((r - 1) / 2) + 1 := by omega
    have hsnd : (⟨0, 1⟩ : QE r D) ^ r = ⟨0, (D : ZMod r) ^ ((r - 1) / 2)⟩ := by
      calc
        (⟨0, 1⟩ : QE r D) ^ r = (⟨0, 1⟩ : QE r D) ^ (2 * ((r - 1) / 2) + 1) := by rw [← hr_eq]
        _ = (⟨0, 1⟩ : QE r D) ^ (2 * ((r - 1) / 2)) * ⟨0, 1⟩ := pow_succ _ _
        _ = ⟨(D : ZMod r) ^ ((r - 1) / 2), 0⟩ * ⟨0, 1⟩ := by rw [qe_snd_pow_even]
        _ = ⟨0, (D : ZMod r) ^ ((r - 1) / 2)⟩ := by
          apply QE.mk_eq
          · change (D : ZMod r) ^ ((r - 1) / 2) * 0 + (D : ZMod r) * 0 * 1 = 0; ring
          · change (D : ZMod r) ^ ((r - 1) / 2) * 1 + 0 * 0 = (D : ZMod r) ^ ((r - 1) / 2); ring
    rw [hsnd]
    apply QE.mk_eq
    · change (c : ZMod r) + 0 = (c : ZMod r); ring
    · change 0 + (D : ZMod r) ^ ((r - 1) / 2) = (D : ZMod r) ^ ((r - 1) / 2); ring
  have hs_sq : ((D : ZMod r) ^ ((r - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (r - 1) / 2 * 2 = r - 1 := by omega
    rw [h2]
    exact ZMod.pow_card_sub_one_eq_one hD_ne0
  have hd_le : d ≤ r + 1 := by
    rcases sq_eq_one_iff.mp hs_sq with hs1 | hsm1
    · have hu_r : u ^ r = u := by
        apply Units.ext
        change α ^ r = α
        rw [hα_frob, hs1]
      have hu_rm1 : u ^ (r - 1) = 1 := by
        have h1 : u ^ (r - 1) * u = u := by
          rw [← pow_succ, Nat.sub_add_cancel hr.pos, hu_r]
        exact mul_right_cancel (b := u) (by simpa using h1)
      have hdvd : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one hu_rm1
      have hle : d ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hdvd
      omega
    · have hu_rp1 : u ^ (r + 1) = 1 := by
        apply Units.ext
        change α ^ (r + 1) = 1
        rw [pow_succ, hα_frob, hsm1]
        exact hα_mul'
      have hdvd : d ∣ r + 1 := orderOf_dvd_of_pow_eq_one hu_rp1
      exact Nat.le_of_dvd (by omega) hdvd
  have hfacs_all : ∀ x ∈ facs, x.1.Prime ∧ α ^ ((p + 1) / x.1) ≠ 1 := by
    have aux : ∀ l, (∀ x ∈ l, x.1 ∣ R) → checkQFacs p D R w0 l = true →
        ∀ x ∈ l, x.1.Prime ∧ α ^ ((p + 1) / x.1) ≠ 1 := by
      intro l
      induction l with
      | nil => intro _ _ _ hx; simp at hx
      | cons hd tl ih =>
        rcases hd with ⟨q, e, uq⟩
        intro hdivR hcf x hx
        simp only [checkQFacs] at hcf
        split_ifs at hcf with hqcond hbez
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqcond
        simp only [Bool.or_eq_true, beq_iff_eq] at hbez
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine ⟨prime_of_small hqcond.1.1 hqcond.1.2 hqcond.2, ?_⟩
          intro hpow1
          have hqR : q ∣ R := hdivR (q, e, uq) (by simp)
          have hexp : (p + 1) / R * (R / q) = (p + 1) / q := by
            have hqpos : 0 < q := by omega
            have h1 : ((p + 1) / R * (R / q)) * q = (p + 1) / R * R := by
              rw [mul_assoc, Nat.div_mul_cancel hqR]
            rw [hR_mul] at h1
            have := congrArg (· / q) h1
            rwa [Nat.mul_div_cancel _ hqpos] at this
          let vq := qpowBase D p w0 8 (R / q)
          have heval : α ^ ((p + 1) / q) = ofNatQ r D p vq := by
            rw [← hexp, pow_mul, hw0_eq,
                ← ofNatQ_qpowBase hp_pos hrp 8 (R / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
          rw [heval] at hpow1
          have hxa : ((vq % p : ℕ) : ZMod r) = 1 := congrArg QE.a hpow1
          have hxb : ((vq / p : ℕ) : ZMod r) = 0 := congrArg QE.b hpow1
          rcases hbez with hbx | hby
          · have hxa_p : ((vq % p + p - 1 : ℕ) : ZMod r) = 0 := by
              have h1 : vq % p + p - 1 + 1 = vq % p + p := by omega
              have h2 : ((vq % p + p - 1 + 1 : ℕ) : ZMod r) = ((vq % p + p : ℕ) : ZMod r) := by rw [h1]
              push_cast at h2
              have hp0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hrp
              rw [hxa, hp0, add_zero] at h2
              linear_combination h2
            have hr_x : r ∣ vq % p + p - 1 := (ZMod.natCast_eq_zero_iff _ r).mp hxa_p
            have hbx' : uq * (vq % p + p - 1) % p = 1 := hbx
            have hsplit : uq * (vq % p + p - 1) = p * (uq * (vq % p + p - 1) / p) + 1 := by
              have := Nat.div_add_mod (uq * (vq % p + p - 1)) p; omega
            have hr_1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrp _)).mp
              (hsplit ▸ dvd_mul_of_dvd_right hr_x uq)
            exact hr.not_dvd_one hr_1
          · have hr_y : r ∣ vq / p := (ZMod.natCast_eq_zero_iff _ r).mp hxb
            have hby' : uq * (vq / p) % p = 1 := hby
            have hsplit : uq * (vq / p) = p * (uq * (vq / p) / p) + 1 := by
              have := Nat.div_add_mod (uq * (vq / p)) p; omega
            have hr_1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrp _)).mp
              (hsplit ▸ dvd_mul_of_dvd_right hr_y uq)
            exact hr.not_dvd_one hr_1
        · exact ih (fun y hy => hdivR y (by simp [hy])) hcf x hx
    exact aux facs (fun x hx => dvd_radQFacs_of_mem facs x hx) h
  have hF_dvd_d : prodQFacs facs ∣ d := by
    apply prodQFacs_dvd_of_forall 0 facs hsort
    intro x hx
    obtain ⟨hq, hne1⟩ := hfacs_all x hx
    refine ⟨hq, ?_⟩
    by_contra hndvd
    have hqe_dvd : x.1 ^ x.2.1 ∣ p + 1 :=
      dvd_trans (pow_dvd_prodQFacs_of_mem facs x hx) (Nat.dvd_of_mod_eq_zero hFdvd)
    have hlt_fac : d.factorization x.1 < x.2.1 := by
      by_contra! hge
      exact hndvd ((hq.pow_dvd_iff_le_factorization hd_pos.ne').mpr hge)
    have hge_fac : x.2.1 ≤ (p + 1).factorization x.1 :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe_dvd
    rcases hd_dvd_p1 with ⟨m, hm⟩
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
    have hfac_add : (p + 1).factorization x.1 = d.factorization x.1 + m.factorization x.1 := by
      rw [hm, Nat.factorization_mul hd_pos.ne' hm0, Finsupp.add_apply]
    have hq_dvd_m : x.1 ∣ m :=
      (hq.dvd_iff_one_le_factorization hm0).mpr (by omega)
    rcases hq_dvd_m with ⟨t, rfl⟩
    have hdiv_eq : (p + 1) / x.1 = d * t := by
      have : p + 1 = x.1 * (d * t) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hq.pos]
    have hu_q : u ^ ((p + 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hα_q : α ^ ((p + 1) / x.1) = 1 := congrArg Units.val hu_q
    exact hne1 hα_q
  have hF_le_d : prodQFacs facs ≤ d := Nat.le_of_dvd hd_pos hF_dvd_d
  have hFm1_le_r : prodQFacs facs - 1 ≤ r := by omega
  nlinarith

private def sq1 (m x : ℕ) : ℕ := (x * x) % m
private def sq4 (m x : ℕ) : ℕ := sq1 m (sq1 m (sq1 m (sq1 m x)))
private def sq8 (m x : ℕ) : ℕ := sq4 m (sq4 m x)
private def sq16 (m x : ℕ) : ℕ := sq8 m (sq8 m x)

private lemma sq1_eq (m x : ℕ) : sq1 m x = x ^ 2 % m := by simp only [sq1, sq]
private lemma sq4_eq (m x : ℕ) : sq4 m x = x ^ (2 ^ 4) % m := by
  simp only [sq4, sq1_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl
private lemma sq8_eq (m x : ℕ) : sq8 m x = x ^ (2 ^ 8) % m := by
  simp only [sq8, sq4_eq]; rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]; rfl
private lemma sq16_eq (m x : ℕ) : sq16 m x = x ^ (2 ^ 16) % m := by
  simp only [sq16, sq8_eq]; rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]; rfl

private def powMod16 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, c =>
    if c == 0 then 1 % m
    else
      let h := powMod16 a m k (c / 2)
      let s := (h * h) % m
      if c % 2 == 1 then (s * a) % m else s

private lemma powMod16_eq (a m : ℕ) :
    ∀ k c, c < 2 ^ k → powMod16 a m k c = a ^ c % m := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [powMod16]
  | succ k ih =>
    intro c hc
    simp only [powMod16]
    by_cases h0 : c = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hdiv : c / 2 < 2 ^ k := by rw [pow_succ'] at hc; omega
      rw [ih (c / 2) hdiv]
      by_cases hodd : c % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) + 1 := by omega
        calc ((a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m * a) % m
            = ((a ^ (c / 2) * a ^ (c / 2)) * a) % m := by simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by congr 1; conv_rhs => rw [heq, pow_succ, two_mul, pow_add]
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) := by omega
        calc (a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m
            = (a ^ (c / 2) * a ^ (c / 2)) % m := by simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by congr 1; conv_rhs => rw [heq, two_mul, pow_add]

private def checkPChainAux (a m eTarget vTarget : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | eAcc, vPrev, [] => eAcc == eTarget && vPrev == vTarget
  | eAcc, vPrev, (c, vNext) :: rest =>
    if c < 65536 && (sq16 m vPrev * powMod16 a m 16 c) % m == vNext then
      checkPChainAux a m eTarget vTarget (eAcc * 65536 + c) vNext rest
    else false

private lemma checkPChainAux_sound (a m eTarget vTarget : ℕ) :
    ∀ steps eAcc vPrev,
      vPrev = a ^ eAcc % m →
      checkPChainAux a m eTarget vTarget eAcc vPrev steps = true →
      a ^ eTarget % m = vTarget := by
  intro steps
  induction steps with
  | nil =>
    intro eAcc vPrev hv h
    simp only [checkPChainAux, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2, hv]
  | cons hd tl ih =>
    rcases hd with ⟨c, vNext⟩
    intro eAcc vPrev hv h
    simp only [checkPChainAux] at h
    split_ifs at h with hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
    have hvnext : vNext = a ^ (eAcc * 65536 + c) % m := by
      rw [← hstep.2, sq16_eq, powMod16_eq a m 16 c (by omega), hv]
      have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
      calc ((a ^ eAcc % m) ^ (2 ^ 16) % m * (a ^ c % m)) % m
          = ((a ^ eAcc) ^ (2 ^ 16) * a ^ c) % m := by simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
        _ = a ^ (eAcc * 65536 + c) % m := by rw [← pow_mul, h16, ← pow_add]
    exact ih (eAcc * 65536 + c) vNext hvnext h

private def checkPock6 (m n a w0 u2 u3 : ℕ) (steps : List (ℕ × ℕ)) : Bool :=
  let F := 6 ^ n
  let v2 := (w0 * w0 % m * w0) % m
  let v3 := (w0 * w0) % m
  2 < m && 1 ≤ n && (m - 1) % F == 0 && m < F * F &&
  checkPChainAux a m ((m - 1) / 6) w0 0 (1 % m) steps &&
  (v2 * v2) % m == 1 &&
  1 ≤ v2 && (u2 * (v2 - 1)) % m == 1 &&
  1 ≤ v3 && (u3 * (v3 - 1)) % m == 1

private lemma checkPock6_sound {m n a w0 u2 u3 : ℕ} {steps : List (ℕ × ℕ)}
    (h : checkPock6 m n a w0 u2 u3 steps = true) : m.Prime := by
  simp only [checkPock6, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm2, hn1⟩, hFdvd⟩, hFsq⟩, hch⟩, hv6⟩, hv2_1⟩, hu2⟩, hv3_1⟩, hu3⟩
  have hw0 : a ^ ((m - 1) / 6) % m = w0 := checkPChainAux_sound a m ((m - 1) / 6) w0 steps 0 (1 % m) (by simp) hch
  have h6dvd : 6 ∣ m - 1 := dvd_trans (dvd_pow_self 6 (by omega : n ≠ 0)) (Nat.dvd_of_mod_eq_zero hFdvd)
  have hdiv6 : (m - 1) / 6 * 6 = m - 1 := Nat.div_mul_cancel h6dvd
  have hdiv2 : (m - 1) / 6 * 3 = (m - 1) / 2 := by omega
  have hdiv3 : (m - 1) / 6 * 2 = (m - 1) / 3 := by omega
  have hv2_eq : a ^ ((m - 1) / 2) % m = (w0 * w0 % m * w0) % m := by
    rw [← hdiv2, pow_mul, Nat.pow_mod, hw0]
    simp only [pow_succ, pow_zero, one_mul, Nat.mul_mod, Nat.mod_mod]
  have hv3_eq : a ^ ((m - 1) / 3) % m = (w0 * w0) % m := by
    rw [← hdiv3, pow_mul, Nat.pow_mod, hw0, sq]
  have hpow1 : a ^ (m - 1) % m = 1 := by
    rw [← hdiv6, pow_mul, Nat.pow_mod, hw0]
    have h6 : w0 ^ 6 % m = (((w0 * w0 % m * w0) % m) * ((w0 * w0 % m * w0) % m)) % m := by
      have h3 : w0 ^ 3 % m = (w0 * w0 % m * w0) % m := by
        simp only [pow_succ, pow_zero, one_mul, Nat.mul_mod, Nat.mod_mod]
      have h23 : w0 ^ 6 % m = ((w0 ^ 3 % m) * (w0 ^ 3 % m)) % m := by
        rw [← Nat.mul_mod]; congr 1; ring
      rw [h23, h3]
    rw [h6, hv6]
  by_contra hcomp
  have hm1 : m ≠ 1 := by omega
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime hm1
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hrsq : r ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
  have _ : Fact r.Prime := ⟨hr⟩
  have ha_pow : (a : ZMod r) ^ (m - 1) = 1 := by
    rw [← Nat.cast_pow]
    have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
    rw [h1, ZMod.natCast_eq_natCast_iff']
    rw [← Nat.mod_mod_of_dvd _ hrm, hpow1]
  let d := orderOf (a : ZMod r)
  have hd_dvd : d ∣ m - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hd_dvd; have := zero_dvd_iff.mp hd_dvd; omega)
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : m - 1 ≠ 0)] at ha_pow; exact zero_ne_one ha_pow
  have hd_lt_r : d < r := lt_of_le_of_lt
    (Nat.le_of_dvd (by have := hr.two_le; omega) (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)))
    (by have := hr.two_le; omega)
  have hq_pow : ∀ q uq : ℕ, q.Prime → q ^ n ∣ m - 1 →
      1 ≤ a ^ ((m - 1) / q) % m → (uq * (a ^ ((m - 1) / q) % m - 1)) % m = 1 →
      q ^ n ∣ d := by
    intro q uq hq hqdvd hv1 hbez
    by_contra hndvd
    have hlt_fac : d.factorization q < n := by
      by_contra! hge; exact hndvd ((hq.pow_dvd_iff_le_factorization hd_pos.ne').mpr hge)
    have hge_fac : n ≤ (m - 1).factorization q :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp hqdvd
    rcases hd_dvd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
    have hfac_add : (m - 1).factorization q = d.factorization q + k.factorization q := by
      rw [hk, Nat.factorization_mul hd_pos.ne' hk0, Finsupp.add_apply]
    rcases (hq.dvd_iff_one_le_factorization hk0).mpr (by omega) with ⟨t, rfl⟩
    have hdiv_eq : (m - 1) / q = d * t := by
      have : m - 1 = q * (d * t) := by rw [hk]; ring
      rw [this, Nat.mul_div_cancel_left _ hq.pos]
    have hpow_q : (a : ZMod r) ^ ((m - 1) / q) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod_r : a ^ ((m - 1) / q) % r = 1 % r := by
      rw [← Nat.cast_pow] at hpow_q
      have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
      rw [h1, ZMod.natCast_eq_natCast_iff'] at hpow_q; exact hpow_q
    have hmod_v : (a ^ ((m - 1) / q) % m) % r = 1 := by
      rw [Nat.mod_mod_of_dvd _ hrm, hmod_r, Nat.mod_eq_of_lt hr.one_lt]
    have hr_v1 : r ∣ a ^ ((m - 1) / q) % m - 1 := ⟨(a ^ ((m - 1) / q) % m) / r, by
      have := Nat.div_add_mod (a ^ ((m - 1) / q) % m) r; omega⟩
    have hsplit : uq * (a ^ ((m - 1) / q) % m - 1) =
        m * (uq * (a ^ ((m - 1) / q) % m - 1) / m) + 1 := by
      have := Nat.div_add_mod (uq * (a ^ ((m - 1) / q) % m - 1)) m; omega
    have hr_1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hrm _)).mp
      (hsplit ▸ dvd_mul_of_dvd_right hr_v1 uq)
    exact hr.not_dvd_one hr_1
  have h2dvd : 2 ^ n ∣ m - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) n) (Nat.dvd_of_mod_eq_zero hFdvd)
  have h3dvd : 3 ^ n ∣ m - 1 := dvd_trans (pow_dvd_pow_of_dvd (by decide : 3 ∣ 6) n) (Nat.dvd_of_mod_eq_zero hFdvd)
  have h2d : 2 ^ n ∣ d := hq_pow 2 u2 (by decide) h2dvd (hv2_eq.symm ▸ hv2_1) (hv2_eq.symm ▸ hu2)
  have h3d : 3 ^ n ∣ d := hq_pow 3 u3 (by decide) h3dvd (hv3_eq.symm ▸ hv3_1) (hv3_eq.symm ▸ hu3)
  have h6d : 6 ^ n ∣ d := by
    have hcop : Nat.Coprime (2 ^ n) (3 ^ n) := (by decide : Nat.Coprime 2 3).pow n n
    have h6eq : 2 ^ n * 3 ^ n = 6 ^ n := by rw [← mul_pow]; rfl
    rw [← h6eq]
    exact hcop.mul_dvd_of_dvd_of_dvd h2d h3d
  have h6_le_d : 6 ^ n ≤ d := Nat.le_of_dvd hd_pos h6d
  have h6_lt_r : 6 ^ n < r := lt_of_le_of_lt h6_le_d hd_lt_r
  have hsq_lt : 6 ^ n * 6 ^ n < r * r := Nat.mul_lt_mul'' h6_lt_r h6_lt_r
  nlinarith

private theorem mor_1_ok : checkMorrison 11 3 7 72 [(2,72)] [(2,1,5),(3,1,2)] = true := by rfl
private theorem pock_1_ok : checkPock6 13 1 2 4 6 7 [(2,4)] = true := by rfl
private theorem case_1 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 1 - 1) ∧ Nat.Prime (p * 6 ^ 1 + 1) := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hm : 2 * 6 ^ 1 - 1 = 11 := by rfl
    rw [hm]; exact checkMorrison_sound mor_1_ok
  · have hp : 2 * 6 ^ 1 + 1 = 13 := by rfl
    rw [hp]; exact checkPock6_sound pock_1_ok

private theorem mor_2_ok : checkMorrison 71 13 41 1598 [(12,1598)] [(2,2,35),(3,2,42)] = true := by rfl
private theorem pock_2_ok : checkPock6 73 2 5 9 36 21 [(12,9)] = true := by rfl
private theorem case_2 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 2 - 1) ∧ Nat.Prime (p * 6 ^ 2 + 1) := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hm : 2 * 6 ^ 2 - 1 = 71 := by rfl
    rw [hm]; exact checkMorrison_sound mor_2_ok
  · have hp : 2 * 6 ^ 2 + 1 = 73 := by rfl
    rw [hp]; exact checkPock6_sound pock_2_ok

private theorem mor_3_ok : checkMorrison 431 6 234 18318 [(72,18318)] [(2,3,215),(3,3,195)] = true := by rfl
private theorem pock_3_ok : checkPock6 433 3 5 199 216 222 [(72,199)] = true := by rfl
private theorem case_3 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 3 - 1) ∧ Nat.Prime (p * 6 ^ 3 + 1) := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hm : 2 * 6 ^ 3 - 1 = 431 := by rfl
    rw [hm]; exact checkMorrison_sound mor_3_ok
  · have hp : 2 * 6 ^ 3 + 1 = 433 := by rfl
    rw [hp]; exact checkPock6_sound pock_3_ok

private theorem mor_4_ok : checkMorrison 2591 6 2517 5885457 [(432,5885457)] [(2,4,1295),(3,4,251)] = true := by rfl
private theorem pock_4_ok : checkPock6 2593 4 7 1138 1296 1349 [(432,1138)] = true := by rfl
private theorem case_4 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 4 - 1) ∧ Nat.Prime (p * 6 ^ 4 + 1) := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · have hm : 2 * 6 ^ 4 - 1 = 2591 := by rfl
    rw [hm]; exact checkMorrison_sound mor_4_ok
  · have hp : 2 * 6 ^ 4 + 1 = 2593 := by rfl
    rw [hp]; exact checkPock6_sound pock_4_ok

private theorem mor_5_ok : checkMorrison 365471 6 355029 45462582310 [(60912,45462582310)] [(2,5,182735),(3,5,286130)] = true := by rfl
private theorem pock_5_ok : checkPock6 365473 5 5 80241 182736 95077 [(60912,80241)] = true := by rfl
private theorem case_5 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 5 - 1) ∧ Nat.Prime (p * 6 ^ 5 + 1) := by
  refine ⟨47, by norm_num, ?_, ?_⟩
  · have hm : 47 * 6 ^ 5 - 1 = 365471 := by rfl
    rw [hm]; exact checkMorrison_sound mor_5_ok
  · have hp : 47 * 6 ^ 5 + 1 = 365473 := by rfl
    rw [hp]; exact checkPock6_sound pock_5_ok

private theorem mor_6_ok : checkMorrison 139967 4 65318 19497892985 [(23328,19497892985)] [(2,6,69983),(3,6,13280)] = true := by rfl
private theorem pock_6_ok : checkPock6 139969 6 13 69661 69984 70092 [(23328,69661)] = true := by rfl
private theorem case_6 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 6 - 1) ∧ Nat.Prime (p * 6 ^ 6 + 1) := by
  refine ⟨3, by norm_num, ?_, ?_⟩
  · have hm : 3 * 6 ^ 6 - 1 = 139967 := by rfl
    rw [hm]; exact checkMorrison_sound mor_6_ok
  · have hp : 3 * 6 ^ 6 + 1 = 139969 := by rfl
    rw [hp]; exact checkPock6_sound pock_6_ok

private theorem mor_7_ok : checkMorrison 14836607 4 6923750 2338301191325 [(37,75653436706823),(47936,2338301191325)] [(2,7,7418303),(3,7,11684547)] = true := by rfl
private theorem pock_7_ok : checkPock6 14836609 7 11 13678386 7418304 386074 [(37,10280784),(47936,13678386)] = true := by rfl
private theorem case_7 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 7 - 1) ∧ Nat.Prime (p * 6 ^ 7 + 1) := by
  refine ⟨53, by norm_num, ?_, ?_⟩
  · have hm : 53 * 6 ^ 7 - 1 = 14836607 := by rfl
    rw [hm]; exact checkMorrison_sound mor_7_ok
  · have hp : 53 * 6 ^ 7 + 1 = 14836609 := by rfl
    rw [hp]; exact checkPock6_sound pock_7_ok

private theorem mor_8_ok : checkMorrison 1137100031 6 617282874 261488498192036583 [(2891,155771851757438519),(52096,261488498192036583)] [(2,8,568550015),(3,8,639493650)] = true := by rfl
private theorem pock_8_ok : checkPock6 1137100033 8 5 365319192 568550016 257260280 [(2891,325185409),(52096,365319192)] = true := by rfl
private theorem case_8 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 8 - 1) ∧ Nat.Prime (p * 6 ^ 8 + 1) := by
  refine ⟨677, by norm_num, ?_, ?_⟩
  · have hm : 677 * 6 ^ 8 - 1 = 1137100031 := by rfl
    rw [hm]; exact checkMorrison_sound mor_8_ok
  · have hp : 677 * 6 ^ 8 + 1 = 1137100033 := by rfl
    rw [hp]; exact checkPock6_sound pock_8_ok

private theorem mor_9_ok : checkMorrison 8293943807 4 3870507110 6754696814695452077 [(21092,62033130115525423654),(38656,6754696814695452077)] [(2,9,4146971903),(3,9,299624834)] = true := by rfl
private theorem pock_9_ok : checkPock6 8293943809 9 13 6540032630 4146971904 6113932932 [(21092,7378934799),(38656,6540032630)] = true := by rfl
private theorem case_9 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 9 - 1) ∧ Nat.Prime (p * 6 ^ 9 + 1) := by
  refine ⟨823, by norm_num, ?_, ?_⟩
  · have hm : 823 * 6 ^ 9 - 1 = 8293943807 := by rfl
    rw [hm]; exact checkMorrison_sound mor_9_ok
  · have hp : 823 * 6 ^ 9 + 1 = 8293943809 := by rfl
    rw [hp]; exact checkPock6_sound pock_9_ok

private theorem mor_10_ok : checkMorrison 13725821951 6 9411992195 12507354197532987742 [(34906,96045419525950849708),(37376,12507354197532987742)] [(2,10,6862910975),(3,10,7804037407)] = true := by rfl
private theorem pock_10_ok : checkPock6 13725821953 10 5 5453050846 6862910976 7332864353 [(34906,13303343483),(37376,5453050846)] = true := by rfl
private theorem case_10 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 10 - 1) ∧ Nat.Prime (p * 6 ^ 10 + 1) := by
  refine ⟨227, by norm_num, ?_, ?_⟩
  · have hm : 227 * 6 ^ 10 - 1 = 13725821951 := by rfl
    rw [hm]; exact checkMorrison_sound mor_10_ok
  · have hp : 227 * 6 ^ 10 + 1 = 13725821953 := by rfl
    rw [hp]; exact checkPock6_sound pock_10_ok

private theorem mor_11_ok : checkMorrison 691853985791 10 69884240989 161434381405060801843719 [(26,119853912373481946735165),(55539,119957919615642391449365),(44032,161434381405060801843719)] [(2,11,345926992895),(3,11,333088850799)] = true := by rfl
private theorem pock_11_ok : checkPock6 691853985793 11 7 681405730098 345926992896 3482751898 [(26,147372261171),(55539,331710904331),(44032,681405730098)] = true := by rfl
private theorem case_11 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 11 - 1) ∧ Nat.Prime (p * 6 ^ 11 + 1) := by
  refine ⟨1907, by norm_num, ?_, ?_⟩
  · have hm : 1907 * 6 ^ 11 - 1 = 691853985791 := by rfl
    rw [hm]; exact checkMorrison_sound mor_11_ok
  · have hp : 1907 * 6 ^ 11 + 1 = 691853985793 := by rfl
    rw [hp]; exact checkPock6_sound pock_11_ok

private theorem mor_12_ok : checkMorrison 2400990916607 4 1120462427750 695932858156635585858563 [(93,5428126740699406753121421),(11187,2663885078410811739315378),(43008,695932858156635585858563)] [(2,12,1200495458303),(3,12,1405925761081)] = true := by rfl
private theorem pock_12_ok : checkPock6 2400990916609 12 14 1773651014773 1200495458304 1009443606148 [(93,641345307129),(11187,972881394934),(43008,1773651014773)] = true := by rfl
private theorem case_12 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 12 - 1) ∧ Nat.Prime (p * 6 ^ 12 + 1) := by
  refine ⟨1103, by norm_num, ?_, ?_⟩
  · have hm : 1103 * 6 ^ 12 - 1 = 2400990916607 := by rfl
    rw [hm]; exact checkMorrison_sound mor_12_ok
  · have hp : 1103 * 6 ^ 12 + 1 = 2400990916609 := by rfl
    rw [hp]; exact checkPock6_sound pock_12_ok

private theorem mor_13_ok : checkMorrison 222031798271 22 161811993771 17073378425719406698974 [(8,21372196006198826358479),(40368,46660782190492716932346),(4096,17073378425719406698974)] [(2,13,111015899135),(3,13,214037131672)] = true := by rfl
private theorem pock_13_ok : checkPock6 222031798273 13 5 117096515206 111015899136 108989027113 [(8,390625),(40368,109690074544),(4096,117096515206)] = true := by rfl
private theorem case_13 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 13 - 1) ∧ Nat.Prime (p * 6 ^ 13 + 1) := by
  refine ⟨17, by norm_num, ?_, ?_⟩
  · have hm : 17 * 6 ^ 13 - 1 = 222031798271 := by rfl
    rw [hm]; exact checkMorrison_sound mor_13_ok
  · have hp : 17 * 6 ^ 13 + 1 = 222031798273 := by rfl
    rw [hp]; exact checkPock6_sound pock_13_ok

private theorem mor_14_ok : checkMorrison 12773358747647 13 7375094038820 97408896961438350321546549 [(495,112738951807940592894795270),(44011,76136098607280267587955756),(8192,97408896961438350321546549)] [(2,14,6386679373823),(3,14,3418993921498)] = true := by rfl
private theorem pock_14_ok : checkPock6 12773358747649 14 13 2625778411659 6386679373824 3382526778663 [(495,7567179407212),(44011,5611349754683),(8192,2625778411659)] = true := by rfl
private theorem case_14 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 14 - 1) ∧ Nat.Prime (p * 6 ^ 14 + 1) := by
  refine ⟨163, by norm_num, ?_, ?_⟩
  · have hm : 163 * 6 ^ 14 - 1 = 12773358747647 := by rfl
    rw [hm]; exact checkMorrison_sound mor_14_ok
  · have hp : 163 * 6 ^ 14 + 1 = 12773358747649 := by rfl
    rw [hp]; exact checkPock6_sound pock_14_ok

private theorem mor_15_ok : checkMorrison 1266208163463167 4 590897142949478 1444676188776224151374263103771 [(49135,1506191983000384438091585078660),(22519,985248960118389874382826049328),(16384,1444676188776224151374263103771)] [(2,15,633104081731583),(3,15,1239018528658953)] = true := by rfl
private theorem pock_15_ok : checkPock6 1266208163463169 15 17 1079452393031757 633104081731584 62251923477137 [(49135,144178985240583),(22519,1092327026725644),(16384,1079452393031757)] = true := by rfl
private theorem case_15 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 15 - 1) ∧ Nat.Prime (p * 6 ^ 15 + 1) := by
  refine ⟨2693, by norm_num, ?_, ?_⟩
  · have hm : 2693 * 6 ^ 15 - 1 = 1266208163463167 := by rfl
    rw [hm]; exact checkMorrison_sound mor_15_ok
  · have hp : 2693 * 6 ^ 15 + 1 = 1266208163463169 := by rfl
    rw [hp]; exact checkPock6_sound pock_15_ok

private theorem mor_16_ok : checkMorrison 3422006317744127 4 1596936281613926 9854868002634797425328001062845 [(2,27376050541953047),(1719,9930432970630627555728084793040),(21119,10138211230525407431488608045398),(32768,9854868002634797425328001062845)] [(2,16,1711003158872063),(3,16,577089234066099)] = true := by rfl
private theorem pock_16_ok : checkPock6 3422006317744129 16 7 1412386792359930 1711003158872064 669873175128066 [(2,49),(1719,1430558618116714),(21119,988729048158640),(32768,1412386792359930)] = true := by rfl
private theorem case_16 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 16 - 1) ∧ Nat.Prime (p * 6 ^ 16 + 1) := by
  refine ⟨1213, by norm_num, ?_, ?_⟩
  · have hm : 1213 * 6 ^ 16 - 1 = 3422006317744127 := by rfl
    rw [hm]; exact checkMorrison_sound mor_16_ok
  · have hp : 1213 * 6 ^ 16 + 1 = 3422006317744129 := by rfl
    rw [hp]; exact checkPock6_sound pock_16_ok

private theorem mor_17_ok : checkMorrison 4688684666191871 6 3215098056817283 21573738351072659042693176548221 [(2,56264215994302523),(50872,14467029359521704624357381528085),(59733,3750235209776281690416056398602),(0,21573738351072659042693176548221)] [(2,17,2344342333095935),(3,17,2518105846317723)] = true := by rfl
private theorem pock_17_ok : checkPock6 4688684666191873 17 10 1517050816144319 2344342333095936 4183001060810433 [(2,100),(50872,2552027347908288),(59733,4542305688891653),(0,1517050816144319)] = true := by rfl
private theorem case_17 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 17 - 1) ∧ Nat.Prime (p * 6 ^ 17 + 1) := by
  refine ⟨277, by norm_num, ?_, ?_⟩
  · have hm : 277 * 6 ^ 17 - 1 = 4688684666191871 := by rfl
    rw [hm]; exact checkMorrison_sound mor_17_ok
  · have hp : 277 * 6 ^ 17 + 1 = 4688684666191873 := by rfl
    rw [hp]; exact checkPock6_sound pock_17_ok

private theorem mor_18_ok : checkMorrison 281016400101507071 6 272987360098606869 34921959971442091098157447900257583 [(166,61280041344960527431992288396488523),(25895,6621404936577738608598462656657539),(36186,63780476944239644670446574877916002),(0,34921959971442091098157447900257583)] [(2,18,140508200050753535),(3,18,8396978264363474)] = true := by rfl
private theorem pock_18_ok : checkPock6 281016400101507073 18 5 240343138626680964 140508200050753536 13557753824942036 [(166,251168745629051352),(25895,55644329592671729),(36186,213488366112224103),(0,240343138626680964)] = true := by rfl
private theorem case_18 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 18 - 1) ∧ Nat.Prime (p * 6 ^ 18 + 1) := by
  refine ⟨2767, by norm_num, ?_, ?_⟩
  · have hm : 2767 * 6 ^ 18 - 1 = 281016400101507071 := by rfl
    rw [hm]; exact checkMorrison_sound mor_18_ok
  · have hp : 2767 * 6 ^ 18 + 1 = 281016400101507073 := by rfl
    rw [hp]; exact checkPock6_sound pock_18_ok

private theorem mor_19_ok : checkMorrison 540502089389309951 6 525059172549615381 13474108754464432099481267249360273 [(320,47950795581858724159039521594575891),(2721,203352362236000993196653247121099148),(36796,264604036743853993479770819833901523),(0,13474108754464432099481267249360273)] [(2,19,270251044694654975),(3,19,97824065147566359)] = true := by rfl
private theorem pock_19_ok : checkPock6 540502089389309953 19 5 68581900267054119 270251044694654976 157306729707418611 [(320,420045099037378985),(2721,264519950189649420),(36796,300631923958727307),(0,68581900267054119)] = true := by rfl
private theorem case_19 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 19 - 1) ∧ Nat.Prime (p * 6 ^ 19 + 1) := by
  refine ⟨887, by norm_num, ?_, ?_⟩
  · have hm : 887 * 6 ^ 19 - 1 = 540502089389309951 := by rfl
    rw [hm]; exact checkMorrison_sound mor_19_ok
  · have hp : 887 * 6 ^ 19 + 1 = 540502089389309953 := by rfl
    rw [hp]; exact checkPock6_sound pock_19_ok

private theorem mor_20_ok : checkMorrison 30539891449846038527 13 17633151610923010340 491550516665708874649202696596629686725 [(18083,486428344152647708787514870910310928767),(16275,216087054618593885164655309045350041200),(58840,497041971126294330080859016941149050177),(0,491550516665708874649202696596629686725)] [(2,20,15269945724923019263),(3,20,28886666829419285481)] = true := by rfl
private theorem pock_20_ok : checkPock6 30539891449846038529 20 14 587561435139800466 15269945724923019264 9984110004902079354 [(18083,4958938259425535484),(16275,26266870502564801831),(58840,13700761272378736810),(0,587561435139800466)] = true := by rfl
private theorem case_20 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 20 - 1) ∧ Nat.Prime (p * 6 ^ 20 + 1) := by
  refine ⟨8353, by norm_num, ?_, ?_⟩
  · have hm : 8353 * 6 ^ 20 - 1 = 30539891449846038527 := by rfl
    rw [hm]; exact checkMorrison_sound mor_20_ok
  · have hp : 8353 * 6 ^ 20 + 1 = 30539891449846038529 := by rfl
    rw [hp]; exact checkPock6_sound pock_20_ok

private theorem mor_21_ok : checkMorrison 22222130998702768127 10 10325434605457851857 261832204186718315662562505372107566048 [(13158,171621775913217658357511232654026194022),(9489,481696239331566998238577369525664352361),(19536,374984411015326188632684186282276284312),(0,261832204186718315662562505372107566048)] [(2,21,11111065499351384063),(3,21,259492485170437946)] = true := by rfl
private theorem pock_21_ok : checkPock6 22222130998702768129 21 7 20278087770793977067 11111065499351384064 8055391408870519730 [(13158,6870000249091078836),(9489,20064992051938935182),(19536,2762253709304848257),(0,20278087770793977067)] = true := by rfl
private theorem case_21 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 21 - 1) ∧ Nat.Prime (p * 6 ^ 21 + 1) := by
  refine ⟨1013, by norm_num, ?_, ?_⟩
  · have hm : 1013 * 6 ^ 21 - 1 = 22222130998702768127 := by rfl
    rw [hm]; exact checkMorrison_sound mor_21_ok
  · have hp : 1013 * 6 ^ 21 + 1 = 22222130998702768129 := by rfl
    rw [hp]; exact checkPock6_sound pock_21_ok

private theorem mor_22_ok : checkMorrison 101743577070072496127 13 44210006703067215579 8024257906028306262268782243325414133776 [(60244,7964142047662172457722451075818441467688),(19638,1813046274091136555580971010024692161861),(53216,1173098924394703662797367429946104469506),(0,8024257906028306262268782243325414133776)] [(2,22,50871788535036248063),(3,22,37070464894897622354)] = true := by rfl
private theorem pock_22_ok : checkPock6 101743577070072496129 22 11 18018684863149786012 50871788535036248064 61822823092331735415 [(60244,51483723607368673918),(19638,54577855423594811601),(53216,36035408605632106539),(0,18018684863149786012)] = true := by rfl
private theorem case_22 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 22 - 1) ∧ Nat.Prime (p * 6 ^ 22 + 1) := by
  refine ⟨773, by norm_num, ?_, ?_⟩
  · have hm : 773 * 6 ^ 22 - 1 = 101743577070072496127 := by rfl
    rw [hm]; exact checkMorrison_sound mor_22_ok
  · have hp : 773 * 6 ^ 22 + 1 = 101743577070072496129 := by rfl
    rw [hp]; exact checkPock6_sound pock_22_ok

private theorem mor_23_ok : checkMorrison 5502050464014450819071 6 2986827394750701873210 8991728249133060549924034707828412382665873 [(49,24949447478067202423576710613023905265385059),(46604,28396488175691673316654553933813409950116598),(21244,22365755511639705930655937786216094856137570),(6080,6502136439853566297511348195127221734817691),(0,8991728249133060549924034707828412382665873)] [(2,23,2751025232007225409535),(3,23,4431720814904499210848)] = true := by rfl
private theorem pock_23_ok : checkPock6 5502050464014450819073 23 5 3796499118414234639109 2751025232007225409536 2402533936538222333012 [(49,4653416928451694859350),(46604,2122641652352230027772),(21244,4480769222164094963687),(6080,3218707540717303564145),(0,3796499118414234639109)] = true := by rfl
private theorem case_23 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 23 - 1) ∧ Nat.Prime (p * 6 ^ 23 + 1) := by
  refine ⟨6967, by norm_num, ?_, ?_⟩
  · have hm : 6967 * 6 ^ 23 - 1 = 5502050464014450819071 := by rfl
    rw [hm]; exact checkMorrison_sound mor_23_ok
  · have hp : 6967 * 6 ^ 23 + 1 = 5502050464014450819073 := by rfl
    rw [hp]; exact checkPock6_sound pock_23_ok

private theorem mor_24_ok : checkMorrison 6742716644431660843007 4 3146601100734775060070 26000967543883791757946822013572976476329065 [(60,18976663297538906467165424973294417226044037),(60330,11807487871607778859555468345519078657676570),(18076,35104733376948681602899232891567870894499803),(29312,16843175361693678986479986582309923185612577),(0,26000967543883791757946822013572976476329065)] [(2,24,3371358322215830421503),(3,24,3789478845826087491624)] = true := by rfl
private theorem pock_24_ok : checkPock6 6742716644431660843009 24 7 4119430037123815655226 3371358322215830421504 874428869102615062594 [(60,6442996183965960813049),(60330,3404086920083778448875),(18076,3017821541399922263939),(29312,1021110325281183871166),(0,4119430037123815655226)] = true := by rfl
private theorem case_24 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 24 - 1) ∧ Nat.Prime (p * 6 ^ 24 + 1) := by
  refine ⟨1423, by norm_num, ?_, ?_⟩
  · have hm : 1423 * 6 ^ 24 - 1 = 6742716644431660843007 := by rfl
    rw [hm]; exact checkMorrison_sound mor_24_ok
  · have hp : 1423 * 6 ^ 24 + 1 = 6742716644431660843009 := by rfl
    rw [hp]; exact checkPock6_sound pock_24_ok

private theorem mor_25_ok : checkMorrison 73719736861607715667967 4 34402543868750267311718 5274174754108434734438295808448364779233355799 [(666,2110522922560589443999550395372547663865024109),(3876,4626635457759816823391382016408455041426752952),(60575,2913873244391176913563222591380847169790122584),(256,2265749301959726167295286627283470323885237080),(0,5274174754108434734438295808448364779233355799)] [(2,25,36859868430803857833983),(3,25,43522903272812917760440)] = true := by rfl
private theorem pock_25_ok : checkPock6 73719736861607715667969 25 14 60873798672584975803872 36859868430803857833984 4281979396340913288032 [(666,60582517935526227722128),(3876,48797338624399888254294),(60575,25085685085653038678825),(256,10776405559604307132341),(0,60873798672584975803872)] = true := by rfl
private theorem case_25 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 25 - 1) ∧ Nat.Prime (p * 6 ^ 25 + 1) := by
  refine ⟨2593, by norm_num, ?_, ?_⟩
  · have hm : 2593 * 6 ^ 25 - 1 = 73719736861607715667967 := by rfl
    rw [hm]; exact checkMorrison_sound mor_25_ok
  · have hp : 2593 * 6 ^ 25 + 1 = 73719736861607715667969 := by rfl
    rw [hp]; exact checkPock6_sound pock_25_ok

private theorem mor_26_ok : checkMorrison 1644919604835672662212607 4 767629148923313909032550 840378066877003948968443169016529997587999592882 [(14861,2502192974782571655379456295686423174497606945858),(57567,1639153345203176430394442778138575739778262973004),(28691,2552387802212985148918419188459995679415847556882),(49664,703798335804097010166206177169120568520752620374),(0,840378066877003948968443169016529997587999592882)] [(2,26,822459802417836331106303),(3,26,1296575346782496605299169)] = true := by rfl
private theorem pock_26_ok : checkPock6 1644919604835672662212609 26 7 712602630435517736440823 822459802417836331106304 1407385394690500083399001 [(14861,1031803118076691320757238),(57567,788043992109888883736735),(28691,479601443758751851447623),(49664,1371123405085397034521466),(0,712602630435517736440823)] = true := by rfl
private theorem case_26 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 26 - 1) ∧ Nat.Prime (p * 6 ^ 26 + 1) := by
  refine ⟨9643, by norm_num, ?_, ?_⟩
  · have hm : 9643 * 6 ^ 26 - 1 = 1644919604835672662212607 := by rfl
    rw [hm]; exact checkMorrison_sound mor_26_ok
  · have hp : 9643 * 6 ^ 26 + 1 = 1644919604835672662212609 := by rfl
    rw [hp]; exact checkPock6_sound pock_26_ok

private theorem mor_27_ok : checkMorrison 160687987945162672177151 21 120150790986269361696097 21357962877776754255242236638168402795849539876 [(1451,16105898395974687987220841927356476426600261912),(53666,2175046192524644451415437439201921945517918890),(8647,736513044377277697154204948138717195785370261),(37888,4666672635686115753950319518168895861071375667),(0,21357962877776754255242236638168402795849539876)] [(2,27,80343993972581336088575),(3,27,10002496759176284947952)] = true := by rfl
private theorem pock_27_ok : checkPock6 160687987945162672177153 27 5 155850604423477413978414 80343993972581336088576 1612461173895086066246 [(1451,118403241587191787276000),(53666,43019316363624558821136),(8647,90559211805846718607479),(37888,10625469750960482912342),(0,155850604423477413978414)] = true := by rfl
private theorem case_27 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 27 - 1) ∧ Nat.Prime (p * 6 ^ 27 + 1) := by
  refine ⟨157, by norm_num, ?_, ?_⟩
  · have hm : 157 * 6 ^ 27 - 1 = 160687987945162672177151 := by rfl
    rw [hm]; exact checkMorrison_sound mor_27_ok
  · have hp : 157 * 6 ^ 27 + 1 = 160687987945162672177153 := by rfl
    rw [hp]; exact checkPock6_sound pock_27_ok

private theorem mor_28_ok : checkMorrison 110616792109154721551351807 10 11173413344359062782964829 6695688388907445305239383855196675663292621755877438 [(15,175418722737320897449611596931039686635526443),(16384,380419875204691780744483762262034615710527177084376),(47141,721887532544838477373848667141737586889786064424523),(13383,3879211182125341263255080592130121421146266371286325),(30720,11120837123866784648507970565563930226476926847333434),(0,6695688388907445305239383855196675663292621755877438)] [(2,28,55308396054577360775675903),(3,28,85001429989902202977271727)] = true := by rfl
private theorem pock_28_ok : checkPock6 110616792109154721551351809 28 17 15857320298682186969220018 55308396054577360775675904 68458754639875752044494533 [(15,2862423051509815793),(16384,34401948639183374002310808),(47141,86999859106997065976210094),(13383,5262838263277962470426485),(30720,108390167058327309399533206),(0,15857320298682186969220018)] = true := by rfl
private theorem case_28 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 28 - 1) ∧ Nat.Prime (p * 6 ^ 28 + 1) := by
  refine ⟨18013, by norm_num, ?_, ?_⟩
  · have hm : 18013 * 6 ^ 28 - 1 = 110616792109154721551351807 := by rfl
    rw [hm]; exact checkMorrison_sound mor_28_ok
  · have hp : 18013 * 6 ^ 28 + 1 = 110616792109154721551351809 := by rfl
    rw [hp]; exact checkPock6_sound pock_28_ok

private theorem mor_29_ok : checkMorrison 9690406814425478854606847 4 4522189846731890132149862 73157743765762985394202461241943584055563792861870 [(1,9690406814425478854606851),(22017,46079009474956822524882552362131719442800513032495),(65,44990859192345217266005298115104583214288035852860),(51893,90529652338769911391140305594056325830847006944699),(28672,92663290013876440190135679559451983248299146641860),(0,73157743765762985394202461241943584055563792861870)] [(2,29,4845203407212739427303423),(3,29,4056472870802889324877192)] = true := by rfl
private theorem pock_29_ok : checkPock6 9690406814425478854606849 29 13 229636252630285813246304 4845203407212739427303424 9613861396882050250191414 [(1,13),(22017,1260271705178488017080101),(65,8787629325983551010033717),(51893,5580114720612982621568015),(28672,3750493965452907315746280),(0,229636252630285813246304)] = true := by rfl
private theorem case_29 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 29 - 1) ∧ Nat.Prime (p * 6 ^ 29 + 1) := by
  refine ⟨263, by norm_num, ?_, ?_⟩
  · have hm : 263 * 6 ^ 29 - 1 = 9690406814425478854606847 := by rfl
    rw [hm]; exact checkMorrison_sound mor_29_ok
  · have hp : 263 * 6 ^ 29 + 1 = 9690406814425478854606849 := by rfl
    rw [hp]; exact checkPock6_sound pock_29_ok

private theorem mor_30_ok : checkMorrison 472434966443207185831821311 12 379930217769012771822793362 86712091229238241599437448672517179625276445190114721 [(65,75861499015855302713065291135557055578084506152029079),(8618,211263420360315582986675430314594366183958448856155698),(31116,57995081986754774568891250308398179568674953786344977),(26627,152347852970924733888126469626601665985398077780436579),(24576,107332205993876303365401410553859034790990132734386177),(0,86712091229238241599437448672517179625276445190114721)] [(2,30,236217483221603592915910655),(3,30,279628230410200150583005428)] = true := by rfl
private theorem pock_30_ok : checkPock6 472434966443207185831821313 30 5 414402139267203005376338129 236217483221603592915910656 334300920020806184039708603 [(65,455026817726049898201638719),(8618,36550180707030870433374466),(31116,310746683113081151869423044),(26627,50543072645387508657120074),(24576,268028949747022631782946503),(0,414402139267203005376338129)] = true := by rfl
private theorem case_30 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 30 - 1) ∧ Nat.Prime (p * 6 ^ 30 + 1) := by
  refine ⟨2137, by norm_num, ?_, ?_⟩
  · have hm : 2137 * 6 ^ 30 - 1 = 472434966443207185831821311 := by rfl
    rw [hm]; exact checkMorrison_sound mor_30_ok
  · have hp : 2137 * 6 ^ 30 + 1 = 472434966443207185831821313 := by rfl
    rw [hp]; exact checkPock6_sound pock_30_ok

private theorem mor_31_ok : checkMorrison 3763120261486323218169987071 13 3247931178068552777587191222 2807063732060433801269153467659673171203935979239199721 [(518,4034019485302557977162998805004069875816170190637208559),(52211,6351066555687702233685948677555257975732352457235632792),(45234,4125399280918865824505826878711668377565469035198985398),(63115,5763529986087948585969891133322713006220650321330003471),(16384,11192360977043680158862523695029093776844485365792455599),(0,2807063732060433801269153467659673171203935979239199721)] [(2,31,1881560130743161609084993535),(3,31,2249744371315732197577157555)] = true := by rfl
private theorem pock_31_ok : checkPock6 3763120261486323218169987073 31 5 3067019927924890296269759918 1881560130743161609084993536 2740780285511359786080067100 [(518,2159399923715519673014746370),(52211,1345496003728381392356930366),(45234,2992366654531821324743909730),(63115,641948177225228620245067282),(16384,2116224790750871567366863073),(0,3067019927924890296269759918)] = true := by rfl
private theorem case_31 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 31 - 1) ∧ Nat.Prime (p * 6 ^ 31 + 1) := by
  refine ⟨2837, by norm_num, ?_, ?_⟩
  · have hm : 2837 * 6 ^ 31 - 1 = 3763120261486323218169987071 := by rfl
    rw [hm]; exact checkMorrison_sound mor_31_ok
  · have hp : 2837 * 6 ^ 31 + 1 = 3763120261486323218169987073 := by rfl
    rw [hp]; exact checkPock6_sound pock_31_ok

private theorem mor_32_ok : checkMorrison 851576738764264894629937151 6 827245974799571611926224661 129709467475581104229794317266368783595360538711089685 [(117,54072511942264067453915549237610548257130784412864750),(26299,370511350951019752955742874078389891874374535996344891),(16496,103446983721620839601657180381197231480892448294091805),(45052,704643087487092237805035409157923073798059910207468365),(32768,43417917631444338931410379985110382438987569738610101),(0,129709467475581104229794317266368783595360538711089685)] [(2,32,425788369382132447314968575),(3,32,272213105359399845763823222)] = true := by rfl
private theorem pock_32_ok : checkPock6 851576738764264894629937153 32 7 231488202431744721488235753 425788369382132447314968576 206696178777506724380567133 [(117,29069788296955445970460345),(26299,237774625063582196021080829),(16496,663895085961553902438811423),(45052,219931162839781644435627072),(32768,289844423701345375049244223),(0,231488202431744721488235753)] = true := by rfl
private theorem case_32 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 32 - 1) ∧ Nat.Prime (p * 6 ^ 32 + 1) := by
  refine ⟨107, by norm_num, ?_, ?_⟩
  · have hm : 107 * 6 ^ 32 - 1 = 851576738764264894629937151 := by rfl
    rw [hm]; exact checkMorrison_sound mor_32_ok
  · have hp : 107 * 6 ^ 32 + 1 = 851576738764264894629937153 := by rfl
    rw [hp]; exact checkPock6_sound pock_32_ok

private theorem mor_33_ok : checkMorrison 165556068409105031197121052671 6 89873294279228445507008571450 24857967557139294924224198835116475812310377990703069614717 [(22824,16732008205766129550765650430947903105852109873317110824909),(8411,11884022198383079554697438903872612137363305966610725939915),(20376,10544545538348570119567622156651471675081719288485532516945),(32011,10234511241131176032478418661879820766684163906855693142532),(0,13896184805020991890597286536076919871884588409065727047617),(0,24857967557139294924224198835116475812310377990703069614717)] [(2,33,82778034204552515598560526335),(3,33,1618060007132010516917542559)] = true := by rfl
private theorem pock_33_ok : checkPock6 165556068409105031197121052673 33 7 129570652041911790922625394335 82778034204552515598560526336 122365851061801100889579254561 [(22824,43933281556992168891532239550),(8411,25894472936821764326305723417),(20376,160642345725157809930269864208),(32011,77668142371743363600520182769),(0,18103832288092235916474598252),(0,129570652041911790922625394335)] = true := by rfl
private theorem case_33 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 33 - 1) ∧ Nat.Prime (p * 6 ^ 33 + 1) := by
  refine ⟨3467, by norm_num, ?_, ?_⟩
  · have hm : 3467 * 6 ^ 33 - 1 = 165556068409105031197121052671 := by rfl
    rw [hm]; exact checkMorrison_sound mor_33_ok
  · have hp : 3467 * 6 ^ 33 + 1 = 165556068409105031197121052673 := by rfl
    rw [hp]; exact checkPock6_sound pock_33_ok

private theorem mor_34_ok : checkMorrison 612275716510396512838040420351 10 117507460744419532766896646330 137223410583912674139595354645775011521715256336262484343945 [(1,612275716510396512838040420361),(18874,364655501095567770078821279031804141859513295768593625637911),(28423,242845305590659207775845035425721984978299324091035934393493),(22222,139120751207543291193459448831579858985633034816862243536172),(37142,251617351008544488245340945726396716078849715677821595283633),(0,77967533757274482680039463504187066244051476953657761580321),(0,137223410583912674139595354645775011521715256336262484343945)] [(2,34,306137858255198256419020210175),(3,34,417631949815924976191852197491)] = true := by rfl
private theorem pock_34_ok : checkPock6 612275716510396512838040420353 34 10 34655243854975757010280804298 306137858255198256419020210176 600723968558737927167946818920 [(1,10),(18874,120893624253056761667356646207),(28423,300555419779552621543569735200),(22222,283195310921129275748425765263),(37142,279671496606803691634131908551),(0,481201485983549782311448185825),(0,34655243854975757010280804298)] = true := by rfl
private theorem case_34 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 34 - 1) ∧ Nat.Prime (p * 6 ^ 34 + 1) := by
  refine ⟨2137, by norm_num, ?_, ?_⟩
  · have hm : 2137 * 6 ^ 34 - 1 = 612275716510396512838040420351 := by rfl
    rw [hm]; exact checkMorrison_sound mor_34_ok
  · have hp : 2137 * 6 ^ 34 + 1 = 612275716510396512838040420353 := by rfl
    rw [hp]; exact checkPock6_sound pock_34_ok

private theorem mor_35_ok : checkMorrison 29224203595723184047487188991 10 5608685538573136332346026170 202864967602346930878672833247397224609601291368242401150 [(4028,424996695503475508408157896223887701313021153521900535922),(62200,567599485334648973258712945884366850212307218209783748205),(36941,296314593269599133129690717626207954471258551918869844532),(27748,788055136831049680330891773210301829970677447644938009767),(0,499682735173766689605892921096223933414069956396809855232),(0,202864967602346930878672833247397224609601291368242401150)] [(2,35,14612101797861592023743594495),(3,35,18873215840443930701349977304)] = true := by rfl
private theorem pock_35_ok : checkPock6 29224203595723184047487188993 35 7 26626953429773591066455889881 14612101797861592023743594496 10607151253890925676172829368 [(4028,1356246235033728997233926058),(62200,14707466332069787688130437007),(36941,11376757901004267948936970941),(27748,15238152966438238941768660289),(0,16666375160905091254021670270),(0,26626953429773591066455889881)] = true := by rfl
private theorem case_35 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 35 - 1) ∧ Nat.Prime (p * 6 ^ 35 + 1) := by
  refine ⟨17, by norm_num, ?_, ?_⟩
  · have hm : 17 * 6 ^ 35 - 1 = 29224203595723184047487188991 := by rfl
    rw [hm]; exact checkMorrison_sound mor_35_ok
  · have hp : 17 * 6 ^ 35 + 1 = 29224203595723184047487188993 := by rfl
    rw [hp]; exact checkPock6_sound pock_35_ok

private theorem mor_36_ok : checkMorrison 28643157665408217211719502528511 6 15549142732650175057790587086906 44968271526665441736556153044202441754203874859608841441695945 [(60,784130513365925598083896434547238252194185978051849768335135842),(16684,476201412475629663848272661290036685430537839134566773409035044),(7680,626275859238076502144169491893016051667219889094507545865084692),(228,283828317254768722129242285484054382627733916137797540253249525),(33560,722124343377693302687418953369573015249271168451294357380350811),(0,482600876242156231840990660005304212496075845434647275196066685),(0,44968271526665441736556153044202441754203874859608841441695945)] [(2,36,14321578832704108605859751264255),(3,36,22212946619666047410411099445750)] = true := by rfl
private theorem pock_36_ok : checkPock6 28643157665408217211719502528513 36 5 27003787352596181358690248905236 14321578832704108605859751264256 546456770937345284343084541092 [(60,162631989270469373988960988226),(16684,22100596416776263058179057958887),(7680,28272907693666849309789926613192),(228,16477980479136229875036330101346),(33560,18734877301591094616078382151959),(0,1981224455742638540906431225216),(0,27003787352596181358690248905236)] = true := by rfl
private theorem case_36 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 36 - 1) ∧ Nat.Prime (p * 6 ^ 36 + 1) := by
  refine ⟨2777, by norm_num, ?_, ?_⟩
  · have hm : 2777 * 6 ^ 36 - 1 = 28643157665408217211719502528511 := by rfl
    rw [hm]; exact checkMorrison_sound mor_36_ok
  · have hp : 2777 * 6 ^ 36 + 1 = 28643157665408217211719502528513 := by rfl
    rw [hp]; exact checkPock6_sound pock_36_ok

private theorem mor_37_ok : checkMorrison 89921155393240488891527051870207 12 64139565385388320747802512522805 6409512954730909884078821352476335762583091929522897217376570963 [(189,2370896290430286748962009894239503987251295899406873434716801964),(10535,5854809609660222845401694200950472881092956844684311165242153801),(26210,6624632745027180424761930224568671868198658856387985471616459752),(42583,3806041160257564386193475950409858807695969236678316912117721727),(976,3730807890487388437033455722439967573309591236194910321226565049),(0,438242796831822685063355140996693238870530965752497008154203997),(0,6409512954730909884078821352476335762583091929522897217376570963)] [(2,37,44960577696620244445763525935103),(3,37,47463970108362061843393031678607)] = true := by rfl
private theorem pock_37_ok : checkPock6 89921155393240488891527051870209 37 23 58741571236379432250198562693100 44960577696620244445763525935104 70340631647780678141460864305842 [(189,12725918382178743218915945893057),(10535,58059080652184363878378389934921),(26210,58713647733155610039142561236686),(42583,53708859149240448346484342510610),(976,14935694159244878270601964486217),(0,395234531964667477170323441970),(0,58741571236379432250198562693100)] = true := by rfl
private theorem case_37 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 37 - 1) ∧ Nat.Prime (p * 6 ^ 37 + 1) := by
  refine ⟨1453, by norm_num, ?_, ?_⟩
  · have hm : 1453 * 6 ^ 37 - 1 = 89921155393240488891527051870207 := by rfl
    rw [hm]; exact checkMorrison_sound mor_37_ok
  · have hp : 1453 * 6 ^ 37 + 1 = 89921155393240488891527051870209 := by rfl
    rw [hp]; exact checkPock6_sound pock_37_ok

private theorem mor_38_ok : checkMorrison 996249662436603847333656215420927 4 464916509137081795422372900529766 973713462373598164949648321560763959817458666816203934704740306766 [(2095,202390102034292670713489735065142327701265202593817996307111108994),(48481,297212014530462557137701885629273334907436354114491557056733013373),(328,809610243927706093763387144695759532456582221559428038064017504831),(19842,949159934142044608431597212324118934740552659960780678389991304478),(10272,250697529145982602197959209923013142754086728436721403197762436122),(0,478555931395397244013944766804129106974315936608649925508667237696),(0,973713462373598164949648321560763959817458666816203934704740306766)] [(2,38,498124831218301923666828107710463),(3,38,377413980456837135947466711446020)] = true := by rfl
private theorem pock_38_ok : checkPock6 996249662436603847333656215420929 38 7 559220269241556059981619735043464 498124831218301923666828107710464 145676464398349262450678826792488 [(2095,513956731795684668576709251030376),(48481,794219386235396179741442999828513),(328,290046094096811453675609738780796),(19842,643422025091971515493338976450409),(10272,270752823266793710662865086874014),(0,117525650894684809999851024894502),(0,559220269241556059981619735043464)] = true := by rfl
private theorem case_38 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 38 - 1) ∧ Nat.Prime (p * 6 ^ 38 + 1) := by
  refine ⟨2683, by norm_num, ?_, ?_⟩
  · have hm : 2683 * 6 ^ 38 - 1 = 996249662436603847333656215420927 := by rfl
    rw [hm]; exact checkMorrison_sound mor_38_ok
  · have hp : 2683 * 6 ^ 38 + 1 = 996249662436603847333656215420929 := by rfl
    rw [hp]; exact checkPock6_sound pock_38_ok

private theorem mor_39_ok : checkMorrison 17740893168802109063700121751912447 13 7708840484062821200298267189819099 119843595979894152833736625886303662523916096049176282517058933141160 [(37320,127857022055601218502547482087203477066612030841416884767264390889943),(16959,16594332085614715426142656077880096650447656526874592566457198584331),(50326,126800879815200851573331067657190749263804159722994194139362127500319),(50015,178349125750385727090600002258867377677462112960989728041457321908987),(55488,195714906449697105850514728632973121346526729831665468826880102932915),(0,195046588268459900982393796452608713921496136696156452004989671254800),(0,119843595979894152833736625886303662523916096049176282517058933141160)] [(2,39,8870446584401054531850060875956223),(3,39,12548042260026983436388036286927530)] = true := by rfl
private theorem pock_39_ok : checkPock6 17740893168802109063700121751912449 39 11 12921502080073142077092858006522741 8870446584401054531850060875956224 1606463696242988995535754581796569 [(37320,12364408646323098998652398588486836),(16959,9578138353354451532920226468150589),(50326,17019042213026834794522605872749754),(50015,15649298459447744247780974312974187),(55488,11839481674678863007064339458673698),(0,16602032988669410673944944320294223),(0,12921502080073142077092858006522741)] = true := by rfl
private theorem case_39 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 39 - 1) ∧ Nat.Prime (p * 6 ^ 39 + 1) := by
  refine ⟨7963, by norm_num, ?_, ?_⟩
  · have hm : 7963 * 6 ^ 39 - 1 = 17740893168802109063700121751912447 := by rfl
    rw [hm]; exact checkMorrison_sound mor_39_ok
  · have hp : 7963 * 6 ^ 39 + 1 = 17740893168802109063700121751912449 := by rfl
    rw [hp]; exact checkPock6_sound pock_39_ok

private theorem mor_40_ok : checkMorrison 47013478293113412716589221299617791 6 32237813686706340148518323176880771 2145346902219870936619656628838461350800538569235188124723382354435387 [(1,47013478293113412716589221299617797),(33362,1374874955321311193364562867114389312414975583802689597473130640307149),(60300,1513686143192150874160398019061174067552491092114531701598569219536140),(51839,1515595874154863921910410285966105511147430181849881507287917085685877),(14679,1298960319405409517326616924497441579310216412229448555994767507572386),(36736,959413413285535805789649305307582041445023154040856432952465802539093),(0,1537522221063801105431869300147874271293588141685800206953184039926109),(0,2145346902219870936619656628838461350800538569235188124723382354435387)] [(2,40,23506739146556706358294610649808895),(3,40,17427853495036497059601926700946409)] = true := by rfl
private theorem pock_40_ok : checkPock6 47013478293113412716589221299617793 40 17 12711421623481787158170304826630209 23506739146556706358294610649808896 27105178320915012758336045924201792 [(1,17),(33362,16633719114627049689859294845888965),(60300,22703087303806636991453498817750714),(51839,33273428353123752041620068459421388),(14679,24961983294590230854002542374919163),(36736,7403615622082781990990995718798408),(0,1639467395285635289835780762806846),(0,12711421623481787158170304826630209)] = true := by rfl
private theorem case_40 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 40 - 1) ∧ Nat.Prime (p * 6 ^ 40 + 1) := by
  refine ⟨3517, by norm_num, ?_, ?_⟩
  · have hm : 3517 * 6 ^ 40 - 1 = 47013478293113412716589221299617791 := by rfl
    rw [hm]; exact checkMorrison_sound mor_40_ok
  · have hp : 3517 * 6 ^ 40 + 1 = 47013478293113412716589221299617793 := by rfl
    rw [hp]; exact checkPock6_sound pock_40_ok

private theorem mor_41_ok : checkMorrison 221927144333883672994260520903114751 12 93116284335895247410179239539768427 16462537384923956466743302853326064562419185573572928556021388170363783 [(7,42043553994477788167647492741079400114388013),(8100,43701092359796649737624043612941217672398781542446407116463817459840517),(25860,9197628497738253164280791544810437572231721871573387219491650245687113),(2687,42840455096505650406190046896370754880318906952130276853147438598957862),(56828,27830587588142832129983006635385369240958047233064083534301096283572992),(44800,10708031760116659760961842902033873485247492114572623031996176087376941),(0,46875397794606167195839776282417414722546972793709336454021315663223347),(0,16462537384923956466743302853326064562419185573572928556021388170363783)] [(2,41,110963572166941836497130260451557375),(3,41,133675239508243181748218040961463713)] = true := by rfl
private theorem pock_41_ok : checkPock6 221927144333883672994260520903114753 41 5 132540718672346706034141048688447140 110963572166941836497130260451557376 103771189998473546651459997705927455 [(7,78125),(8100,92350989770063436170826411850277426),(25860,57100810401439140037356267667312719),(2687,18490084663103940370308182946626047),(56828,67100644104413129476867565396073237),(44800,32649859510969567803858380351089328),(0,103303494154177567762351012906357041),(0,132540718672346706034141048688447140)] = true := by rfl
private theorem case_41 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 41 - 1) ∧ Nat.Prime (p * 6 ^ 41 + 1) := by
  refine ⟨2767, by norm_num, ?_, ?_⟩
  · have hm : 2767 * 6 ^ 41 - 1 = 221927144333883672994260520903114751 := by rfl
    rw [hm]; exact checkMorrison_sound mor_41_ok
  · have hp : 2767 * 6 ^ 41 + 1 = 221927144333883672994260520903114753 := by rfl
    rw [hp]; exact checkPock6_sound pock_41_ok

private theorem mor_42_ok : checkMorrison 25758787686504787924171556709174607871 6 13983341886959742015978845070694787130 521867484650656889595543110267207395739042807009772058142400820232262017767 [(826,468077793126939787062441947294619439636072799539976110961834411057240857265),(54198,589718268531512836002109289595892667242847546925757967119307254200250214544),(56233,442943675658586057906986698830172828995778957462558149709712075636617167977),(48246,337629802903380409265922124593836780331507639810522932755131654029446343957),(17607,332845991544152475577526650363416473119520387967488898552274975382371795441),(51712,651907241758365304142897723310946277220492425868100447500366456340760928440),(0,69722283873898403049514151216851474842577496594979287238860950870843430909),(0,521867484650656889595543110267207395739042807009772058142400820232262017767)] [(2,42,12879393843252393962085778354587303935),(3,42,24791064704938020504102578273304140961)] = true := by rfl
private theorem pock_42_ok : checkPock6 25758787686504787924171556709174607873 42 5 15525149305016477910904529714333566698 12879393843252393962085778354587303936 3411212793829436671089008998280347058 [(826,12651075061274160259476137770800835381),(54198,20409472031173990465250192694438294078),(56233,11905472773753401813022668058423677952),(48246,18066373268133857792280848982320813747),(17607,5930113203243351236923253183785043205),(51712,10602979619012103002237959317067208055),(0,9422042304443641016519654345140423612),(0,15525149305016477910904529714333566698)] = true := by rfl
private theorem case_42 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 42 - 1) ∧ Nat.Prime (p * 6 ^ 42 + 1) := by
  refine ⟨53527, by norm_num, ?_, ?_⟩
  · have hm : 53527 * 6 ^ 42 - 1 = 25758787686504787924171556709174607871 := by rfl
    rw [hm]; exact checkMorrison_sound mor_42_ok
  · have hp : 53527 * 6 ^ 42 + 1 = 25758787686504787924171556709174607873 := by rfl
    rw [hp]; exact checkPock6_sound pock_42_ok

private theorem mor_43_ok : checkMorrison 24724624839001681281747272229042782207 14 2789444853630958913838153789943288249 12502090750016672173950701032383264174370584635959576369690210018495324648 [(793,278018010609703582383814887711763166589669408896624253437935034334490975900),(41391,283495058551781161367914592909898866446745800004794916888489943715561001539),(53607,278051294913440207914627619277678705481444350704983755217756590815944063712),(35105,193385421781973739563641799037816785181616002668672047801960575533009648519),(14105,423836173681576961971360148742186975806128797502889706466309085882560165592),(44032,407058909773572200491149919050344708292161434482136046609353553501922204414),(0,261387850982305046194859218840738925172642076215046127338327328692734754674),(0,12502090750016672173950701032383264174370584635959576369690210018495324648)] [(2,43,12362312419500840640873636114521391103),(3,43,16877863599114097060626189707477479322)] = true := by rfl
private theorem pock_43_ok : checkPock6 24724624839001681281747272229042782209 43 7 16326693284501079894889923357751076226 12362312419500840640873636114521391104 2799310518166867128952449623763901994 [(793,6439404281986009154493137147012984471),(41391,21874489285304421869296186356575969942),(53607,3490115419377635656064861629621642578),(35105,18473390124271233765141325647533303),(14105,11807754075484399371893823319546435311),(44032,5017678658092548786615049637412199457),(0,8121442576817161263070605395708596162),(0,16326693284501079894889923357751076226)] = true := by rfl
private theorem case_43 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 43 - 1) ∧ Nat.Prime (p * 6 ^ 43 + 1) := by
  refine ⟨8563, by norm_num, ?_, ?_⟩
  · have hm : 8563 * 6 ^ 43 - 1 = 24724624839001681281747272229042782207 := by rfl
    rw [hm]; exact checkMorrison_sound mor_43_ok
  · have hp : 8563 * 6 ^ 43 + 1 = 24724624839001681281747272229042782209 := by rfl
    rw [hp]; exact checkPock6_sound pock_43_ok

private theorem mor_44_ok : checkMorrison 3932609953371515812885645775540846591 6 2696646825169039414550157103228009091 6585466496145014015895324584787651329071946980997928079216851525758581748 [(126,9652693439107565501557521073192426924416096944928392792295338630255023992),(15216,64270557500765210553797054063040854285336433931977946878368144498601913),(43288,4523376937187781195710945552070747543631725020003306395663284468640069062),(21671,2318056080196219287630312690183727940569936703084250442086059565911764007),(9200,13729430585581924589919910498610068715755244773832929765216087404078716710),(34816,12196569172910018412274832054123715320862251387820786993681355361446537107),(0,1890578223088467713558907985120162938435862325071714514736529915837488287),(0,6585466496145014015895324584787651329071946980997928079216851525758581748)] [(2,44,1966304976685757906442822887770423295),(3,44,1816043675870544971694736886224208657)] = true := by rfl
private theorem pock_44_ok : checkPock6 3932609953371515812885645775540846593 44 5 3604201011163895248299964456783646959 1966304976685757906442822887770423296 1420339631859712125823775698099348742 [(126,3647253433302064246753670374782494288),(15216,64014874307976300272474995527211221),(43288,697794933054446002155937313339904079),(21671,2861244068669118781908887070912214096),(9200,906447922361088873238675834824072240),(34816,3845085045219378920901028488326912895),(0,285643615666872165802378469968113392),(0,3604201011163895248299964456783646959)] = true := by rfl
private theorem case_44 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 44 - 1) ∧ Nat.Prime (p * 6 ^ 44 + 1) := by
  refine ⟨227, by norm_num, ?_, ?_⟩
  · have hm : 227 * 6 ^ 44 - 1 = 3932609953371515812885645775540846591 := by rfl
    rw [hm]; exact checkMorrison_sound mor_44_ok
  · have hp : 227 * 6 ^ 44 + 1 = 3932609953371515812885645775540846593 := by rfl
    rw [hp]; exact checkPock6_sound pock_44_ok

private theorem mor_45_ok : checkMorrison 38148048974995937532925955937184776191 28 18465019874231750095758540613273346330 941255319720610260055997151316129403249552187350550653100556972841696261059 [(1224,660664803641560471715060463006449658443522929867617845501880605990110682208),(33281,1032916264803242145780308795730574624810806693311636059895411265824714827632),(12553,1171056722894320379671002250821350008492106466866776388031001132773979951540),(22272,541201377593230882654611080694705412129066790753593643234216369742270856319),(49407,232618176791469222399393380205704268437531096240664877946478256959694628560),(61440,309787072765443468375470556675114267015391325492205283050049767829617023130),(0,555540716896413124438462585607319554028932483535614172272833776134257286408),(0,941255319720610260055997151316129403249552187350550653100556972841696261059)] [(2,45,19074024487497968766462977968592388095),(3,45,28688944410072515671302352791655683224)] = true := by rfl
private theorem pock_45_ok : checkPock6 38148048974995937532925955937184776193 45 7 13435116791114693583517666172884904756 19074024487497968766462977968592388096 33669676711291039671753400546223141274 [(1224,34998937853953444716008848989204560767),(33281,7303214603247497696837283998823453231),(12553,22846166556680729314218758132634438295),(22272,36370684322503895936109779270060865558),(49407,32362566061399152054345935941341429326),(61440,21970616596178424110077465289274653752),(0,15627995757497368711152742380861868490),(0,13435116791114693583517666172884904756)] = true := by rfl
private theorem case_45 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 45 - 1) ∧ Nat.Prime (p * 6 ^ 45 + 1) := by
  refine ⟨367, by norm_num, ?_, ?_⟩
  · have hm : 367 * 6 ^ 45 - 1 = 38148048974995937532925955937184776191 := by rfl
    rw [hm]; exact checkMorrison_sound mor_45_ok
  · have hp : 367 * 6 ^ 45 + 1 = 38148048974995937532925955937184776193 := by rfl
    rw [hp]; exact checkPock6_sound pock_45_ok

private theorem mor_46_ok : checkMorrison 17258925764878407291803705373019852505087 4 8054165356943256736175062507409264502374 89302410316004777125831414225785998252410621154531138243055941698192536218899626 [(8,32889161223176769044294478677398567568981330465),(29703,281857270089382629295394651054290529836779275859114435165690609725316798889978504),(23962,130764507922397556961386705338222063207280488863602452300091867226912671974575839),(47924,283792454710651657029080649655519841591270238010265732874800798340948155566037600),(6944,16209233319347116529526998416016582226158951499658403533758462934307380573122434),(4451,210408065821954544243714685399853153766872548881080186476200158736266581624187676),(24576,152757315796489407646949606747017140971019072093961297086135299234128017232100024),(0,127609005825285879983904415302341520887567502421040902720135575890343184085586353),(0,89302410316004777125831414225785998252410621154531138243055941698192536218899626)] [(2,46,8629462882439203645901852686509926252543),(3,46,68075211714373579433026712906270612802)] = true := by rfl
private theorem pock_46_ok : checkPock6 17258925764878407291803705373019852505089 46 7 16706429426255543129401406207555110168324 8629462882439203645901852686509926252544 5937140701167090484735334846161531613951 [(8,5764801),(29703,16890619084832314596650049469693357060534),(23962,1152148470715648232252536813809828371535),(47924,11620469470555775599265367756534440418931),(6944,8110042596195957313947481899159618079206),(4451,13194217533095574401945349922454196018636),(24576,367565636956620061441979855126827319920),(0,5139772648401201420136615965251758145807),(0,16706429426255543129401406207555110168324)] = true := by rfl
private theorem case_46 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 46 - 1) ∧ Nat.Prime (p * 6 ^ 46 + 1) := by
  refine ⟨27673, by norm_num, ?_, ?_⟩
  · have hm : 27673 * 6 ^ 46 - 1 = 17258925764878407291803705373019852505087 := by rfl
    rw [hm]; exact checkMorrison_sound mor_46_ok
  · have hp : 27673 * 6 ^ 46 + 1 = 17258925764878407291803705373019852505089 := by rfl
    rw [hp]; exact checkPock6_sound pock_46_ok

private theorem mor_47_ok : checkMorrison 115453251174168359088068454133729232683007 4 53878183881278567574431945262406975252070 2231236365048265940804235834270865816346687645254747163704082077959628835707157514 [(56,6055593293914134827684763539599582126997718841653107459820438603146145523403285611),(35898,11991441242979528869684986357691171273593898790494905537153837317465048662995676755),(36714,13019735400471572648969157675715131097475622446960916652468898486120154857794630495),(37276,4644852012836302062514288755916879721488626352994908240786492735385853405733556505),(9990,5536908501567866572812220495548310792705047494514838541389555518054516718854603113),(62615,2288919877956333210476275255288103441580028323962209843633474584804303841312380596),(16384,5353768324122454136216602516181654828276411164621628042861181597419362020753632794),(0,7437202584187902993174366742110276143267552344260870455124811297170154684020189479),(0,2231236365048265940804235834270865816346687645254747163704082077959628835707157514)] [(2,47,57726625587084179544034227066864616341503),(3,47,75295285644776301551342668496983358943428)] = true := by rfl
private theorem pock_47_ok : checkPock6 115453251174168359088068454133729232683009 47 11 57065312072524069465769251670757198038630 57726625587084179544034227066864616341504 96431480483327002599478703576810166670132 [(56,2883142464853985552050211959156346611147),(35898,100239085332557619303908393811731528024255),(36714,101988901565337962695539217358213238654427),(37276,15004273231326018275987834189464398127437),(9990,101166117238190200756742103739625995110525),(62615,31266993032934827078697921946257519890391),(16384,87414271038376429616412507237288513943846),(0,61517873912733880623624908047008981799868),(0,57065312072524069465769251670757198038630)] = true := by rfl
private theorem case_47 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 47 - 1) ∧ Nat.Prime (p * 6 ^ 47 + 1) := by
  refine ⟨30853, by norm_num, ?_, ?_⟩
  · have hm : 30853 * 6 ^ 47 - 1 = 115453251174168359088068454133729232683007 := by rfl
    rw [hm]; exact checkMorrison_sound mor_47_ok
  · have hp : 30853 * 6 ^ 47 + 1 = 115453251174168359088068454133729232683009 := by rfl
    rw [hp]; exact checkPock6_sound pock_47_ok

private theorem mor_48_ok : checkMorrison 114214634957312632680323642986733336788991 13 98578107552442450825279334720692463300022 1496384140821570709753773618225709280912362548750330201877445989967093168144796616 [(55,6781855537242286953071733513645060191724897166886827191488878600990063159129912601),(61676,3728073909875560767639230868485974365323109857458488190166674247354252931816862906),(27909,11316788002831256944283033553133984296234663929212540874059716776177752317253562816),(6651,4503453095333591883229336082120658557713769504871614128120127708052875885952608422),(58792,7753623451347770363490984921765556536362602649921452263238184521802363532240308029),(1626,1009423561797831813816047694929917307453651159364718211885081870620223594437871467),(32768,3469252005466587615564741171325665127704362488541050407375148669105352503166198488),(0,9990581820650224359691448094401406240230754071281821886778367506238967711880685787),(0,1496384140821570709753773618225709280912362548750330201877445989967093168144796616)] [(2,48,57107317478656316340161821493366668394495),(3,48,34842349727705133516345606737565965242086)] = true := by rfl
private theorem pock_48_ok : checkPock6 114214634957312632680323642986733336788993 48 7 8290995905206835132402640896402927762646 57107317478656316340161821493366668394496 35307879684035265849307000696776803008782 [(55,13044957225022032079891158105764995533486),(61676,50437569320106205142445067531001689776787),(27909,8550393381622599999250245967589682462105),(6651,107575935908410608807671235087867095703944),(58792,61624051134834182559778328143255995308562),(1626,32115235195451097593709979455472960923941),(32768,60694194995516532458640483296683093330138),(0,84800098416360750648984259022184303891021),(0,8290995905206835132402640896402927762646)] = true := by rfl
private theorem case_48 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 48 - 1) ∧ Nat.Prime (p * 6 ^ 48 + 1) := by
  refine ⟨5087, by norm_num, ?_, ?_⟩
  · have hm : 5087 * 6 ^ 48 - 1 = 114214634957312632680323642986733336788991 := by rfl
    rw [hm]; exact checkMorrison_sound mor_48_ok
  · have hp : 5087 * 6 ^ 48 + 1 = 114214634957312632680323642986733336788993 := by rfl
    rw [hp]; exact checkPock6_sound pock_48_ok

private theorem mor_49_ok : checkMorrison 1040392717643395473391161189054304965623807 10 105090173499332876100117291823667168244829 116638682429004745550560058320026329483737933282834531627491289645829589809254457932 [(509,505912275567758862866075709607410322863111762664640287229345242916143636559124755798),(37567,273080098129400706283998134892728651256705337769248919403453442235402128246060195024),(31492,882515059018122108925005530112879966590846951519319340905353911604336785564464579204),(3057,800555989755745576898560049574693883406096440351392276443574398878089315712616958784),(11241,816617050040397466066206467972942348396095981851519128553911922073245320449015984643),(42347,407895072331594167081836157221868343024271536662591040088188220348752492156183725963),(0,966114016946955288428225404038935610909550928271288053274691368111577298404075179131),(0,816282442845886549920262640734551152905112058797188753210329407716606863711935457945),(0,116638682429004745550560058320026329483737933282834531627491289645829589809254457932)] [(2,49,520196358821697736695580594527152482811903),(3,49,807338430006604878206201176653022629375777)] = true := by rfl
private theorem pock_49_ok : checkPock6 1040392717643395473391161189054304965623809 49 7 524316408113692857246467819701403110333936 520196358821697736695580594527152482811904 518823009057699363178618186135735606971227 [(509,400120169865496119368013485824892934913557),(37567,824249539464778574766371961528682559987849),(31492,9391041768719968534951175956673051670162),(3057,617157095026065616431054048572025877857963),(11241,762014150268035961280706240242284215335483),(42347,486330992323646500269825465791807723148626),(0,439338772741445572574756887191087328870036),(0,928955163847304504618197528587058717883317),(0,524316408113692857246467819701403110333936)] = true := by rfl
private theorem case_49 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 49 - 1) ∧ Nat.Prime (p * 6 ^ 49 + 1) := by
  refine ⟨7723, by norm_num, ?_, ?_⟩
  · have hm : 7723 * 6 ^ 49 - 1 = 1040392717643395473391161189054304965623807 := by rfl
    rw [hm]; exact checkMorrison_sound mor_49_ok
  · have hp : 7723 * 6 ^ 49 + 1 = 1040392717643395473391161189054304965623809 := by rfl
    rw [hp]; exact checkPock6_sound pock_49_ok

private theorem mor_50_ok : checkMorrison 11924573686437664186668238525535279936176127 4 5564801053670909953778511311916463970215526 88876918591464173528210602185208497124878322873217521052297446560988848605212408166581 [(5840,72010844542405491166308972235784149714471680882205776113956356978165393208885750722090),(34652,95181277029288357117503014583368348851590647699792153467880780814230087802738596102881),(18308,82032566652082369865966603341716221075687152630200741108170357150532598132124728342810),(65283,46541998862356772951114914424208981534807031447385829428543089642595101533077615919054),(37378,14523457449745295114465880458962006757747124853430039813927784328578351218557113467627),(44102,122246547430021813138696422070604017453328238239875158309586585830234218676484366289743),(0,107689926806283016279258765038687892926989288092891058153236844984381368292085816898912),(0,75544553403276499753366744466426751548595155882701333811284230099392251028953114907691),(0,88876918591464173528210602185208497124878322873217521052297446560988848605212408166581)] [(2,50,5962286843218832093334119262767639968088063),(3,50,5954307372357547778907484908113415547678231)] = true := by rfl
private theorem pock_50_ok : checkPock6 11924573686437664186668238525535279936176129 50 13 3462858726728633146885885131251252669675112 5962286843218832093334119262767639968088064 2820571653236343679927451131428009088833672 [(5840,10670053944713962316976180775625310211398662),(34652,3351845850354033540241428985278913820322691),(18308,248284283872812380505274935924940732612672),(65283,9067320683626586541922708688329352047478298),(37378,4294768068631725487355825939251376037483204),(44102,7260965931209233879775144343442132044990444),(0,8983862576340217388189872391302818976585923),(0,1574238855886830514405984048839511455407341),(0,3462858726728633146885885131251252669675112)] = true := by rfl
private theorem case_50 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p * 6 ^ 50 - 1) ∧ Nat.Prime (p * 6 ^ 50 + 1) := by
  refine ⟨14753, by norm_num, ?_, ?_⟩
  · have hm : 14753 * 6 ^ 50 - 1 = 11924573686437664186668238525535279936176127 := by rfl
    rw [hm]; exact checkMorrison_sound mor_50_ok
  · have hp : 14753 * 6 ^ 50 + 1 = 11924573686437664186668238525535279936176129 := by rfl
    rw [hp]; exact checkPock6_sound pock_50_ok

theorem OMA.solution : OMA.R_oeis_a225057_R1.H1 := by
  intro n hn1 hn50
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
