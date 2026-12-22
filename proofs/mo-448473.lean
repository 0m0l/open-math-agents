import OMAStatements.S_mo_448473

namespace OMA.S_mo_448473

/-! ## Helper Lemmas for `CommRingData` and `finSumR` -/

private lemma add_right_neg_r (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma add_zero_r (R : CommRingData) (a : R.Carrier) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma mul_one_r (R : CommRingData) (a : R.Carrier) :
    R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma right_distrib_r (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma add_left_cancel_r (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private lemma mul_zero_r (R : CommRingData) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  apply add_left_cancel_r R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, add_zero_r]

private lemma zero_mul_r (R : CommRingData) (a : R.Carrier) :
    R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero_r]

private lemma neg_eq_of_add_eq_zero_r (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply add_left_cancel_r R (a := a)
  rw [h, add_right_neg_r]

private lemma neg_zero_r (R : CommRingData) : R.neg R.zero = R.zero :=
  (neg_eq_of_add_eq_zero_r R (R.zero_add R.zero)).symm

private lemma neg_neg_r (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (neg_eq_of_add_eq_zero_r R (R.add_left_neg a)).symm

private lemma neg_add_r (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply neg_eq_of_add_eq_zero_r R
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
      add_right_neg_r, add_zero_r, add_right_neg_r]

private lemma mul_neg_r (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_eq_of_add_eq_zero_r R
  rw [← R.left_distrib, add_right_neg_r, mul_zero_r]

private lemma neg_mul_r (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg_r, R.mul_comm]

private lemma sub_self_r (R : CommRingData) (a : R.Carrier) :
    rSub R a a = R.zero := add_right_neg_r R a

private lemma sub_zero_r (R : CommRingData) (a : R.Carrier) :
    rSub R a R.zero = a := by
  unfold rSub; rw [neg_zero_r, add_zero_r]

private lemma eq_of_sub_eq_zero_r (R : CommRingData) {a b : R.Carrier}
    (h : rSub R a b = R.zero) : a = b := by
  have h1 := congrArg (fun x => R.add x b) h
  dsimp only [rSub] at h1
  rw [R.add_assoc, R.add_left_neg, add_zero_r, R.zero_add] at h1
  exact h1

private lemma hom_map_neg {A B : CommRingData} (φ : RingHomData A B) (a : A.Carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply neg_eq_of_add_eq_zero_r B
  rw [← φ.map_add, add_right_neg_r, φ.map_zero]

private lemma hom_map_sub {A B : CommRingData} (φ : RingHomData A B) (a b : A.Carrier) :
    φ.toFun (rSub A a b) = rSub B (φ.toFun a) (φ.toFun b) := by
  unfold rSub; rw [φ.map_add, hom_map_neg]

private lemma deriv_map_zero {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) : D.toFun P.zero = P.zero := by
  have h := D.map_base A.zero
  rw [ι.map_zero] at h
  exact h

private lemma deriv_map_neg {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) (x : P.Carrier) : D.toFun (P.neg x) = P.neg (D.toFun x) := by
  apply neg_eq_of_add_eq_zero_r P
  rw [← D.map_add, add_right_neg_r, deriv_map_zero]

private lemma deriv_map_sub {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) (x y : P.Carrier) :
    D.toFun (rSub P x y) = rSub P (D.toFun x) (D.toFun y) := by
  unfold rSub; rw [D.map_add, deriv_map_neg]

private lemma finSumR_zero (R : CommRingData) {r : Nat} (k : Nat) (hk : k ≤ r) :
    finSumR R (fun _ => R.zero) k hk = R.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk), R.zero_add]

private lemma finSumR_congr (R : CommRingData) {r : Nat} (f g : Fin r → R.Carrier)
    (h : ∀ j : Fin r, f j = g j) (k : Nat) (hk : k ≤ r) :
    finSumR R f k hk = finSumR R g k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

private lemma finSumR_add (R : CommRingData) {r : Nat} (f g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun j => R.add (f j) (g j)) k hk =
      R.add (finSumR R f k hk) (finSumR R g k hk) := by
  induction k with
  | zero => symm; exact R.zero_add R.zero
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk)]
    rw [R.add_assoc, ← R.add_assoc (finSumR R g k _), R.add_comm (finSumR R g k _) (f ⟨k, hk⟩),
        R.add_assoc (f ⟨k, hk⟩), ← R.add_assoc]

private lemma finSumR_neg (R : CommRingData) {r : Nat} (f : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun j => R.neg (f j)) k hk = R.neg (finSumR R f k hk) := by
  induction k with
  | zero => symm; exact neg_zero_r R
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk), neg_add_r]

private lemma finSumR_sub (R : CommRingData) {r : Nat} (f g : Fin r → R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun j => rSub R (f j) (g j)) k hk =
      rSub R (finSumR R f k hk) (finSumR R g k hk) := by
  unfold rSub
  rw [finSumR_add, finSumR_neg]

private lemma finSumR_mul_right (R : CommRingData) {r : Nat} (f : Fin r → R.Carrier)
    (a : R.Carrier) (k : Nat) (hk : k ≤ r) :
    finSumR R (fun j => R.mul (f j) a) k hk = R.mul (finSumR R f k hk) a := by
  induction k with
  | zero => symm; exact zero_mul_r R a
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk), right_distrib_r]

private lemma finSumR_hom {A B : CommRingData} (φ : RingHomData A B) {r : Nat}
    (f : Fin r → A.Carrier) (k : Nat) (hk : k ≤ r) :
    φ.toFun (finSumR A f k hk) = finSumR B (fun j => φ.toFun (f j)) k hk := by
  induction k with
  | zero => exact φ.map_zero
  | succ k ih =>
    dsimp only [finSumR]
    rw [φ.map_add, ih (Nat.le_of_succ_le hk)]

private lemma finSumR_deriv {A P : CommRingData} {ι : RingHomData A P}
    (D : Derivation A P ι) {r : Nat} (f : Fin r → P.Carrier) (k : Nat) (hk : k ≤ r) :
    D.toFun (finSumR P f k hk) = finSumR P (fun j => D.toFun (f j)) k hk := by
  induction k with
  | zero => exact deriv_map_zero D
  | succ k ih =>
    dsimp only [finSumR]
    rw [D.map_add, ih (Nat.le_of_succ_le hk)]

private lemma finSumR_single (R : CommRingData) {r : Nat} (j : Fin r) (a : R.Carrier)
    (k : Nat) (hk : k ≤ r) :
    finSumR R (fun i => if j = i then a else R.zero) k hk =
      if j.val < k then a else R.zero := by
  induction k with
  | zero =>
    dsimp only [finSumR]
    have h : ¬ (j.val < 0) := Nat.not_lt_zero _
    rw [if_neg h]
  | succ k ih =>
    dsimp only [finSumR]
    rw [ih (Nat.le_of_succ_le hk)]
    by_cases hlt : j.val < k
    · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : j ≠ ⟨k, hk⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      rw [if_pos hlt, if_pos hlt', if_neg hne, add_zero_r]
    · by_cases heq : j.val = k
      · have hlt' : j.val < k + 1 := by omega
        have hj : j = ⟨k, hk⟩ := Fin.ext heq
        rw [if_neg hlt, if_pos hlt', if_pos hj, R.zero_add]
      · have hlt' : ¬ (j.val < k + 1) := by omega
        have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        rw [if_neg hlt, if_neg hlt', if_neg hne, R.zero_add]

/-! ## Part 1: General Regular-Embedding Blowup Theorem -/

private lemma part1
    (A P B : CommRingData) (r : Nat)
    (ι : RingHomData A P) (π : RingHomData P B)
    (f0 : A.Carrier) (f : Fin r → A.Carrier)
    (t : Fin r → P.Carrier)
    (del : Fin r → Derivation A P ι)
    (hsurj : ∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b)
    (hdel_t : ∀ j k : Fin r, (del j).toFun (t k) = if j = k then P.one else P.zero)
    (hker : ∀ x : P.Carrier, π.toFun x = B.zero ↔
      InIdeal P (fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))) x)
    (_hreg : IsRegularSeq P (fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))))
    (hnzd : IsNonZeroDivisor B (π.toFun (ι.toFun f0))) :
    let g : Fin r → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
    (∃ Φ : (Fin r → B.Carrier) → Conormal P g,
      (∀ c : Fin r → P.Carrier,
        Φ (fun j => π.toFun (c j)) =
          mkConormal P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r))
            ⟨c, rfl⟩) ∧
      (∀ v1 v2 : Fin r → B.Carrier, Φ v1 = Φ v2 → v1 = v2) ∧
      (∀ z : Conormal P g, ∃ v : Fin r → B.Carrier, Φ v = z)) ∧
    (∃ d : Conormal P g → (Fin r → B.Carrier),
      (∀ (x : P.Carrier) (hx : InIdeal P g x) (j : Fin r),
        d (mkConormal P g x hx) j = π.toFun ((del j).toFun x)) ∧
      (∀ z1 z2 : Conormal P g, d z1 = d z2 → z1 = z2) ∧
      (∀ z : Conormal P g,
        coordQuot B (π.toFun (ι.toFun f0)) r (d z) =
          fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ∧
      (∀ w : Fin r → ModElem B (π.toFun (ι.toFun f0)),
        ∃ v : Fin r → B.Carrier, coordQuot B (π.toFun (ι.toFun f0)) r v = w) ∧
      (∀ v : Fin r → B.Carrier,
        coordQuot B (π.toFun (ι.toFun f0)) r v =
          (fun _ => mkModElem B (π.toFun (ι.toFun f0)) B.zero) ↔
        ∃ z : Conormal P g, d z = v)) := by
  let g : Fin r → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
  -- π(g_k) = 0
  have hpi_g : ∀ k : Fin r, π.toFun (g k) = B.zero := by
    intro k
    rw [hker]
    refine ⟨fun i => if k = i then P.one else P.zero, ?_⟩
    have h1 : finSumR P (fun i => P.mul (if k = i then P.one else P.zero) (g i)) r (Nat.le_refl r) =
        finSumR P (fun i => if k = i then g k else P.zero) r (Nat.le_refl r) := by
      apply finSumR_congr P
      intro i
      by_cases h : k = i
      · subst h; rw [if_pos rfl, if_pos rfl, P.one_mul]
      · rw [if_neg h, if_neg h, zero_mul_r]
    rw [h1, finSumR_single, if_pos k.isLt]
  -- (del j)(g k) = if j = k then ι(f0) else 0
  have hdel_g : ∀ j k : Fin r,
      (del j).toFun (g k) = if j = k then ι.toFun f0 else P.zero := by
    intro j k
    dsimp only [g]
    rw [deriv_map_sub, (del j).leibniz, (del j).map_base, (del j).map_base,
        zero_mul_r, add_zero_r, sub_zero_r, hdel_t]
    by_cases h : j = k
    · rw [if_pos h, if_pos h, mul_one_r]
    · rw [if_neg h, if_neg h, mul_zero_r]
  -- π((del j)(∑ c_k g_k)) = π(c_j) * π(ι(f0))
  have hpi_del_sum : ∀ (c : Fin r → P.Carrier) (j : Fin r),
      π.toFun ((del j).toFun (finSumR P (fun k => P.mul (c k) (g k)) r (Nat.le_refl r))) =
        B.mul (π.toFun (c j)) (π.toFun (ι.toFun f0)) := by
    intro c j
    rw [finSumR_deriv, finSumR_hom]
    have h1 : finSumR B (fun k => π.toFun ((del j).toFun (P.mul (c k) (g k)))) r (Nat.le_refl r) =
        finSumR B (fun k => if j = k then B.mul (π.toFun (c j)) (π.toFun (ι.toFun f0)) else B.zero)
          r (Nat.le_refl r) := by
      apply finSumR_congr B
      intro k
      rw [(del j).leibniz, π.map_add, π.map_mul, π.map_mul, hpi_g k, mul_zero_r, add_zero_r, hdel_g]
      by_cases h : j = k
      · subst h; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg h, π.map_zero, mul_zero_r]
    rw [h1, finSumR_single, if_pos j.isLt]
  -- π((del j) x) = 0 for x ∈ J^2
  have hpi_del_sq : ∀ (x : P.Carrier), InIdealSq P g x → ∀ j : Fin r,
      π.toFun ((del j).toFun x) = B.zero := by
    intro x ⟨u, hx⟩ j
    rw [hx, finSumR_deriv, finSumR_hom]
    have h1 : finSumR B (fun i =>
        π.toFun ((del j).toFun (finSumR P (fun k => P.mul (u i k) (P.mul (g i) (g k))) r (Nat.le_refl r))))
        r (Nat.le_refl r) = finSumR B (fun _ => B.zero) r (Nat.le_refl r) := by
      apply finSumR_congr B
      intro i
      rw [finSumR_deriv, finSumR_hom]
      have h2 : finSumR B (fun k => π.toFun ((del j).toFun (P.mul (u i k) (P.mul (g i) (g k)))))
          r (Nat.le_refl r) = finSumR B (fun _ => B.zero) r (Nat.le_refl r) := by
        apply finSumR_congr B
        intro k
        rw [(del j).leibniz, (del j).leibniz, π.map_add, π.map_mul, π.map_add,
            π.map_mul, π.map_mul, π.map_mul, π.map_mul,
            hpi_g i, hpi_g k, zero_mul_r, mul_zero_r, mul_zero_r,
            B.zero_add, mul_zero_r, B.zero_add, mul_zero_r]
      rw [h2, finSumR_zero]
    rw [h1, finSumR_zero]
  -- Define d : Conormal P g → (Fin r → B.Carrier)
  let d : Conormal P g → (Fin r → B.Carrier) :=
    Quot.lift (fun x j => π.toFun ((del j).toFun x.val)) (by
      intro x y hxy
      funext j
      apply eq_of_sub_eq_zero_r B
      rw [← hom_map_sub, ← deriv_map_sub]
      exact hpi_del_sq (rSub P x.val y.val) hxy j)
  -- Helper: if π(c1_j) = π(c2_j) for all j, then mkConormal (∑ c1_j g_j) = mkConormal (∑ c2_j g_j)
  have hmk_congr : ∀ (c1 c2 : Fin r → P.Carrier),
      (∀ j, π.toFun (c1 j) = π.toFun (c2 j)) →
      mkConormal P g (finSumR P (fun j => P.mul (c1 j) (g j)) r (Nat.le_refl r)) ⟨c1, rfl⟩ =
        mkConormal P g (finSumR P (fun j => P.mul (c2 j) (g j)) r (Nat.le_refl r)) ⟨c2, rfl⟩ := by
    intro c1 c2 hc
    apply Quot.sound
    show InIdealSq P g (rSub P _ _)
    have hdiff : ∀ j : Fin r, InIdeal P g (rSub P (c1 j) (c2 j)) := by
      intro j
      rw [← hker, hom_map_sub, hc j, sub_self_r]
    let u : Fin r → Fin r → P.Carrier := fun i j => Classical.choose (hdiff j) i
    have hu : ∀ j : Fin r, rSub P (c1 j) (c2 j) =
        finSumR P (fun i => P.mul (u i j) (g i)) r (Nat.le_refl r) :=
      fun j => Classical.choose_spec (hdiff j)
    refine ⟨u, ?_⟩
    rw [← finSumR_sub]
    have hstep : finSumR P (fun j => rSub P (P.mul (c1 j) (g j)) (P.mul (c2 j) (g j))) r (Nat.le_refl r) =
        finSumR P (fun j => finSumR P (fun i => P.mul (u i j) (P.mul (g i) (g j))) r (Nat.le_refl r))
          r (Nat.le_refl r) := by
      apply finSumR_congr P
      intro j
      have hsub_mul : rSub P (P.mul (c1 j) (g j)) (P.mul (c2 j) (g j)) =
          P.mul (rSub P (c1 j) (c2 j)) (g j) := by
        unfold rSub; rw [right_distrib_r, neg_mul_r]
      rw [hsub_mul, hu j, ← finSumR_mul_right]
      apply finSumR_congr P
      intro i; rw [P.mul_assoc]
    rw [hstep]
    -- Swap the two finite sums
    have hswap : ∀ (m : Nat) (hm : m ≤ r) (F : Fin r → Fin r → P.Carrier),
        finSumR P (fun j => finSumR P (fun i => F i j) m hm) r (Nat.le_refl r) =
        finSumR P (fun i => finSumR P (fun j => F i j) r (Nat.le_refl r)) m hm := by
      intro m hm F
      induction m with
      | zero => exact finSumR_zero P r (Nat.le_refl r)
      | succ m ih =>
        dsimp only [finSumR]
        rw [finSumR_add, ih (Nat.le_of_succ_le hm)]
    exact hswap r (Nat.le_refl r) (fun i j => P.mul (u i j) (P.mul (g i) (g j)))
  -- Define Φ : (Fin r → B.Carrier) → Conormal P g
  let liftB (b : B.Carrier) : P.Carrier := Classical.choose (hsurj b)
  have hliftB : ∀ b : B.Carrier, π.toFun (liftB b) = b :=
    fun b => Classical.choose_spec (hsurj b)
  let Φ : (Fin r → B.Carrier) → Conormal P g :=
    fun v => mkConormal P g (finSumR P (fun j => P.mul (liftB (v j)) (g j)) r (Nat.le_refl r))
      ⟨fun j => liftB (v j), rfl⟩
  have hΦ_pi : ∀ c : Fin r → P.Carrier,
      Φ (fun j => π.toFun (c j)) =
        mkConormal P g (finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r)) ⟨c, rfl⟩ := by
    intro c
    exact hmk_congr (fun j => liftB (π.toFun (c j))) c (fun j => hliftB (π.toFun (c j)))
  have hd_Φ : ∀ (v : Fin r → B.Carrier) (j : Fin r),
      d (Φ v) j = B.mul (v j) (π.toFun (ι.toFun f0)) := by
    intro v j
    change π.toFun ((del j).toFun (finSumR P (fun k => P.mul (liftB (v k)) (g k)) r (Nat.le_refl r))) = _
    rw [hpi_del_sum, hliftB]
  have hΦ_surj : ∀ z : Conormal P g, ∃ v : Fin r → B.Carrier, Φ v = z := by
    intro z
    refine @Quot.ind _ _ (fun z => ∃ v : Fin r → B.Carrier, Φ v = z) (fun ⟨x, ⟨c, hx⟩⟩ => ?_) z
    refine ⟨fun j => π.toFun (c j), ?_⟩
    rw [hΦ_pi]
    have heq : (⟨finSumR P (fun j => P.mul (c j) (g j)) r (Nat.le_refl r), ⟨c, rfl⟩⟩ :
        { z : P.Carrier // InIdeal P g z }) = ⟨x, ⟨c, hx⟩⟩ := Subtype.ext hx.symm
    exact congrArg (Quot.mk (ModJ2Rel P g)) heq
  have hd_inj : ∀ z1 z2 : Conormal P g, d z1 = d z2 → z1 = z2 := by
    intro z1 z2 hdz
    rcases hΦ_surj z1 with ⟨v1, rfl⟩
    rcases hΦ_surj z2 with ⟨v2, rfl⟩
    have hv : v1 = v2 := by
      funext j
      have hj := congrFun hdz j
      rw [hd_Φ, hd_Φ] at hj
      apply eq_of_sub_eq_zero_r B
      apply hnzd
      unfold rSub
      rw [B.left_distrib, mul_neg_r, B.mul_comm (π.toFun (ι.toFun f0)) (v1 j),
          B.mul_comm (π.toFun (ι.toFun f0)) (v2 j), hj, add_right_neg_r]
    rw [hv]
  have hΦ_inj : ∀ v1 v2 : Fin r → B.Carrier, Φ v1 = Φ v2 → v1 = v2 := by
    intro v1 v2 h
    funext j
    have hj := congrFun (congrArg d h) j
    rw [hd_Φ, hd_Φ] at hj
    apply eq_of_sub_eq_zero_r B
    apply hnzd
    unfold rSub
    rw [B.left_distrib, mul_neg_r, B.mul_comm (π.toFun (ι.toFun f0)) (v1 j),
        B.mul_comm (π.toFun (ι.toFun f0)) (v2 j), hj, add_right_neg_r]
  -- Exactness of ModElemRel: mkModElem B u x = mkModElem B u 0 → ∃ q, x = q * u
  let u := π.toFun (ι.toFun f0)
  have hmod_zero : ∀ x : B.Carrier,
      mkModElem B u x = mkModElem B u B.zero → ∃ q : B.Carrier, x = B.mul q u := by
    intro x hx
    let Pdiv : ModElem B u → Prop :=
      Quot.lift (fun y => ∃ q : B.Carrier, y = B.mul q u) (by
        intro a b ⟨q, hq⟩
        apply propext
        constructor
        · rintro ⟨qa, hqa⟩
          refine ⟨rSub B qa q, ?_⟩
          have h2 : b = B.add a (B.neg (rSub B a b)) := by
            unfold rSub; rw [neg_add_r, neg_neg_r, ← B.add_assoc, add_right_neg_r, B.zero_add]
          rw [h2, hq, hqa]
          unfold rSub; rw [right_distrib_r, neg_mul_r]
        · rintro ⟨qb, hqb⟩
          refine ⟨B.add qb q, ?_⟩
          have h2 : a = B.add b (rSub B a b) := by
            unfold rSub; rw [B.add_comm a (B.neg b), ← B.add_assoc, add_right_neg_r, B.zero_add]
          rw [h2, hq, hqb, right_distrib_r])
    have h0 : Pdiv (mkModElem B u B.zero) := ⟨B.zero, (zero_mul_r B u).symm⟩
    rw [← hx] at h0
    exact h0
  refine ⟨⟨Φ, hΦ_pi, hΦ_inj, hΦ_surj⟩, ⟨d, fun _ _ _ => rfl, hd_inj, ?_, ?_, ?_⟩⟩
  · -- q ∘ d = 0
    intro z
    rcases hΦ_surj z with ⟨v, rfl⟩
    funext j
    dsimp only [coordQuot]
    rw [hd_Φ]
    apply Quot.sound
    exact ⟨v j, sub_zero_r B _⟩
  · -- q surjective
    intro w
    have hrep : ∀ j : Fin r, ∃ b : B.Carrier, mkModElem B u b = w j :=
      fun j => Quot.exists_rep (w j)
    refine ⟨fun j => Classical.choose (hrep j), ?_⟩
    funext j
    exact Classical.choose_spec (hrep j)
  · -- ker q = im d
    intro v
    constructor
    · intro hv
      have hdiv : ∀ j : Fin r, ∃ q : B.Carrier, v j = B.mul q u :=
        fun j => hmod_zero (v j) (congrFun hv j)
      refine ⟨Φ (fun j => Classical.choose (hdiv j)), ?_⟩
      funext j
      rw [hd_Φ]
      exact (Classical.choose_spec (hdiv j)).symm
    · rintro ⟨z, rfl⟩
      rcases hΦ_surj z with ⟨q, rfl⟩
      funext j
      dsimp only [coordQuot]
      rw [hd_Φ]
      apply Quot.sound
      exact ⟨q j, sub_zero_r B _⟩

/-! ## Generic `PolyOver R` Commutative Ring -/

private def finSumR_nat (R : CommRingData) (f : Nat → R.Carrier) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (finSumR_nat R f n) (f n)

private lemma finSumR_nat_congr (R : CommRingData) (f g : Nat → R.Carrier)
    (n : Nat) (h : ∀ k, k < n → f k = g k) :
    finSumR_nat R f n = finSumR_nat R g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSumR_nat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma finSumR_nat_zero (R : CommRingData) (n : Nat) :
    finSumR_nat R (fun _ => R.zero) n = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [finSumR_nat]; rw [ih, R.zero_add]

private lemma finSumR_nat_add (R : CommRingData) (f g : Nat → R.Carrier) (n : Nat) :
    finSumR_nat R (fun k => R.add (f k) (g k)) n =
      R.add (finSumR_nat R f n) (finSumR_nat R g n) := by
  induction n with
  | zero => symm; exact R.zero_add R.zero
  | succ n ih =>
    dsimp only [finSumR_nat]
    rw [ih, R.add_assoc, ← R.add_assoc (finSumR_nat R g n),
        R.add_comm (finSumR_nat R g n) (f n), R.add_assoc (f n), ← R.add_assoc]

private lemma finSumR_nat_mul_left (R : CommRingData) (a : R.Carrier) (f : Nat → R.Carrier) (n : Nat) :
    finSumR_nat R (fun k => R.mul a (f k)) n = R.mul a (finSumR_nat R f n) := by
  induction n with
  | zero => symm; exact mul_zero_r R a
  | succ n ih => dsimp only [finSumR_nat]; rw [ih, R.left_distrib]

private lemma finSumR_nat_mul_right (R : CommRingData) (f : Nat → R.Carrier) (a : R.Carrier) (n : Nat) :
    finSumR_nat R (fun k => R.mul (f k) a) n = R.mul (finSumR_nat R f n) a := by
  induction n with
  | zero => symm; exact zero_mul_r R a
  | succ n ih => dsimp only [finSumR_nat]; rw [ih, right_distrib_r]

private lemma finSumR_nat_single (R : CommRingData) (j : Nat) (a : R.Carrier) (n : Nat) :
    finSumR_nat R (fun k => if k = j then a else R.zero) n = if j < n then a else R.zero := by
  induction n with
  | zero =>
    dsimp only [finSumR_nat]
    rw [if_neg (Nat.not_lt_zero _)]
  | succ n ih =>
    dsimp only [finSumR_nat]
    rw [ih]
    by_cases hlt : j < n
    · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg (by omega), add_zero_r]
    · by_cases heq : j = n
      · subst heq; rw [if_neg hlt, if_pos (Nat.lt_succ_self _), if_pos rfl, R.zero_add]
      · rw [if_neg hlt, if_neg (by omega), if_neg (by omega), R.zero_add]

private lemma finSumR_nat_rev (R : CommRingData) (f : Nat → R.Carrier) (n : Nat) :
    finSumR_nat R (fun k => f (n - k)) (n + 1) = finSumR_nat R f (n + 1) := by
  -- Prove by induction on m: ∑_{k < m} f (n - k) = ∑_{k < m} f (n - m + 1 + k) ... simpler:
  have hshift : ∀ (m : Nat) (g : Nat → R.Carrier),
      finSumR_nat R g (m + 1) = R.add (g 0) (finSumR_nat R (fun k => g (k + 1)) m) := by
    intro m g
    induction m with
    | zero => dsimp only [finSumR_nat]; rw [R.zero_add, add_zero_r]
    | succ m ih =>
      dsimp only [finSumR_nat] at ih ⊢
      rw [ih, R.add_assoc]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [hshift (n + 1) (fun k => f (n + 1 - k))]
    have h1 : finSumR_nat R (fun k => f (n + 1 - (k + 1))) (n + 1) =
        finSumR_nat R (fun k => f (n - k)) (n + 1) := by
      apply finSumR_nat_congr; intro k _; congr 1; omega
    rw [h1, ih f, R.add_comm]
    rfl

private lemma finSumR_nat_swap_tri (R : CommRingData) (F : Nat → Nat → R.Carrier) (n : Nat) :
    finSumR_nat R (fun i => finSumR_nat R (fun j => F i j) (i + 1)) (n + 1) =
    finSumR_nat R (fun j => finSumR_nat R (fun i => F (j + i) j) (n - j + 1)) (n + 1) := by
  induction n with
  | zero => dsimp only [finSumR_nat]; rfl
  | succ n ih =>
    change R.add (finSumR_nat R (fun i => finSumR_nat R (fun j => F i j) (i + 1)) (n + 1))
                 (finSumR_nat R (fun j => F (n + 1) j) (n + 2)) =
           R.add (finSumR_nat R (fun j => finSumR_nat R (fun i => F (j + i) j) (n + 1 - j + 1)) (n + 1))
                 (finSumR_nat R (fun i => F (n + 1 + i) (n + 1)) (n + 1 - (n + 1) + 1))
    rw [ih]
    have h1 : finSumR_nat R (fun j => finSumR_nat R (fun i => F (j + i) j) (n + 1 - j + 1)) (n + 1) =
        R.add (finSumR_nat R (fun j => finSumR_nat R (fun i => F (j + i) j) (n - j + 1)) (n + 1))
              (finSumR_nat R (fun j => F (n + 1) j) (n + 1)) := by
      rw [← finSumR_nat_add]
      apply finSumR_nat_congr
      intro j hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      change finSumR_nat R (fun i => F (j + i) j) ((n - j + 1) + 1) = _
      dsimp only [finSumR_nat]
      have hadd : j + (n - j + 1) = n + 1 := by omega
      rw [hadd]
    rw [h1, R.add_assoc]
    congr 1
    change R.add (finSumR_nat R (fun j => F (n + 1) j) (n + 1)) (F (n + 1) (n + 1)) = _
    congr 1
    have h0 : n + 1 - (n + 1) = 0 := Nat.sub_self _
    rw [h0]
    dsimp only [finSumR_nat]
    rw [R.zero_add]

private lemma polyOver_ext {R : CommRingData} {p q : PolyOver R}
    (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  congr; funext i; exact h i

private def polyZero (R : CommRingData) : PolyOver R where
  coeff := fun _ => R.zero
  bound := ⟨0, fun _ _ => rfl⟩

private def polyOne (R : CommRingData) : PolyOver R where
  coeff := fun i => if i = 0 then R.one else R.zero
  bound := ⟨1, fun i hi => by simp [show i ≠ 0 by omega]⟩

private def polyC (R : CommRingData) (a : R.Carrier) : PolyOver R where
  coeff := fun i => if i = 0 then a else R.zero
  bound := ⟨1, fun i hi => by simp [show i ≠ 0 by omega]⟩

private def polyX (R : CommRingData) : PolyOver R where
  coeff := fun i => if i = 1 then R.one else R.zero
  bound := ⟨2, fun i hi => by simp [show i ≠ 1 by omega]⟩

private def polyAdd (R : CommRingData) (p q : PolyOver R) : PolyOver R where
  coeff := fun i => R.add (p.coeff i) (q.coeff i)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    rw [hp i (by omega), hq i (by omega), R.zero_add]

private def polyNeg (R : CommRingData) (p : PolyOver R) : PolyOver R where
  coeff := fun i => R.neg (p.coeff i)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, neg_zero_r]

private def polyMul (R : CommRingData) (p q : PolyOver R) : PolyOver R where
  coeff := fun i => finSumR_nat R (fun k => R.mul (p.coeff k) (q.coeff (i - k))) (i + 1)
  bound := by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun i hi => ?_⟩
    have hzero : finSumR_nat R (fun k => R.mul (p.coeff k) (q.coeff (i - k))) (i + 1) =
        finSumR_nat R (fun _ => R.zero) (i + 1) := by
      apply finSumR_nat_congr
      intro k hk
      by_cases h1 : Np ≤ k
      · rw [hp k h1, zero_mul_r]
      · rw [hq (i - k) (by omega), mul_zero_r]
    rw [hzero, finSumR_nat_zero]

private abbrev polyOverRing (R : CommRingData) : CommRingData where
  Carrier := PolyOver R
  zero := polyZero R
  one := polyOne R
  add := polyAdd R
  neg := polyNeg R
  mul := polyMul R
  add_assoc := fun a b c => polyOver_ext fun i => R.add_assoc _ _ _
  add_comm := fun a b => polyOver_ext fun i => R.add_comm _ _
  zero_add := fun a => polyOver_ext fun i => R.zero_add _
  add_left_neg := fun a => polyOver_ext fun i => R.add_left_neg _
  mul_assoc := fun a b c => polyOver_ext fun n => by
    dsimp only [polyMul]
    have hL : finSumR_nat R (fun i =>
        R.mul (finSumR_nat R (fun j => R.mul (a.coeff j) (b.coeff (i - j))) (i + 1)) (c.coeff (n - i))) (n + 1) =
        finSumR_nat R (fun i => finSumR_nat R (fun j =>
          R.mul (a.coeff j) (R.mul (b.coeff (i - j)) (c.coeff (n - i)))) (i + 1)) (n + 1) := by
      apply finSumR_nat_congr; intro i _
      rw [← finSumR_nat_mul_right]
      apply finSumR_nat_congr; intro j _; exact R.mul_assoc _ _ _
    rw [hL, finSumR_nat_swap_tri]
    apply finSumR_nat_congr; intro j hj
    rw [← finSumR_nat_mul_left]
    apply finSumR_nat_congr; intro i hi
    congr 1; congr 1
    · congr 1; omega
    · congr 1; omega
  mul_comm := fun a b => polyOver_ext fun n => by
    dsimp only [polyMul]
    rw [← finSumR_nat_rev R (fun k => R.mul (a.coeff k) (b.coeff (n - k))) n]
    apply finSumR_nat_congr; intro k hk
    rw [R.mul_comm]
    congr 1; congr 1; omega
  one_mul := fun a => polyOver_ext fun n => by
    dsimp only [polyMul, polyOne]
    have h1 : finSumR_nat R (fun k => R.mul (if k = 0 then R.one else R.zero) (a.coeff (n - k))) (n + 1) =
        finSumR_nat R (fun k => if k = 0 then a.coeff n else R.zero) (n + 1) := by
      apply finSumR_nat_congr; intro k _
      by_cases h : k = 0
      · subst h; rw [if_pos rfl, if_pos rfl, R.one_mul, Nat.sub_zero]
      · rw [if_neg h, if_neg h, zero_mul_r]
    rw [h1, finSumR_nat_single, if_pos (Nat.zero_lt_succ n)]
  left_distrib := fun a b c => polyOver_ext fun n => by
    dsimp only [polyMul, polyAdd]
    rw [← finSumR_nat_add]
    apply finSumR_nat_congr; intro k _
    exact R.left_distrib _ _ _

/-! ## Concrete Rings `IntPoly`, `CuspRing`, `NodeRing` -/

private lemma intPoly_ext {p q : IntPoly} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q
  congr; funext i; exact h i

private abbrev intRingData : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

private lemma intFinSum_eq_finSumR_nat (g : Nat → Int) (n : Nat) :
    intFinSum g n = finSumR_nat intRingData g n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [intFinSum, finSumR_nat]; rw [ih]

private def toPolyOverInt (p : IntPoly) : PolyOver intRingData := ⟨p.coeff, p.bound⟩
private def ofPolyOverInt (p : PolyOver intRingData) : IntPoly := ⟨p.coeff, p.bound⟩

private lemma toPolyOverInt_mul (p q : IntPoly) :
    toPolyOverInt (intPolyMul p q) = polyMul intRingData (toPolyOverInt p) (toPolyOverInt q) :=
  polyOver_ext fun i => intFinSum_eq_finSumR_nat _ (i + 1)

private abbrev intPolyRing : CommRingData where
  Carrier := IntPoly
  zero := intPolyZero
  one := intPolyOne
  add := intPolyAdd
  neg := intPolyNeg
  mul := intPolyMul
  add_assoc := fun a b c => intPoly_ext fun i => Int.add_assoc _ _ _
  add_comm := fun a b => intPoly_ext fun i => Int.add_comm _ _
  zero_add := fun a => intPoly_ext fun i => Int.zero_add _
  add_left_neg := fun a => intPoly_ext fun i => Int.add_left_neg _
  mul_assoc := fun a b c => by
    have h := (polyOverRing intRingData).mul_assoc (toPolyOverInt a) (toPolyOverInt b) (toPolyOverInt c)
    exact intPoly_ext fun i => by
      have hi := congrArg (fun p : PolyOver intRingData => p.coeff i) h
      dsimp only [polyOverRing] at hi
      rw [← toPolyOverInt_mul, ← toPolyOverInt_mul, ← toPolyOverInt_mul, ← toPolyOverInt_mul] at hi
      exact hi
  mul_comm := fun a b => by
    have h := (polyOverRing intRingData).mul_comm (toPolyOverInt a) (toPolyOverInt b)
    exact intPoly_ext fun i => by
      have hi := congrArg (fun p : PolyOver intRingData => p.coeff i) h
      dsimp only [polyOverRing] at hi
      rw [← toPolyOverInt_mul, ← toPolyOverInt_mul] at hi
      exact hi
  one_mul := fun a => by
    have h := (polyOverRing intRingData).one_mul (toPolyOverInt a)
    exact intPoly_ext fun i => by
      have hi := congrArg (fun p : PolyOver intRingData => p.coeff i) h
      dsimp only [polyOverRing] at hi
      change (polyMul intRingData (toPolyOverInt intPolyOne) (toPolyOverInt a)).coeff i = a.coeff i at hi
      rw [← toPolyOverInt_mul] at hi
      exact hi
  left_distrib := fun a b c => by
    have h := (polyOverRing intRingData).left_distrib (toPolyOverInt a) (toPolyOverInt b) (toPolyOverInt c)
    exact intPoly_ext fun i => by
      have hi := congrArg (fun p : PolyOver intRingData => p.coeff i) h
      dsimp only [polyOverRing] at hi
      change (polyMul intRingData (toPolyOverInt a) (toPolyOverInt (intPolyAdd b c))).coeff i =
        (polyAdd intRingData (polyMul intRingData (toPolyOverInt a) (toPolyOverInt b))
          (polyMul intRingData (toPolyOverInt a) (toPolyOverInt c))).coeff i at hi
      rw [← toPolyOverInt_mul, ← toPolyOverInt_mul, ← toPolyOverInt_mul] at hi
      exact hi

private lemma intPolyShift3_add (p q : IntPoly) :
    intPolyShift3 (intPolyAdd p q) = intPolyAdd (intPolyShift3 p) (intPolyShift3 q) :=
  intPoly_ext fun i => by
    dsimp only [intPolyShift3, intPolyAdd]
    by_cases h : 3 ≤ i <;> simp [h]

private lemma intFinSum_zero_of (f : Nat → Int) (n : Nat) (h : ∀ k, k < n → f k = 0) :
    intFinSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [intFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

private lemma intFinSum_congr (f g : Nat → Int) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    intFinSum f n = intFinSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [intFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private lemma intPolyShift3_mul_left (p q : IntPoly) :
    intPolyMul (intPolyShift3 p) q = intPolyShift3 (intPolyMul p q) :=
  intPoly_ext fun i => by
    dsimp only [intPolyShift3, intPolyMul]
    by_cases h3 : 3 ≤ i
    · rw [if_pos h3]
      have hsplit : ∀ (m : Nat) (f : Nat → Int),
          intFinSum f (m + 3) = intFinSum f 3 + intFinSum (fun k => f (k + 3)) m := by
        intro m f
        induction m with
        | zero => dsimp only [intFinSum]; exact (Int.add_zero _).symm
        | succ m ih =>
          change intFinSum f (m + 3) + f (m + 3) = _
          rw [ih, Int.add_assoc]; rfl
      have hi : i + 1 = (i - 3 + 1) + 3 := by omega
      rw [hi, hsplit]
      have h0 : intFinSum (fun k => (if 3 ≤ k then p.coeff (k - 3) else 0) * q.coeff (i - k)) 3 = 0 := by
        apply intFinSum_zero_of; intro k hk
        rw [if_neg (by omega), Int.zero_mul]
      rw [h0, Int.zero_add]
      apply intFinSum_congr; intro k _
      rw [if_pos (by omega)]
      congr 1 <;> congr 1 <;> omega
    · rw [if_neg h3]
      apply intFinSum_zero_of; intro k hk
      rw [if_neg (by omega), Int.zero_mul]

private lemma intPolyAdd_assoc (a b c : IntPoly) : intPolyAdd (intPolyAdd a b) c = intPolyAdd a (intPolyAdd b c) := intPolyRing.add_assoc a b c
private lemma intPolyAdd_comm (a b : IntPoly) : intPolyAdd a b = intPolyAdd b a := intPolyRing.add_comm a b
private lemma intPolyAdd_zero (a : IntPoly) : intPolyAdd a intPolyZero = a := add_zero_r intPolyRing a
private lemma intPolyMul_assoc (a b c : IntPoly) : intPolyMul (intPolyMul a b) c = intPolyMul a (intPolyMul b c) := intPolyRing.mul_assoc a b c
private lemma intPolyMul_comm (a b : IntPoly) : intPolyMul a b = intPolyMul b a := intPolyRing.mul_comm a b
private lemma intPolyOne_mul (a : IntPoly) : intPolyMul intPolyOne a = a := intPolyRing.one_mul a
private lemma intPolyZero_mul (a : IntPoly) : intPolyMul intPolyZero a = intPolyZero := zero_mul_r intPolyRing a
private lemma intPolyLeft_distrib (a b c : IntPoly) : intPolyMul a (intPolyAdd b c) = intPolyAdd (intPolyMul a b) (intPolyMul a c) := intPolyRing.left_distrib a b c
private lemma intPolyRight_distrib (a b c : IntPoly) : intPolyMul (intPolyAdd a b) c = intPolyAdd (intPolyMul a c) (intPolyMul b c) := right_distrib_r intPolyRing a b c

private lemma intPolyShift3_mul_right (p q : IntPoly) :
    intPolyMul p (intPolyShift3 q) = intPolyShift3 (intPolyMul p q) := by
  rw [intPolyMul_comm, intPolyShift3_mul_left, intPolyMul_comm]

private lemma cuspRing_ext {a b : CuspRing} (h0 : a.p0 = b.p0) (h1 : a.p1 = b.p1) : a = b := by
  cases a; cases b; congr

private def cuspRingData : CommRingData where
  Carrier := CuspRing
  zero := cuspZero
  one := cuspOne
  add := cuspAdd
  neg := cuspNeg
  mul := cuspMul
  add_assoc := fun a b c => cuspRing_ext (intPolyRing.add_assoc _ _ _) (intPolyRing.add_assoc _ _ _)
  add_comm := fun a b => cuspRing_ext (intPolyRing.add_comm _ _) (intPolyRing.add_comm _ _)
  zero_add := fun a => cuspRing_ext (intPolyRing.zero_add _) (intPolyRing.zero_add _)
  add_left_neg := fun a => cuspRing_ext (intPolyRing.add_left_neg _) (intPolyRing.add_left_neg _)
  mul_assoc := fun a b c => by
    apply cuspRing_ext <;> dsimp only [cuspMul]
    · rw [intPolyRight_distrib, intPolyLeft_distrib, intPolyLeft_distrib,
          intPolyRight_distrib, intPolyShift3_add, intPolyShift3_add,
          intPolyShift3_mul_left, intPolyShift3_mul_right,
          intPolyMul_assoc, intPolyMul_assoc, intPolyMul_assoc, intPolyMul_assoc,
          intPolyAdd_assoc, intPolyAdd_assoc]
      congr 1
      rw [← intPolyAdd_assoc, intPolyAdd_comm (intPolyShift3 _), intPolyAdd_assoc]
      congr 1
      exact intPolyAdd_comm _ _
    · rw [intPolyRight_distrib, intPolyRight_distrib,
          intPolyLeft_distrib, intPolyLeft_distrib,
          intPolyShift3_mul_left, intPolyShift3_mul_right,
          intPolyMul_assoc, intPolyMul_assoc, intPolyMul_assoc, intPolyMul_assoc,
          intPolyAdd_assoc, intPolyAdd_assoc]
      congr 1
      rw [← intPolyAdd_assoc, intPolyAdd_comm (intPolyMul a.p1 _), intPolyAdd_assoc]
      rw [← intPolyAdd_assoc, intPolyAdd_comm (intPolyShift3 _), intPolyAdd_assoc]
  mul_comm := fun a b => by
    apply cuspRing_ext <;> dsimp only [cuspMul]
    · rw [intPolyMul_comm a.p0 b.p0, intPolyMul_comm a.p1 b.p1]
    · rw [intPolyMul_comm a.p0 b.p1, intPolyMul_comm a.p1 b.p0, intPolyAdd_comm]
  one_mul := fun a => by
    apply cuspRing_ext <;> dsimp only [cuspMul, cuspOne]
    · rw [intPolyOne_mul, intPolyZero_mul]
      have hz : intPolyShift3 intPolyZero = intPolyZero := intPoly_ext fun i => by
        dsimp only [intPolyShift3, intPolyZero]; split <;> rfl
      rw [hz, intPolyAdd_zero]
    · rw [intPolyOne_mul, intPolyZero_mul, intPolyAdd_zero]
  left_distrib := fun a b c => by
    apply cuspRing_ext <;> dsimp only [cuspMul, cuspAdd]
    · rw [intPolyLeft_distrib, intPolyLeft_distrib, intPolyShift3_add,
          intPolyAdd_assoc, ← intPolyAdd_assoc (intPolyMul a.p0 c.p0),
          intPolyAdd_comm (intPolyMul a.p0 c.p0), intPolyAdd_assoc, ← intPolyAdd_assoc]
    · rw [intPolyLeft_distrib, intPolyLeft_distrib,
          intPolyAdd_assoc, ← intPolyAdd_assoc (intPolyMul a.p0 c.p1),
          intPolyAdd_comm (intPolyMul a.p0 c.p1), intPolyAdd_assoc, ← intPolyAdd_assoc]

/-! ## Part 2: Concrete Singular 3-Fold Blowup Witness -/

private lemma cusp_u2_eq_v3 : cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV) := by
  have h00 : intPolyMul intPolyZero intPolyZero = intPolyZero :=
    intPoly_ext fun i => intFinSum_zero_of _ _ (fun _ _ => rfl)
  have h11 : intPolyMul intPolyOne intPolyOne = intPolyOne := intPolyOne_mul intPolyOne
  have hsh0 : intPolyShift3 intPolyZero = intPolyZero :=
    intPoly_ext fun i => by dsimp only [intPolyShift3, intPolyZero]; split <;> rfl
  have hx0 : intPolyMul intPolyX intPolyZero = intPolyZero :=
    intPoly_ext fun i => intFinSum_zero_of _ _ (fun _ _ => Int.mul_zero _)
  have h0x : intPolyMul intPolyZero intPolyX = intPolyZero :=
    intPoly_ext fun i => intFinSum_zero_of _ _ (fun _ _ => Int.zero_mul _)
  have h0add : ∀ p : IntPoly, intPolyAdd intPolyZero p = p := intPolyRing.zero_add
  have hxx : ∀ p : IntPoly, ∀ i, (intPolyMul intPolyX p).coeff i = if 1 ≤ i then p.coeff (i - 1) else 0 := by
    intro p i
    dsimp only [intPolyMul, intPolyX]
    have h1 : intFinSum (fun k => (if k = 1 then (1 : Int) else 0) * p.coeff (i - k)) (i + 1) =
        finSumR_nat intRingData (fun k => if k = 1 then p.coeff (i - 1) else intRingData.zero) (i + 1) := by
      rw [intFinSum_eq_finSumR_nat]
      apply finSumR_nat_congr; intro k _
      by_cases hk : k = 1
      · subst hk; rw [if_pos rfl, if_pos rfl, Int.one_mul]
      · rw [if_neg hk, if_neg hk, Int.zero_mul]
    rw [h1, finSumR_nat_single]
    by_cases h : 1 ≤ i
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  apply cuspRing_ext
  · dsimp only [cuspMul, cuspU, cuspV]
    rw [h00, h11, hsh0, intPolyAdd_zero, h0add, hx0, h0x, intPolyAdd_zero, h00, hsh0, intPolyAdd_zero]
    apply intPoly_ext; intro i
    rw [hxx, hxx]
    dsimp only [intPolyShift3, intPolyOne, intPolyX]
    by_cases h3 : i = 3
    · subst h3; rfl
    · have hL : (if 3 ≤ i then if i - 3 = 0 then (1 : Int) else 0 else 0) = 0 := by
        by_cases h : 3 ≤ i
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg h]
      have hR : (if 1 ≤ i then if 1 ≤ i - 1 then if i - 1 - 1 = 1 then (1 : Int) else 0 else 0 else 0) = 0 := by
        by_cases h1 : 1 ≤ i
        · rw [if_pos h1]
          by_cases h2 : 1 ≤ i - 1
          · rw [if_pos h2, if_neg (by omega)]
          · rw [if_neg h2]
        · rw [if_neg h1]
      rw [hL, hR]
  · dsimp only [cuspMul, cuspU, cuspV]
    rw [intPolyZero_mul, intPolyOne_mul, hx0, h0x, intPolyAdd_zero, hx0, intPolyZero_mul, intPolyAdd_zero]

private lemma cusp_not_principal (g : CuspRing)
    (hmem : ∃ a b : CuspRing, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV))
    (hu : ∃ q1 : CuspRing, cuspU = cuspMul q1 g)
    (hv : ∃ q2 : CuspRing, cuspV = cuspMul q2 g) : False := by
  rcases hmem with ⟨a, b, hg_def⟩
  rcases hu with ⟨q1, hq1⟩
  rcases hv with ⟨q2, hq2⟩
  -- Constant term of g.p0 is 0
  have hg0 : g.p0.coeff 0 = 0 := by
    rw [hg_def]
    dsimp only [cuspAdd, cuspMul, cuspU, cuspV, intPolyAdd, intPolyMul, intPolyShift3,
                intPolyZero, intPolyOne, intPolyX, intFinSum]
    simp
  -- From u = q1 * g at (p1, coeff 0): q1.p0.coeff 0 * g.p1.coeff 0 = 1
  have hu0 := congrArg (fun c : CuspRing => c.p1.coeff 0) hq1
  dsimp only [cuspU, cuspMul, intPolyAdd, intPolyMul, intPolyOne, intFinSum] at hu0
  rw [hg0] at hu0
  -- From v = q2 * g at (p0, coeff 1): q2.p0.coeff 0 * g.p0.coeff 1 = 1
  have hv1 := congrArg (fun c : CuspRing => c.p0.coeff 1) hq2
  dsimp only [cuspV, cuspMul, intPolyAdd, intPolyMul, intPolyShift3, intPolyX, intFinSum] at hv1
  rw [hg0] at hv1
  -- From v = q2 * g at (p1, coeff 0): q2.p0.coeff 0 * g.p1.coeff 0 = 0
  have hv0 := congrArg (fun c : CuspRing => c.p1.coeff 0) hq2
  dsimp only [cuspV, cuspMul, intPolyAdd, intPolyMul, intPolyZero, intFinSum] at hv0
  rw [hg0] at hv0
  -- Now q1.p0.coeff 0 * g.p1.coeff 0 = 1, q2.p0.coeff 0 * g.p0.coeff 1 = 1, q2.p0.coeff 0 * g.p1.coeff 0 = 0
  have h1 : q1.p0.coeff 0 * g.p1.coeff 0 = 1 := by simp at hu0; omega
  have h2 : q2.p0.coeff 0 * g.p0.coeff 1 = 1 := by simp at hv1; omega
  have h3 : q2.p0.coeff 0 * g.p1.coeff 0 = 0 := by simp at hv0; omega
  have h4 : (q2.p0.coeff 0 * g.p1.coeff 0) * (q1.p0.coeff 0 * g.p0.coeff 1) = 0 := by
    rw [h3, Int.zero_mul]
  have h5 : (q2.p0.coeff 0 * g.p1.coeff 0) * (q1.p0.coeff 0 * g.p0.coeff 1) =
      (q1.p0.coeff 0 * g.p1.coeff 0) * (q2.p0.coeff 0 * g.p0.coeff 1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (g.p1.coeff 0), Int.mul_comm (g.p1.coeff 0),
        Int.mul_assoc, ← Int.mul_assoc (q2.p0.coeff 0), Int.mul_comm (q2.p0.coeff 0),
        Int.mul_assoc (q1.p0.coeff 0), ← Int.mul_assoc (q2.p0.coeff 0),
        Int.mul_comm (q2.p0.coeff 0), Int.mul_assoc, ← Int.mul_assoc]
  rw [h5, h1, h2] at h4
  omega

/-- Natural-number scalar multiplication `n • a` in `R`. -/
private def natSmulR (R : CommRingData) : Nat → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | n + 1, a => R.add (natSmulR R n a) a

private lemma natSmulR_zero (R : CommRingData) (n : Nat) : natSmulR R n R.zero = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [natSmulR]; rw [ih, R.zero_add]

private lemma natSmulR_add (R : CommRingData) (n : Nat) (a b : R.Carrier) :
    natSmulR R n (R.add a b) = R.add (natSmulR R n a) (natSmulR R n b) := by
  induction n with
  | zero => symm; exact R.zero_add R.zero
  | succ n ih =>
    dsimp only [natSmulR]
    rw [ih, R.add_assoc, ← R.add_assoc (natSmulR R n b), R.add_comm (natSmulR R n b) a,
        R.add_assoc a, ← R.add_assoc]

private lemma natSmulR_add_nat (R : CommRingData) (m n : Nat) (a : R.Carrier) :
    natSmulR R (m + n) a = R.add (natSmulR R m a) (natSmulR R n a) := by
  induction n with
  | zero => symm; exact add_zero_r R _
  | succ n ih =>
    change natSmulR R ((m + n) + 1) a = _
    dsimp only [natSmulR]
    rw [ih, R.add_assoc]

private lemma natSmulR_mul_right (R : CommRingData) (n : Nat) (a b : R.Carrier) :
    R.mul (natSmulR R n a) b = natSmulR R n (R.mul a b) := by
  induction n with
  | zero => exact zero_mul_r R b
  | succ n ih => dsimp only [natSmulR]; rw [right_distrib_r, ih]

private lemma natSmulR_mul_left (R : CommRingData) (n : Nat) (a b : R.Carrier) :
    R.mul a (natSmulR R n b) = natSmulR R n (R.mul a b) := by
  rw [R.mul_comm, natSmulR_mul_right, R.mul_comm]

/-- Constant polynomial hom `R → R[x]`. -/
private def polyCHom (R : CommRingData) : RingHomData R (polyOverRing R) where
  toFun := polyC R
  map_zero := polyOver_ext fun i => by dsimp only [polyC, polyOverRing, polyZero]; split <;> rfl
  map_one := rfl
  map_add := fun a b => polyOver_ext fun i => by
    dsimp only [polyC, polyOverRing, polyAdd]
    by_cases h : i = 0
    · simp [h]
    · simp [h, R.zero_add]
  map_mul := fun a b => polyOver_ext fun i => by
    dsimp only [polyC, polyOverRing, polyMul]
    have h1 : finSumR_nat R (fun k => R.mul (if k = 0 then a else R.zero) (if i - k = 0 then b else R.zero)) (i + 1) =
        finSumR_nat R (fun k => if k = 0 then (if i = 0 then R.mul a b else R.zero) else R.zero) (i + 1) := by
      apply finSumR_nat_congr; intro k _
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte, Nat.sub_zero]
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi, mul_zero_r]
      · simp [hk, zero_mul_r]
    rw [h1, finSumR_nat_single, if_pos (Nat.zero_lt_succ i)]

/-- Formal derivative `d/dx` on `PolyOver R`. -/
private def polyDeriv (R : CommRingData) : Derivation R (polyOverRing R) (polyCHom R) where
  toFun := fun p =>
    { coeff := fun i => natSmulR R (i + 1) (p.coeff (i + 1))
      bound := by
        rcases p.bound with ⟨N, hN⟩
        refine ⟨N, fun i hi => ?_⟩
        rw [hN (i + 1) (by omega), natSmulR_zero] }
  map_add := fun p q => polyOver_ext fun i => natSmulR_add R (i + 1) _ _
  leibniz := fun p q => polyOver_ext fun n => by
    dsimp only [polyOverRing, polyMul, polyAdd]
    -- LHS: (n + 1) • ∑_{k ≤ n+1} p_k q_{n+1-k}
    -- RHS: ∑_{k ≤ n} p_k ((n-k+1) • q_{n-k+1}) + ∑_{k ≤ n} ((k+1) • p_{k+1}) q_{n-k}
    have hL : natSmulR R (n + 1) (finSumR_nat R (fun k => R.mul (p.coeff k) (q.coeff (n + 1 - k))) (n + 2)) =
        finSumR_nat R (fun k => natSmulR R (n + 1) (R.mul (p.coeff k) (q.coeff (n + 1 - k)))) (n + 2) := by
      have hgen : ∀ (m : Nat) (f : Nat → R.Carrier),
          natSmulR R (n + 1) (finSumR_nat R f m) = finSumR_nat R (fun k => natSmulR R (n + 1) (f k)) m := by
        intro m f; induction m with
        | zero => exact natSmulR_zero R (n + 1)
        | succ m ih => dsimp only [finSumR_nat]; rw [natSmulR_add, ih]
      exact hgen (n + 2) _
    rw [hL]
    have hsplit : finSumR_nat R (fun k => natSmulR R (n + 1) (R.mul (p.coeff k) (q.coeff (n + 1 - k)))) (n + 2) =
        R.add (finSumR_nat R (fun k => natSmulR R (n + 1 - k) (R.mul (p.coeff k) (q.coeff (n + 1 - k)))) (n + 2))
              (finSumR_nat R (fun k => natSmulR R k (R.mul (p.coeff k) (q.coeff (n + 1 - k)))) (n + 2)) := by
      rw [← finSumR_nat_add]
      apply finSumR_nat_congr; intro k hk
      have hkn : n + 1 = (n + 1 - k) + k := by omega
      exact (congrArg (fun m => natSmulR R m _) hkn).trans (natSmulR_add_nat R (n + 1 - k) k _)
    rw [hsplit]
    congr 1
    · change R.add (finSumR_nat R (fun k => natSmulR R (n + 1 - k) (R.mul (p.coeff k) (q.coeff (n + 1 - k)))) (n + 1))
          (natSmulR R (n + 1 - (n + 1)) (R.mul (p.coeff (n + 1)) (q.coeff (n + 1 - (n + 1))))) = _
      rw [Nat.sub_self, natSmulR, add_zero_r]
      apply finSumR_nat_congr; intro k hk
      have h1 : n + 1 - k = (n - k) + 1 := by omega
      rw [h1, natSmulR_mul_left]
    · have hshift : ∀ (m : Nat) (f : Nat → R.Carrier),
          finSumR_nat R f (m + 1) = R.add (f 0) (finSumR_nat R (fun k => f (k + 1)) m) := by
        intro m f; induction m with
        | zero => dsimp only [finSumR_nat]; rw [R.zero_add, add_zero_r]
        | succ m ih => dsimp only [finSumR_nat] at ih ⊢; rw [ih, R.add_assoc]
      rw [hshift (n + 1)]
      dsimp only [natSmulR]
      rw [R.zero_add]
      apply finSumR_nat_congr; intro k _
      have h1 : n + 1 - (k + 1) = n - k := by omega
      rw [h1]
      exact (natSmulR_mul_right R (k + 1) (p.coeff (k + 1)) (q.coeff (n - k))).symm
  map_base := fun a => polyOver_ext fun i => by
    dsimp only [polyCHom, polyC, polyOverRing, polyZero]
    rw [if_neg (Nat.succ_ne_zero i), natSmulR_zero]

/-- Multiplication by `polyX R` shifts coefficients by 1. -/
private lemma polyMul_X_coeff (R : CommRingData) (p : PolyOver R) (i : Nat) :
    (polyMul R (polyX R) p).coeff i = if 1 ≤ i then p.coeff (i - 1) else R.zero := by
  dsimp only [polyMul, polyX]
  have h1 : finSumR_nat R (fun k => R.mul (if k = 1 then R.one else R.zero) (p.coeff (i - k))) (i + 1) =
      finSumR_nat R (fun k => if k = 1 then p.coeff (i - 1) else R.zero) (i + 1) := by
    apply finSumR_nat_congr; intro k _
    by_cases hk : k = 1
    · subst hk; rw [if_pos rfl, if_pos rfl, R.one_mul]
    · rw [if_neg hk, if_neg hk, zero_mul_r]
  rw [h1, finSumR_nat_single]
  by_cases h : 1 ≤ i
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- Multiplication by `polyC R a` multiplies each coefficient by `a`. -/
private lemma polyMul_C_coeff (R : CommRingData) (a : R.Carrier) (p : PolyOver R) (i : Nat) :
    (polyMul R (polyC R a) p).coeff i = R.mul a (p.coeff i) := by
  dsimp only [polyMul, polyC]
  have h1 : finSumR_nat R (fun k => R.mul (if k = 0 then a else R.zero) (p.coeff (i - k))) (i + 1) =
      finSumR_nat R (fun k => if k = 0 then R.mul a (p.coeff i) else R.zero) (i + 1) := by
    apply finSumR_nat_congr; intro k _
    by_cases hk : k = 0
    · subst hk; rw [if_pos rfl, if_pos rfl, Nat.sub_zero]
    · rw [if_neg hk, if_neg hk, zero_mul_r]
  rw [h1, finSumR_nat_single, if_pos (Nat.zero_lt_succ i)]

/-- Power `a^n` in `R`. -/
private def powR (R : CommRingData) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (powR R a n) a

private lemma powR_add (R : CommRingData) (a : R.Carrier) (m n : Nat) :
    powR R a (m + n) = R.mul (powR R a m) (powR R a n) := by
  induction n with
  | zero => symm; exact mul_one_r R _
  | succ n ih =>
    change powR R a ((m + n) + 1) = _
    dsimp only [powR]
    rw [ih, R.mul_assoc]

/-- Evaluation `PolyOver R → S` along a ring hom `φ : R → S` at `s : S`. -/
private def polyEval {R S : CommRingData} (φ : RingHomData R S) (s : S.Carrier)
    (p : PolyOver R) (N : Nat) : S.Carrier :=
  finSumR_nat S (fun k => S.mul (φ.toFun (p.coeff k)) (powR S s k)) N

private lemma polyEval_eq_of_bound {R S : CommRingData} (φ : RingHomData R S) (s : S.Carrier)
    (p : PolyOver R) {N M : Nat} (hN : ∀ i, N ≤ i → p.coeff i = R.zero) (hNM : N ≤ M) :
    polyEval φ s p M = polyEval φ s p N := by
  induction M with
  | zero =>
    have h0 : N = 0 := by omega
    subst h0; rfl
  | succ M ih =>
    by_cases h : N ≤ M
    · change S.add (polyEval φ s p M) (S.mul (φ.toFun (p.coeff M)) (powR S s M)) = polyEval φ s p N
      rw [ih h, hN M h, φ.map_zero, zero_mul_r, add_zero_r]
    · have h1 : N = M + 1 := by omega
      subst h1; rfl

private noncomputable def polyEvalHom {R S : CommRingData} (φ : RingHomData R S) (s : S.Carrier) :
    RingHomData (polyOverRing R) S where
  toFun := fun p => polyEval φ s p (Classical.choose p.bound)
  map_zero := by
    have h0 : ∀ i, 0 ≤ i → (polyZero R).coeff i = R.zero := fun _ _ => rfl
    exact polyEval_eq_of_bound φ s (polyZero R) h0 (Nat.zero_le _)
  map_one := by
    dsimp only [polyOverRing]
    have h1 : ∀ i, 1 ≤ i → (polyOne R).coeff i = R.zero := fun i hi => by
      dsimp only [polyOne]; rw [if_neg (by omega)]
    have hbound := Classical.choose_spec (polyOne R).bound
    have heq1 := polyEval_eq_of_bound φ s (polyOne R) hbound (Nat.le_max_left _ 1)
    have heq2 := polyEval_eq_of_bound φ s (polyOne R) h1 (Nat.le_max_right (Classical.choose (polyOne R).bound) 1)
    rw [← heq1, heq2]
    dsimp only [polyEval, finSumR_nat, polyOne, powR]
    rw [if_pos rfl, φ.map_one, S.one_mul, S.zero_add]
  map_add := fun p q => by
    dsimp only [polyOverRing]
    let Np := Classical.choose p.bound
    let Nq := Classical.choose q.bound
    let Npq := Classical.choose (polyAdd R p q).bound
    let M := Np + Nq + Npq
    have hp := polyEval_eq_of_bound φ s p (Classical.choose_spec p.bound) (show Np ≤ M by omega)
    have hq := polyEval_eq_of_bound φ s q (Classical.choose_spec q.bound) (show Nq ≤ M by omega)
    have hpq := polyEval_eq_of_bound φ s (polyAdd R p q) (Classical.choose_spec (polyAdd R p q).bound) (show Npq ≤ M by omega)
    rw [← hp, ← hq, ← hpq]
    dsimp only [polyEval]
    rw [← finSumR_nat_add]
    apply finSumR_nat_congr; intro k _
    dsimp only [polyAdd]; rw [φ.map_add, right_distrib_r]
  map_mul := fun p q => by
    dsimp only [polyOverRing]
    let Np := Classical.choose p.bound
    let Nq := Classical.choose q.bound
    let Npq := Classical.choose (polyMul R p q).bound
    let M := Np + Nq + Npq
    have hp := polyEval_eq_of_bound φ s p (Classical.choose_spec p.bound) (show Np ≤ M + 1 by omega)
    have hq := polyEval_eq_of_bound φ s q (Classical.choose_spec q.bound) (show Nq ≤ M + 1 by omega)
    have hpq := polyEval_eq_of_bound φ s (polyMul R p q) (Classical.choose_spec (polyMul R p q).bound) (show Npq ≤ M + 1 by omega)
    rw [← hp, ← hq, ← hpq]
    dsimp only [polyEval]
    -- LHS: ∑_{i < M+1} φ((p*q)_i) s^i = ∑_{i < M+1} ∑_{j ≤ i} φ(p_j) φ(q_{i-j}) s^i
    have hL : finSumR_nat S (fun i => S.mul (φ.toFun ((polyMul R p q).coeff i)) (powR S s i)) (M + 1) =
        finSumR_nat S (fun i => finSumR_nat S (fun j =>
          S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                (S.mul (φ.toFun (q.coeff (i - j))) (powR S s (i - j)))) (i + 1)) (M + 1) := by
      apply finSumR_nat_congr; intro i _
      dsimp only [polyMul]
      have hhom : ∀ (m : Nat) (f : Nat → R.Carrier),
          φ.toFun (finSumR_nat R f m) = finSumR_nat S (fun k => φ.toFun (f k)) m := by
        intro m f; induction m with
        | zero => exact φ.map_zero
        | succ m ih => dsimp only [finSumR_nat]; rw [φ.map_add, ih]
      rw [hhom, ← finSumR_nat_mul_right]
      apply finSumR_nat_congr; intro j hj
      have hij : i = j + (i - j) := by omega
      rw [φ.map_mul, hij, powR_add, S.mul_assoc, ← S.mul_assoc (φ.toFun (q.coeff _)),
          S.mul_comm (φ.toFun (q.coeff _)) (powR S s j), S.mul_assoc (powR S s j), ← S.mul_assoc,
          Nat.add_sub_cancel_left]
    rw [hL, finSumR_nat_swap_tri]
    rw [← finSumR_nat_mul_right]
    apply finSumR_nat_congr; intro j hj
    rw [← finSumR_nat_mul_left]
    -- Compare ∑_{i < M - j + 1} ... with ∑_{i < M + 1} ... (terms with i ≥ Nq are 0!)
    have htail : finSumR_nat S (fun i =>
        S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
              (S.mul (φ.toFun (q.coeff (j + i - j))) (powR S s (j + i - j)))) (M - j + 1) =
        finSumR_nat S (fun i =>
          S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                (S.mul (φ.toFun (q.coeff i)) (powR S s i))) (M + 1) := by
      have hcongr : finSumR_nat S (fun i =>
          S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                (S.mul (φ.toFun (q.coeff (j + i - j))) (powR S s (j + i - j)))) (M - j + 1) =
          finSumR_nat S (fun i =>
            S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                  (S.mul (φ.toFun (q.coeff i)) (powR S s i))) (M - j + 1) := by
        apply finSumR_nat_congr; intro i _
        rw [Nat.add_sub_cancel_left]
      rw [hcongr]
      by_cases hjp : Np ≤ j
      · have h0 : ∀ n, finSumR_nat S (fun i =>
            S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                  (S.mul (φ.toFun (q.coeff i)) (powR S s i))) n = S.zero := by
          intro n
          have hzero : finSumR_nat S (fun i =>
              S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                    (S.mul (φ.toFun (q.coeff i)) (powR S s i))) n =
              finSumR_nat S (fun _ => S.zero) n := by
            apply finSumR_nat_congr; intro i _
            rw [Classical.choose_spec p.bound j hjp, φ.map_zero, zero_mul_r, zero_mul_r]
          rw [hzero, finSumR_nat_zero]
        rw [h0, h0]
      · -- j < Np, so Nq ≤ M - j + 1
        have hNq : Nq ≤ M - j + 1 := by omega
        have hext : ∀ m, M - j + 1 ≤ m →
            finSumR_nat S (fun i =>
              S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                    (S.mul (φ.toFun (q.coeff i)) (powR S s i))) m =
            finSumR_nat S (fun i =>
              S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                    (S.mul (φ.toFun (q.coeff i)) (powR S s i))) (M - j + 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases h : M - j + 1 ≤ m
            · change S.add (finSumR_nat S (fun i =>
                  S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                        (S.mul (φ.toFun (q.coeff i)) (powR S s i))) m)
                  (S.mul (S.mul (φ.toFun (p.coeff j)) (powR S s j))
                        (S.mul (φ.toFun (q.coeff m)) (powR S s m))) = _
              rw [ihm h, Classical.choose_spec q.bound m (by omega), φ.map_zero,
                  zero_mul_r S, mul_zero_r S, add_zero_r S]
            · have heq : M - j + 1 = m + 1 := by omega
              rw [heq]
        exact (hext (M + 1) (by omega)).symm
    rw [htail, finSumR_nat_mul_left]

private lemma polyEvalHom_polyC {R S : CommRingData} (φ : RingHomData R S) (s : S.Carrier)
    (a : R.Carrier) : (polyEvalHom φ s).toFun (polyC R a) = φ.toFun a := by
  dsimp only [polyEvalHom]
  have h1 : ∀ i, 1 ≤ i → (polyC R a).coeff i = R.zero := fun i hi => by
    dsimp only [polyC]; rw [if_neg (by omega)]
  have hbound := Classical.choose_spec (polyC R a).bound
  have heq1 := polyEval_eq_of_bound φ s (polyC R a) hbound (Nat.le_max_left _ 1)
  have heq2 := polyEval_eq_of_bound φ s (polyC R a) h1 (Nat.le_max_right (Classical.choose (polyC R a).bound) 1)
  rw [← heq1, heq2]
  dsimp only [polyEval, finSumR_nat, polyC, powR]
  rw [if_pos rfl, mul_one_r, S.zero_add]

private lemma polyEvalHom_polyX {R S : CommRingData} (φ : RingHomData R S) (s : S.Carrier) :
    (polyEvalHom φ s).toFun (polyX R) = s := by
  dsimp only [polyEvalHom]
  have h2 : ∀ i, 2 ≤ i → (polyX R).coeff i = R.zero := fun i hi => by
    dsimp only [polyX]; rw [if_neg (by omega)]
  have hbound := Classical.choose_spec (polyX R).bound
  have heq1 := polyEval_eq_of_bound φ s (polyX R) hbound (Nat.le_max_left _ 2)
  have heq2 := polyEval_eq_of_bound φ s (polyX R) h2 (Nat.le_max_right (Classical.choose (polyX R).bound) 2)
  rw [← heq1, heq2]
  dsimp only [polyEval, finSumR_nat, polyX, powR]
  simp only [Nat.zero_ne_one, ↓reduceIte, φ.map_zero, zero_mul_r, S.zero_add, φ.map_one, S.one_mul]

private lemma polyOver_finSumR_nat_coeff (R : CommRingData) (F : Nat → PolyOver R) (m i : Nat) :
    (finSumR_nat (polyOverRing R) F m).coeff i = finSumR_nat R (fun k => (F k).coeff i) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change R.add ((finSumR_nat (polyOverRing R) F m).coeff i) ((F m).coeff i) = _
    rw [ih]; rfl

private lemma polyOver_powX_coeff (R : CommRingData) (k j : Nat) :
    (powR (polyOverRing R) (polyX R) k).coeff j = if j = k then R.one else R.zero := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change (polyMul R (powR (polyOverRing R) (polyX R) k) (polyX R)).coeff j = _
    have hcomm : polyMul R (powR (polyOverRing R) (polyX R) k) (polyX R) =
        polyMul R (polyX R) (powR (polyOverRing R) (polyX R) k) :=
      (polyOverRing R).mul_comm _ _
    rw [hcomm, polyMul_X_coeff]
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, ih (j - 1)]
      by_cases hjk : j = k + 1
      · rw [if_pos (show j - 1 = k by omega), if_pos hjk]
      · rw [if_neg (show j - 1 ≠ k by omega), if_neg hjk]
    · rw [if_neg hj, if_neg (show j ≠ k + 1 by omega)]

private lemma polyOver_eq_sum (R : CommRingData) (p : PolyOver R) (N : Nat)
    (hN : ∀ i, N ≤ i → p.coeff i = R.zero) :
    p = finSumR_nat (polyOverRing R)
      (fun k => (polyOverRing R).mul (polyC R (p.coeff k)) (powR (polyOverRing R) (polyX R) k)) N := by
  apply polyOver_ext; intro i
  rw [polyOver_finSumR_nat_coeff]
  have hterm : finSumR_nat R (fun k =>
      (polyMul R (polyC R (p.coeff k)) (powR (polyOverRing R) (polyX R) k)).coeff i) N =
      finSumR_nat R (fun k => if k = i then p.coeff i else R.zero) N := by
    apply finSumR_nat_congr; intro k _
    rw [polyMul_C_coeff, polyOver_powX_coeff]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_pos rfl, mul_one_r]
    · rw [if_neg (Ne.symm hki), if_neg hki, mul_zero_r]
  change p.coeff i = finSumR_nat R (fun k =>
      (polyMul R (polyC R (p.coeff k)) (powR (polyOverRing R) (polyX R) k)).coeff i) N
  rw [hterm, finSumR_nat_single]
  by_cases hi : i < N
  · rw [if_pos hi]
  · rw [if_neg hi, hN i (by omega)]

private lemma hom_finSumR_nat {R1 R2 : CommRingData} (φ : RingHomData R1 R2)
    (F : Nat → R1.Carrier) (n : Nat) :
    φ.toFun (finSumR_nat R1 F n) = finSumR_nat R2 (fun k => φ.toFun (F k)) n := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih => dsimp only [finSumR_nat]; rw [φ.map_add, ih]

private lemma hom_powR {R1 R2 : CommRingData} (φ : RingHomData R1 R2) (z : R1.Carrier) (k : Nat) :
    φ.toFun (powR R1 z k) = powR R2 (φ.toFun z) k := by
  induction k with
  | zero => exact φ.map_one
  | succ k ih => dsimp only [powR]; rw [φ.map_mul, ih]

private lemma rSub_finSumR_nat (R : CommRingData) (F G : Nat → R.Carrier) (n : Nat) :
    rSub R (finSumR_nat R F n) (finSumR_nat R G n) =
      finSumR_nat R (fun k => rSub R (F k) (G k)) n := by
  induction n with
  | zero => exact sub_self_r R R.zero
  | succ n ih =>
    dsimp only [finSumR_nat]
    unfold rSub at ih ⊢
    rw [neg_add_r, R.add_assoc, ← R.add_assoc (F n), R.add_comm (F n) (R.neg _),
        R.add_assoc (R.neg _), ← R.add_assoc, ih]

private lemma polyOver_X_nzd (R : CommRingData) :
    IsNonZeroDivisor (polyOverRing R) (polyX R) := by
  intro p hp
  apply polyOver_ext; intro m
  have hm := congrArg (fun q : PolyOver R => q.coeff (m + 1)) hp
  change (polyMul R (polyX R) p).coeff (m + 1) = R.zero at hm
  rw [polyMul_X_coeff, if_pos (by omega)] at hm
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub] at hm
  exact hm

private lemma polyOver_linear_nzd (R : CommRingData) (a b : R.Carrier)
    (hb : IsNonZeroDivisor R b) :
    IsNonZeroDivisor (polyOverRing R) (rSub (polyOverRing R) (polyMul R (polyC R a) (polyX R)) (polyC R b)) := by
  let g0 : PolyOver R := rSub (polyOverRing R) (polyMul R (polyC R a) (polyX R)) (polyC R b)
  have hg0_c : ∀ j, g0.coeff j = if j = 0 then R.neg b else if j = 1 then a else R.zero := by
    intro j
    dsimp only [g0, rSub, polyAdd, polyNeg, polyC]
    change R.add ((polyMul R (polyC R a) (polyX R)).coeff j) (R.neg (if j = 0 then b else R.zero)) = _
    rw [polyMul_C_coeff]
    by_cases hj0 : j = 0
    · subst hj0; rw [if_pos rfl, if_pos rfl]
      dsimp only [polyX]; rw [if_neg (by omega), mul_zero_r, R.zero_add]
    · by_cases hj1 : j = 1
      · subst hj1; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        dsimp only [polyX]; rw [if_pos rfl, mul_one_r, neg_zero_r, add_zero_r]
      · rw [if_neg hj0, if_neg hj0, if_neg hj1]
        dsimp only [polyX]; rw [if_neg hj1, mul_zero_r, neg_zero_r, R.zero_add]
  have hkill_b : ∀ x : R.Carrier, R.mul (R.neg b) x = R.zero → x = R.zero := by
    intro x hx
    apply hb
    rw [neg_mul_r] at hx
    have h := congrArg R.neg hx
    rw [neg_neg_r, neg_zero_r] at h
    exact h
  intro p hp
  apply polyOver_ext; intro n
  induction n with
  | zero =>
    have h0 := congrArg (fun q : PolyOver R => q.coeff 0) hp
    change finSumR_nat R (fun j => R.mul (g0.coeff j) (p.coeff (0 - j))) 1 = R.zero at h0
    dsimp only [finSumR_nat] at h0
    rw [R.zero_add] at h0
    have h00 : g0.coeff 0 = R.neg b := by rw [hg0_c 0, if_pos rfl]
    rw [h00] at h0
    exact hkill_b (p.coeff 0) h0
  | succ n ih =>
    have h1 := congrArg (fun q : PolyOver R => q.coeff (n + 1)) hp
    change finSumR_nat R (fun j => R.mul (g0.coeff j) (p.coeff (n + 1 - j))) (n + 2) = R.zero at h1
    have hterm : finSumR_nat R (fun j => R.mul (g0.coeff j) (p.coeff (n + 1 - j))) (n + 2) =
        finSumR_nat R (fun j => if j = 0 then R.mul (R.neg b) (p.coeff (n + 1)) else R.zero) (n + 2) := by
      apply finSumR_nat_congr; intro j _
      rw [hg0_c j]
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos rfl, if_pos rfl, Nat.sub_zero]
      · rw [if_neg hj0, if_neg hj0]
        by_cases hj1 : j = 1
        · subst hj1; rw [if_pos rfl]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub, ih]; exact mul_zero_r R a
        · rw [if_neg hj1, zero_mul_r]
    rw [hterm, finSumR_nat_single, if_pos (Nat.zero_lt_succ _)] at h1
    exact hkill_b (p.coeff (n + 1)) h1

/-- Generic blowup chart `R[x, y][t] ↠ R[x, t]` (`y ↦ x * t`) for any commutative ring `R`. -/
private lemma blowup_chart_generic (R : CommRingData) :
    ∃ (RCX A P B : CommRingData)
      (ι : RingHomData A P) (π : RingHomData P B)
      (f0 : A.Carrier) (f : Fin 1 → A.Carrier)
      (t : Fin 1 → P.Carrier)
      (del : Fin 1 → Derivation A P ι),
      RCX.Carrier = PolyOver R ∧
      A.Carrier = PolyOver RCX ∧
      P.Carrier = PolyOver A ∧
      B.Carrier = PolyOver RCX ∧
      (∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b) ∧
      (∀ j k : Fin 1, (del j).toFun (t k) = if j = k then P.one else P.zero) ∧
      (let g : Fin 1 → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
       (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) ∧
       IsRegularSeq P g ∧
       IsNonZeroDivisor B (π.toFun (ι.toFun f0))) := by
  -- Use polyOverRing directly over opaque R!
  let f0 : PolyOver (polyOverRing R) := polyC (polyOverRing R) (polyX R)
  let f : Fin 1 → PolyOver (polyOverRing R) := fun _ => polyX (polyOverRing R)
  let t : Fin 1 → PolyOver (polyOverRing (polyOverRing R)) := fun _ => polyX (polyOverRing (polyOverRing R))
  let ι : RingHomData (polyOverRing (polyOverRing R)) (polyOverRing (polyOverRing (polyOverRing R))) :=
    polyCHom (polyOverRing (polyOverRing R))
  let del : Fin 1 → Derivation (polyOverRing (polyOverRing R))
      (polyOverRing (polyOverRing (polyOverRing R))) ι :=
    fun _ => polyDeriv (polyOverRing (polyOverRing R))
  let xtB : PolyOver (polyOverRing R) :=
    polyMul (polyOverRing R) (polyC (polyOverRing R) (polyX R)) (polyX (polyOverRing R))
  let πA : RingHomData (polyOverRing (polyOverRing R)) (polyOverRing (polyOverRing R)) :=
    polyEvalHom (polyCHom (polyOverRing R)) xtB
  let π : RingHomData (polyOverRing (polyOverRing (polyOverRing R))) (polyOverRing (polyOverRing R)) :=
    polyEvalHom πA (polyX (polyOverRing R))
  let liftHom : RingHomData (polyOverRing (polyOverRing R))
      (polyOverRing (polyOverRing (polyOverRing R))) :=
    { toFun := fun b =>
        { coeff := fun k => polyC (polyOverRing R) (b.coeff k)
          bound := by
            rcases b.bound with ⟨N, hN⟩
            refine ⟨N, fun k hk => ?_⟩
            rw [hN k hk]; exact (polyCHom (polyOverRing R)).map_zero }
      map_zero := polyOver_ext fun k => (polyCHom (polyOverRing R)).map_zero
      map_one := polyOver_ext fun k => by
        change polyC (polyOverRing R) ((polyOne (polyOverRing R)).coeff k) = (polyOne (polyOverRing (polyOverRing R))).coeff k
        dsimp only [polyOne]
        by_cases hk : k = 0
        · subst hk; rw [if_pos rfl, if_pos rfl]; exact (polyCHom (polyOverRing R)).map_one
        · rw [if_neg hk, if_neg hk]; exact (polyCHom (polyOverRing R)).map_zero
      map_add := fun u v => polyOver_ext fun k => (polyCHom (polyOverRing R)).map_add _ _
      map_mul := fun u v => polyOver_ext fun k => by
        change (polyCHom (polyOverRing R)).toFun (finSumR_nat (polyOverRing R) (fun j => (polyOverRing R).mul (u.coeff j) (v.coeff (k - j))) (k + 1)) =
          finSumR_nat (polyOverRing (polyOverRing R)) (fun j => (polyOverRing (polyOverRing R)).mul ((polyCHom (polyOverRing R)).toFun (u.coeff j)) ((polyCHom (polyOverRing R)).toFun (v.coeff (k - j)))) (k + 1)
        rw [hom_finSumR_nat (polyCHom (polyOverRing R))]
        apply finSumR_nat_congr; intro j _; exact (polyCHom (polyOverRing R)).map_mul _ _ }
  have hpi_lift : ∀ b : PolyOver (polyOverRing R), π.toFun (liftHom.toFun b) = b := by
    intro b
    let N := Classical.choose b.bound
    have hb_eq := polyOver_eq_sum (polyOverRing R) b N (Classical.choose_spec b.bound)
    conv => lhs; rw [hb_eq]
    rw [hom_finSumR_nat liftHom, hom_finSumR_nat π]
    conv => rhs; rw [hb_eq]
    apply finSumR_nat_congr; intro k _
    rw [liftHom.map_mul, π.map_mul, hom_powR liftHom, hom_powR π]
    congr 1
    · have hl : liftHom.toFun (polyC (polyOverRing R) (b.coeff k)) =
          polyC (polyOverRing (polyOverRing R)) (polyC (polyOverRing R) (b.coeff k)) := by
        apply polyOver_ext; intro i
        dsimp only [liftHom, polyC]
        by_cases hi : i = 0
        · simp [hi]
        · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
      rw [hl]
      dsimp only [π]; rw [polyEvalHom_polyC]
      dsimp only [πA]; rw [polyEvalHom_polyC]; rfl
    · congr 1
      have hx : liftHom.toFun (polyX (polyOverRing R)) =
          polyX (polyOverRing (polyOverRing R)) := by
        apply polyOver_ext; intro i
        dsimp only [liftHom, polyX]
        by_cases hi : i = 1
        · rw [if_pos hi, if_pos hi]; exact (polyCHom (polyOverRing R)).map_one
        · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
      rw [hx]; dsimp only [π]; exact polyEvalHom_polyX πA _
  refine ⟨polyOverRing R,
          polyOverRing (polyOverRing R),
          polyOverRing (polyOverRing (polyOverRing R)),
          polyOverRing (polyOverRing R),
          ι, π, f0, f, t, del, rfl, rfl, rfl, rfl,
          fun b => ⟨liftHom.toFun b, hpi_lift b⟩, ?_, ?_, ?_, ?_⟩
  · -- (del j) (t k) = δ_{jk}
    intro j k
    have hjk : j = k := Fin.ext (by have := j.isLt; have := k.isLt; omega)
    rw [if_pos hjk]
    apply polyOver_ext; intro i
    dsimp only [del, t, polyDeriv, polyX, polyOne]
    by_cases hi : i = 0
    · subst hi; rw [if_pos rfl, if_pos rfl]
      dsimp only [natSmulR]; exact (polyOverRing (polyOverRing R)).zero_add _
    · rw [if_neg (by omega), if_neg hi, natSmulR_zero]
  · -- ker π = (g0)
    let g0 : PolyOver (polyOverRing (polyOverRing R)) :=
      rSub (polyOverRing (polyOverRing (polyOverRing R)))
        ((polyOverRing (polyOverRing (polyOverRing R))).mul (ι.toFun f0) (t 0))
        (ι.toFun (f 0))
    have hpi_g0 : π.toFun g0 = (polyOverRing (polyOverRing R)).zero := by
      dsimp only [g0]
      rw [hom_map_sub, π.map_mul]
      dsimp only [π, ι, f0, f, t, polyCHom]
      rw [polyEvalHom_polyC, polyEvalHom_polyX, polyEvalHom_polyC]
      dsimp only [πA]
      rw [polyEvalHom_polyC, polyEvalHom_polyX]
      exact sub_self_r (polyOverRing (polyOverRing R)) _
    intro x
    constructor
    · intro hx
      have hpow_div : ∀ m : Nat, ∃ q : PolyOver (polyOverRing (polyOverRing R)),
          rSub (polyOverRing (polyOverRing (polyOverRing R)))
            (powR (polyOverRing (polyOverRing (polyOverRing R))) (ι.toFun (f 0)) m)
            (powR (polyOverRing (polyOverRing (polyOverRing R)))
              ((polyOverRing (polyOverRing (polyOverRing R))).mul (ι.toFun f0) (t 0)) m) =
            (polyOverRing (polyOverRing (polyOverRing R))).mul q g0 := by
        intro m
        induction m with
        | zero =>
          exact ⟨polyZero _, by
            change rSub (polyOverRing (polyOverRing (polyOverRing R))) (polyOne _) (polyOne _) =
              (polyOverRing (polyOverRing (polyOverRing R))).mul (polyOverRing (polyOverRing (polyOverRing R))).zero g0
            rw [sub_self_r, zero_mul_r]⟩
        | succ m ih =>
          rcases ih with ⟨q, hq⟩
          let PR := polyOverRing (polyOverRing (polyOverRing R))
          let yP := ι.toFun (f 0)
          let xtP := PR.mul (ι.toFun f0) (t 0)
          refine ⟨rSub PR (PR.mul q yP) (powR PR xtP m), ?_⟩
          change rSub PR (PR.mul (powR PR yP m) yP) (PR.mul (powR PR xtP m) xtP) =
            PR.mul (rSub PR (PR.mul q yP) (powR PR xtP m)) g0
          have hq' : rSub PR (powR PR yP m) (powR PR xtP m) = PR.mul q g0 := hq
          unfold rSub at hq' ⊢
          rw [right_distrib_r PR, neg_mul_r PR]
          have h1 : PR.mul (PR.mul q yP) g0 = PR.mul (PR.mul q g0) yP := by
            rw [PR.mul_assoc, PR.mul_comm yP g0, ← PR.mul_assoc]
          rw [h1, ← hq', right_distrib_r PR, neg_mul_r PR]
          have hg0_def : g0 = PR.add xtP (PR.neg yP) := rfl
          rw [hg0_def, PR.left_distrib, mul_neg_r PR, neg_add_r PR, neg_neg_r PR]
          rw [PR.add_assoc, ← PR.add_assoc (PR.neg (PR.mul (powR PR xtP m) yP)),
              PR.add_comm (PR.neg (PR.mul (powR PR xtP m) yP)) (PR.neg (PR.mul (powR PR xtP m) xtP)),
              PR.add_assoc (PR.neg (PR.mul (powR PR xtP m) xtP)),
              PR.add_left_neg, add_zero_r PR]
      have hA_div : ∀ a : PolyOver (polyOverRing R),
          ∃ q : PolyOver (polyOverRing (polyOverRing R)),
            rSub (polyOverRing (polyOverRing (polyOverRing R)))
              (ι.toFun a) (liftHom.toFun (πA.toFun a)) =
              (polyOverRing (polyOverRing (polyOverRing R))).mul q g0 := by
        intro a
        let N := Classical.choose a.bound
        have ha_eq := polyOver_eq_sum (polyOverRing R) a N (Classical.choose_spec a.bound)
        have hlc : ∀ c : PolyOver R,
            liftHom.toFun (πA.toFun (polyC (polyOverRing R) c)) =
              ι.toFun (polyC (polyOverRing R) c) := by
          intro c
          dsimp only [πA]; rw [polyEvalHom_polyC]
          apply polyOver_ext; intro i
          dsimp only [liftHom, ι, polyCHom, polyC]
          by_cases hi : i = 0
          · simp [hi]
          · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
        have hlx : liftHom.toFun (πA.toFun (polyX (polyOverRing R))) =
            (polyOverRing (polyOverRing (polyOverRing R))).mul (ι.toFun f0) (t 0) := by
          dsimp only [πA]; rw [polyEvalHom_polyX]
          change liftHom.toFun ((polyOverRing (polyOverRing R)).mul
            (polyC (polyOverRing R) (polyX R)) (polyX (polyOverRing R))) = _
          rw [liftHom.map_mul]
          congr 1
          · apply polyOver_ext; intro i
            dsimp only [liftHom, ι, f0, polyCHom, polyC]
            by_cases hi : i = 0
            · simp [hi]
            · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
          · apply polyOver_ext; intro i
            dsimp only [liftHom, t, polyX]
            by_cases hi : i = 1
            · rw [if_pos hi, if_pos hi]; exact (polyCHom (polyOverRing R)).map_one
            · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
        let qk : Nat → PolyOver (polyOverRing (polyOverRing R)) :=
          fun k => Classical.choose (hpow_div k)
        have hqk : ∀ k, rSub (polyOverRing (polyOverRing (polyOverRing R)))
            (powR (polyOverRing (polyOverRing (polyOverRing R))) (ι.toFun (f 0)) k)
            (powR (polyOverRing (polyOverRing (polyOverRing R)))
              ((polyOverRing (polyOverRing (polyOverRing R))).mul (ι.toFun f0) (t 0)) k) =
            (polyOverRing (polyOverRing (polyOverRing R))).mul (qk k) g0 :=
          fun k => Classical.choose_spec (hpow_div k)
        refine ⟨finSumR_nat (polyOverRing (polyOverRing (polyOverRing R)))
          (fun k => (polyOverRing (polyOverRing (polyOverRing R))).mul
            (ι.toFun (polyC (polyOverRing R) (a.coeff k))) (qk k)) N, ?_⟩
        conv => lhs; rw [ha_eq]
        rw [hom_finSumR_nat ι, hom_finSumR_nat πA, hom_finSumR_nat liftHom,
            rSub_finSumR_nat, ← finSumR_nat_mul_right]
        apply finSumR_nat_congr; intro k _
        rw [ι.map_mul, πA.map_mul, liftHom.map_mul, hlc, hom_powR ι, hom_powR πA, hom_powR liftHom, hlx]
        unfold rSub; rw [← mul_neg_r, ← (polyOverRing (polyOverRing (polyOverRing R))).left_distrib]
        change (polyOverRing (polyOverRing (polyOverRing R))).mul _ (rSub _ _ _) = _
        rw [hqk k, (polyOverRing (polyOverRing (polyOverRing R))).mul_assoc]
      let N := Classical.choose x.bound
      have hx_eq := polyOver_eq_sum (polyOverRing (polyOverRing R)) x N (Classical.choose_spec x.bound)
      have hlt : liftHom.toFun (π.toFun (t 0)) = t 0 := by
        dsimp only [π, t]; rw [polyEvalHom_polyX]
        apply polyOver_ext; intro i
        dsimp only [liftHom, polyX]
        by_cases hi : i = 1
        · rw [if_pos hi, if_pos hi]; exact (polyCHom (polyOverRing R)).map_one
        · rw [if_neg hi, if_neg hi]; exact (polyCHom (polyOverRing R)).map_zero
      let qk : Nat → PolyOver (polyOverRing (polyOverRing R)) :=
        fun k => Classical.choose (hA_div (x.coeff k))
      have hqk : ∀ k, rSub (polyOverRing (polyOverRing (polyOverRing R)))
          (ι.toFun (x.coeff k)) (liftHom.toFun (πA.toFun (x.coeff k))) =
          (polyOverRing (polyOverRing (polyOverRing R))).mul (qk k) g0 :=
        fun k => Classical.choose_spec (hA_div (x.coeff k))
      refine ⟨fun _ => finSumR_nat (polyOverRing (polyOverRing (polyOverRing R)))
        (fun k => (polyOverRing (polyOverRing (polyOverRing R))).mul
          (qk k) (powR (polyOverRing (polyOverRing (polyOverRing R))) (t 0) k)) N, ?_⟩
      change x = (polyOverRing (polyOverRing (polyOverRing R))).add
        (polyOverRing (polyOverRing (polyOverRing R))).zero
        ((polyOverRing (polyOverRing (polyOverRing R))).mul _ g0)
      rw [(polyOverRing (polyOverRing (polyOverRing R))).zero_add, ← finSumR_nat_mul_right]
      have h0 : rSub (polyOverRing (polyOverRing (polyOverRing R))) x (liftHom.toFun (π.toFun x)) = x := by
        rw [hx, liftHom.map_zero, sub_zero_r]
      rw [← h0]
      conv => lhs; rw [hx_eq]
      rw [hom_finSumR_nat π, hom_finSumR_nat liftHom, rSub_finSumR_nat]
      apply finSumR_nat_congr; intro k _
      rw [π.map_mul, liftHom.map_mul, hom_powR π, hom_powR liftHom, hlt]
      have hpi_iota : π.toFun (polyC (polyOverRing (polyOverRing R)) (x.coeff k)) = πA.toFun (x.coeff k) :=
        polyEvalHom_polyC πA _ _
      rw [hpi_iota]
      unfold rSub; rw [← neg_mul_r, ← right_distrib_r]
      change (polyOverRing (polyOverRing (polyOverRing R))).mul
        (rSub (polyOverRing (polyOverRing (polyOverRing R))) (ι.toFun (x.coeff k)) (liftHom.toFun (πA.toFun (x.coeff k)))) _ = _
      rw [hqk k, (polyOverRing (polyOverRing (polyOverRing R))).mul_assoc,
          (polyOverRing (polyOverRing (polyOverRing R))).mul_comm g0,
          ← (polyOverRing (polyOverRing (polyOverRing R))).mul_assoc]
    · rintro ⟨c, rfl⟩
      change π.toFun ((polyOverRing (polyOverRing (polyOverRing R))).add
        (polyOverRing (polyOverRing (polyOverRing R))).zero
        ((polyOverRing (polyOverRing (polyOverRing R))).mul (c ⟨0, by decide⟩) g0)) = _
      rw [(polyOverRing (polyOverRing (polyOverRing R))).zero_add, π.map_mul, hpi_g0, mul_zero_r]
  · -- IsRegularSeq P g
    intro k p hp
    have hk0 : k.val = 0 := by have := k.isLt; omega
    have hk : k = ⟨0, by decide⟩ := Fin.ext hk0
    subst hk
    rcases hp with ⟨_, hp0⟩
    dsimp only [finSumR] at hp0
    refine ⟨fun _ => polyZero _, ?_⟩
    dsimp only [finSumR]
    exact polyOver_linear_nzd (polyOverRing (polyOverRing R)) f0 (f 0) (polyOver_X_nzd (polyOverRing R)) p hp0
  · -- IsNonZeroDivisor B (π (ι f0))
    intro b hb
    have hpi_f0 : π.toFun (ι.toFun f0) = polyC (polyOverRing R) (polyX R) := by
      dsimp only [π, ι, f0, polyCHom]
      rw [polyEvalHom_polyC]
      exact polyEvalHom_polyC (polyCHom (polyOverRing R)) xtB (polyX R)
    rw [hpi_f0] at hb
    apply polyOver_ext; intro k
    have hk := congrArg (fun q : PolyOver (polyOverRing R) => q.coeff k) hb
    change (polyMul (polyOverRing R) (polyC (polyOverRing R) (polyX R)) b).coeff k = polyZero _ at hk
    rw [polyMul_C_coeff] at hk
    apply polyOver_ext; intro m
    have hm := congrArg (fun q : PolyOver R => q.coeff (m + 1)) hk
    change (polyMul R (polyX R) (b.coeff k)).coeff (m + 1) = R.zero at hm
    rw [polyMul_X_coeff, if_pos (by omega)] at hm
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hm
    exact hm

private lemma part2 :
    ∃ RC : CommRingData,
      RC.Carrier = CuspRing ∧
      (∀ (hRC : RC.Carrier = CuspRing),
        cast hRC RC.zero = cuspZero ∧
        cast hRC RC.one = cuspOne ∧
        (∀ a b : CuspRing, cast hRC (RC.add (cast hRC.symm a) (cast hRC.symm b)) = cuspAdd a b) ∧
        (∀ a : CuspRing, cast hRC (RC.neg (cast hRC.symm a)) = cuspNeg a) ∧
        (∀ a b : CuspRing, cast hRC (RC.mul (cast hRC.symm a) (cast hRC.symm b)) = cuspMul a b) ∧
        (cuspMul cuspU cuspU = cuspMul cuspV (cuspMul cuspV cuspV)) ∧
        (∀ g : CuspRing,
          (∃ a b : CuspRing, g = cuspAdd (cuspMul a cuspU) (cuspMul b cuspV)) →
          (∃ q1 : CuspRing, cuspU = cuspMul q1 g) →
          (∃ q2 : CuspRing, cuspV = cuspMul q2 g) → False) ∧
        (∃ (RCX A P B : CommRingData)
           (ι : RingHomData A P) (π : RingHomData P B)
           (f0 : A.Carrier) (f : Fin 1 → A.Carrier)
           (t : Fin 1 → P.Carrier)
           (del : Fin 1 → Derivation A P ι),
          RCX.Carrier = PolyOver RC ∧
          A.Carrier = PolyOver RCX ∧
          P.Carrier = PolyOver A ∧
          B.Carrier = PolyOver RCX ∧
          (∀ b : B.Carrier, ∃ x : P.Carrier, π.toFun x = b) ∧
          (∀ j k : Fin 1, (del j).toFun (t k) = if j = k then P.one else P.zero) ∧
          (let g : Fin 1 → P.Carrier := fun j => rSub P (P.mul (ι.toFun f0) (t j)) (ι.toFun (f j))
           (∀ x : P.Carrier, π.toFun x = B.zero ↔ InIdeal P g x) ∧
           IsRegularSeq P g ∧
           IsNonZeroDivisor B (π.toFun (ι.toFun f0))))) :=
  ⟨cuspRingData, rfl, fun _ =>
    ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
     cusp_u2_eq_v3, cusp_not_principal, blowup_chart_generic cuspRingData⟩⟩

/-! ## Part 3: Concrete Non-Regular-Embedding Counterexample (`NodeRing`) -/

private lemma nodeRing_ext {a b : NodeRing} (hx : a.px = b.px) (hy : a.qy = b.qy) : a = b := by
  cases a; cases b; congr

private abbrev nodeRingData : CommRingData where
  Carrier := NodeRing
  zero := nodeZero
  one := nodeOne
  add := nodeAdd
  neg := nodeNeg
  mul := nodeMul
  add_assoc := fun a b c => nodeRing_ext (intPolyRing.add_assoc _ _ _) (intPolyRing.add_assoc _ _ _)
  add_comm := fun a b => nodeRing_ext (intPolyRing.add_comm _ _) (intPolyRing.add_comm _ _)
  zero_add := fun a => nodeRing_ext (intPolyRing.zero_add _) (intPolyRing.zero_add _)
  add_left_neg := fun a => nodeRing_ext (intPolyRing.add_left_neg _) (intPolyRing.add_left_neg _)
  mul_assoc := fun a b c => nodeRing_ext (intPolyRing.mul_assoc _ _ _) (intPolyRing.mul_assoc _ _ _)
  mul_comm := fun a b => nodeRing_ext (intPolyRing.mul_comm _ _) (intPolyRing.mul_comm _ _)
  one_mul := fun a => nodeRing_ext (intPolyRing.one_mul _) (intPolyRing.one_mul _)
  left_distrib := fun a b c => nodeRing_ext (intPolyRing.left_distrib _ _ _) (intPolyRing.left_distrib _ _ _)

private def nodeProj : RingHomData nodeRingData intPolyRing where
  toFun := fun a => a.px
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

private lemma part3 :
    ∃ (AN BZ : CommRingData) (π : RingHomData AN BZ),
      AN.Carrier = NodeRing ∧
      BZ.Carrier = IntPoly ∧
      (∀ (hAN : AN.Carrier = NodeRing) (hBZ : BZ.Carrier = IntPoly),
        cast hAN AN.zero = nodeZero ∧
        cast hAN AN.one = nodeOne ∧
        (∀ a b : NodeRing, cast hAN (AN.add (cast hAN.symm a) (cast hAN.symm b)) = nodeAdd a b) ∧
        (∀ a : NodeRing, cast hAN (AN.neg (cast hAN.symm a)) = nodeNeg a) ∧
        (∀ a b : NodeRing, cast hAN (AN.mul (cast hAN.symm a) (cast hAN.symm b)) = nodeMul a b) ∧
        cast hBZ BZ.zero = intPolyZero ∧
        cast hBZ BZ.one = intPolyOne ∧
        (∀ p q : IntPoly, cast hBZ (BZ.add (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyAdd p q) ∧
        (∀ p : IntPoly, cast hBZ (BZ.neg (cast hBZ.symm p)) = intPolyNeg p) ∧
        (∀ p q : IntPoly, cast hBZ (BZ.mul (cast hBZ.symm p) (cast hBZ.symm q)) = intPolyMul p q) ∧
        (∀ a : NodeRing, cast hBZ (π.toFun (cast hAN.symm a)) = a.px) ∧
        (∀ b : BZ.Carrier, ∃ a : AN.Carrier, π.toFun a = b) ∧
        (¬ IsRegularSeq AN (fun i : Fin 2 =>
          if i.val = 0 then cast hAN.symm nodeX else cast hAN.symm nodeY)) ∧
        (let gy : Fin 1 → AN.Carrier := fun _ => cast hAN.symm nodeY
         (∀ a : AN.Carrier, π.toFun a = BZ.zero ↔ InIdeal AN gy a) ∧
         (∃ (hy : InIdeal AN gy (cast hAN.symm nodeY)) (h0 : InIdeal AN gy AN.zero),
           mkConormal AN gy (cast hAN.symm nodeY) hy ≠
             mkConormal AN gy AN.zero h0))) := by
  refine ⟨nodeRingData, intPolyRing, nodeProj, rfl, rfl, fun hAN hBZ => ?_⟩
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
          rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
          fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of π : A_node ↠ Z[x]
    intro p
    let q : IntPoly :=
      { coeff := fun i => if i = 0 then p.coeff 0 else 0
        bound := ⟨1, fun i hi => by simp [show i ≠ 0 by omega]⟩ }
    exact ⟨⟨p, q, rfl⟩, rfl⟩
  · -- ¬ IsRegularSeq AN (x, y)
    intro hreg
    have hxy : nodeMul nodeX nodeY = nodeZero := by
      apply nodeRing_ext <;> apply intPoly_ext <;> intro i <;>
        dsimp only [nodeMul, nodeX, nodeY, nodeZero, intPolyMul, intPolyZero]
      · exact intFinSum_zero_of _ _ (fun _ _ => Int.mul_zero _)
      · exact intFinSum_zero_of _ _ (fun _ _ => Int.zero_mul _)
    have h0 := hreg ⟨0, by decide⟩ nodeY ⟨fun _ => nodeZero, hxy⟩
    rcases h0 with ⟨_, hy0⟩
    have h1 := congrArg (fun a : NodeRing => a.qy.coeff 1) hy0
    dsimp only [nodeY, nodeZero, intPolyX, intPolyZero, finSumR, nodeRingData] at h1
    omega
  · -- ker π = (y)
    intro a
    constructor
    · intro ha
      have hqy0 : a.qy.coeff 0 = 0 := by
        rw [← a.match0]; exact congrArg (fun p : IntPoly => p.coeff 0) ha
      let q' : IntPoly :=
        { coeff := fun i => a.qy.coeff (i + 1)
          bound := by
            rcases a.qy.bound with ⟨N, hN⟩
            exact ⟨N, fun i hi => hN (i + 1) (by omega)⟩ }
      let c0 : IntPoly :=
        { coeff := fun i => if i = 0 then q'.coeff 0 else 0
          bound := ⟨1, fun i hi => by simp [show i ≠ 0 by omega]⟩ }
      refine ⟨fun _ => ⟨c0, q', rfl⟩, ?_⟩
      change a = nodeRingData.add nodeRingData.zero (nodeRingData.mul ⟨c0, q', rfl⟩ nodeY)
      rw [nodeRingData.zero_add]
      apply nodeRing_ext
      · have ha' : a.px = intPolyZero := ha
        rw [ha']
        apply intPoly_ext; intro i
        dsimp only [nodeMul, nodeY, intPolyMul, intPolyZero]
        exact (intFinSum_zero_of _ _ (fun _ _ => Int.mul_zero _)).symm
      · apply intPoly_ext; intro i
        dsimp only [nodeMul, nodeY, intPolyMul]
        have hcomm : intFinSum (fun k => q'.coeff k * intPolyX.coeff (i - k)) (i + 1) =
            intFinSum (fun k => intPolyX.coeff k * q'.coeff (i - k)) (i + 1) := by
          rw [intFinSum_eq_finSumR_nat, intFinSum_eq_finSumR_nat]
          rw [← finSumR_nat_rev intRingData (fun k => intPolyX.coeff k * q'.coeff (i - k)) i]
          apply finSumR_nat_congr; intro k hk
          rw [Int.mul_comm]
          congr 1; congr 1; omega
        rw [hcomm, intFinSum_eq_finSumR_nat]
        have h1 : finSumR_nat intRingData (fun k => intPolyX.coeff k * q'.coeff (i - k)) (i + 1) =
            finSumR_nat intRingData (fun k => if k = 1 then q'.coeff (i - 1) else intRingData.zero) (i + 1) := by
          apply finSumR_nat_congr; intro k _
          dsimp only [intPolyX]
          by_cases hk : k = 1
          · subst hk; rw [if_pos rfl, if_pos rfl, Int.one_mul]
          · rw [if_neg hk, if_neg hk, Int.zero_mul]
        rw [h1, finSumR_nat_single]
        cases i with
        | zero => rw [if_neg (by omega)]; exact hqy0
        | succ i => rw [if_pos (by omega)]; rfl
    · rintro ⟨c, rfl⟩
      change intPolyRing.add intPolyRing.zero (intPolyMul (c ⟨0, by decide⟩).px intPolyZero) = intPolyZero
      rw [intPolyRing.zero_add]
      apply intPoly_ext; intro i
      dsimp only [intPolyMul, intPolyZero]
      exact intFinSum_zero_of _ _ (fun _ _ => Int.mul_zero _)
  · -- [y] ≠ [0] in Conormal nodeRingData (fun _ => nodeY)
    let gy : Fin 1 → nodeRingData.Carrier := fun _ => nodeY
    have hy : InIdeal nodeRingData gy nodeY :=
      ⟨fun _ => nodeOne, by
        change nodeY = nodeRingData.add nodeRingData.zero (nodeRingData.mul nodeRingData.one nodeY)
        rw [nodeRingData.zero_add, nodeRingData.one_mul]⟩
    have h0 : InIdeal nodeRingData gy nodeZero :=
      ⟨fun _ => nodeZero, by
        change nodeZero = nodeRingData.add nodeRingData.zero (nodeRingData.mul nodeRingData.zero nodeY)
        rw [nodeRingData.zero_add, zero_mul_r nodeRingData]⟩
    refine ⟨hy, h0, ?_⟩
    intro heq
    let φ : Conormal nodeRingData gy → Int :=
      Quot.lift (fun z => z.val.qy.coeff 1) (by
        intro x y ⟨u, hxy⟩
        have h1 := congrArg (fun a : NodeRing => a.qy.coeff 1) hxy
        dsimp only [rSub, finSumR, nodeRingData, nodeAdd, nodeNeg, nodeMul, gy, nodeY, nodeZero,
                    intPolyAdd, intPolyNeg, intPolyMul, intPolyZero, intPolyX, intFinSum] at h1
        simp [intFinSum] at h1; omega)
    have hφ := congrArg φ heq
    change (1 : Int) = 0 at hφ
    omega

end OMA.S_mo_448473

theorem OMA.solution : type_of% @OMA.S_mo_448473.main :=
  ⟨OMA.S_mo_448473.part1, OMA.S_mo_448473.part2, OMA.S_mo_448473.part3⟩
