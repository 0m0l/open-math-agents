import OMAStatements.S_mo_510193

open OMA.S_mo_510193

/-! ### 1. Basic `CRing`, `signMul`, and `ringSum` lemmas (constructive, zero `Classical.choice`) -/

private theorem add_zero (C : CRing) (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private theorem add_right_neg (C : CRing) (a : C.R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private theorem add_right_comm (C : CRing) (a b c : C.R) :
    C.add (C.add a b) c = C.add (C.add a c) b := by
  rw [C.add_assoc, C.add_comm b c, ← C.add_assoc]

private theorem add_add_add_comm (C : CRing) (a b c d : C.R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]

private theorem neg_eq_of_add_eq_zero (C : CRing) {a b : C.R} (h : C.add a b = C.zero) :
    C.neg a = b := by
  calc C.neg a = C.add (C.neg a) C.zero := (add_zero C _).symm
    _ = C.add (C.neg a) (C.add a b) := by rw [h]
    _ = C.add (C.add (C.neg a) a) b := (C.add_assoc _ _ _).symm
    _ = C.add C.zero b := by rw [C.add_left_neg]
    _ = b := C.zero_add b

private theorem neg_zero (C : CRing) : C.neg C.zero = C.zero :=
  neg_eq_of_add_eq_zero C (C.zero_add C.zero)

private theorem neg_neg (C : CRing) (a : C.R) : C.neg (C.neg a) = a :=
  neg_eq_of_add_eq_zero C (C.add_left_neg a)

private theorem neg_add (C : CRing) (a b : C.R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm, add_right_neg, add_right_neg, C.zero_add]

private theorem right_distrib (C : CRing) (a b c : C.R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private theorem mul_zero (C : CRing) (a : C.R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
    rw [← C.left_distrib, C.zero_add]
  calc C.mul a C.zero = C.add (C.neg (C.mul a C.zero)) (C.add (C.mul a C.zero) (C.mul a C.zero)) := by
        rw [← C.add_assoc, C.add_left_neg, C.zero_add]
    _ = C.add (C.neg (C.mul a C.zero)) (C.mul a C.zero) := by rw [h]
    _ = C.zero := C.add_left_neg _

private theorem zero_mul (C : CRing) (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, mul_zero]

private theorem mul_neg (C : CRing) (a b : C.R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← C.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (C : CRing) (a b : C.R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, mul_neg, C.mul_comm]

private theorem signMul_succ (C : CRing) (k : Nat) (x : C.R) :
    signMul C (k + 1) x = C.neg (signMul C k x) := by
  unfold signMul
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

private theorem signMul_add_nat (C : CRing) (m n : Nat) (x : C.R) :
    signMul C (m + n) x = signMul C m (signMul C n x) := by
  unfold signMul
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have h : (m + n) % 2 = 0 := by omega
    rw [if_pos h, if_pos hm, if_pos hn]
  · have h : (m + n) % 2 ≠ 0 := by omega
    rw [if_neg h, if_pos hm, if_neg hn]
  · have h : (m + n) % 2 ≠ 0 := by omega
    rw [if_neg h, if_neg hm, if_pos hn]
  · have h : (m + n) % 2 = 0 := by omega
    rw [if_pos h, if_neg hm, if_neg hn, neg_neg]

private theorem signMul_add (C : CRing) (k : Nat) (x y : C.R) :
    signMul C k (C.add x y) = C.add (signMul C k x) (signMul C k y) := by
  unfold signMul
  split
  · rfl
  · exact neg_add C x y

private theorem signMul_mul_left (C : CRing) (k : Nat) (x y : C.R) :
    C.mul (signMul C k x) y = signMul C k (C.mul x y) := by
  unfold signMul
  split
  · rfl
  · exact neg_mul C x y

private theorem signMul_mul_right (C : CRing) (k : Nat) (x y : C.R) :
    C.mul x (signMul C k y) = signMul C k (C.mul x y) := by
  unfold signMul
  split
  · rfl
  · exact mul_neg C x y

private theorem signMul_map {C D : CRing} (h : RingHom C D) (k : Nat) (x : C.R) :
    h.toFun (signMul C k x) = signMul D k (h.toFun x) := by
  unfold signMul
  split
  · rfl
  · exact h.map_neg x

private theorem char2_neg_eq (C : CRing) (hc : ∀ x : C.R, C.add x x = C.zero) (x : C.R) :
    C.neg x = x :=
  neg_eq_of_add_eq_zero C (hc x)

private theorem signMul_char2 (C : CRing) (hc : ∀ x : C.R, C.add x x = C.zero) (k : Nat) (x : C.R) :
    signMul C k x = x := by
  unfold signMul
  split
  · rfl
  · exact char2_neg_eq C hc x

private theorem ringSum_congr (C : CRing) {m : Nat} {f g : Fin m → C.R}
    (h : ∀ i, f i = g i) : ringSum C m f = ringSum C m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ringSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem ringSum_zero (C : CRing) (m : Nat) :
    ringSum C m (fun _ => C.zero) = C.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ringSum, ih, C.zero_add]

private theorem ringSum_add (C : CRing) (m : Nat) (f g : Fin m → C.R) :
    ringSum C m (fun i => C.add (f i) (g i)) = C.add (ringSum C m f) (ringSum C m g) := by
  induction m with
  | zero => exact (C.zero_add C.zero).symm
  | succ m ih =>
    simp only [ringSum]
    rw [ih, add_add_add_comm]

private theorem ringSum_signMul (C : CRing) (m k : Nat) (f : Fin m → C.R) :
    signMul C k (ringSum C m f) = ringSum C m (fun i => signMul C k (f i)) := by
  induction m with
  | zero =>
    unfold signMul
    split
    · rfl
    · exact neg_zero C
  | succ m ih =>
    simp only [ringSum, signMul_add, ih]

private theorem ringSum_mul_left (C : CRing) (m : Nat) (a : C.R) (f : Fin m → C.R) :
    C.mul a (ringSum C m f) = ringSum C m (fun i => C.mul a (f i)) := by
  induction m with
  | zero => exact mul_zero C a
  | succ m ih =>
    simp only [ringSum, C.left_distrib, ih]

private theorem ringSum_mul_right (C : CRing) (m : Nat) (f : Fin m → C.R) (a : C.R) :
    C.mul (ringSum C m f) a = ringSum C m (fun i => C.mul (f i) a) := by
  induction m with
  | zero => exact zero_mul C a
  | succ m ih =>
    simp only [ringSum, right_distrib, ih]

private theorem ringSum_map {C D : CRing} (h : RingHom C D) (m : Nat) (f : Fin m → C.R) :
    h.toFun (ringSum C m f) = ringSum D m (fun i => h.toFun (f i)) := by
  induction m with
  | zero => exact h.map_zero
  | succ m ih =>
    simp only [ringSum, h.map_add, ih]

private theorem ringSum_comm (C : CRing) (m n : Nat) (f : Fin m → Fin n → C.R) :
    ringSum C m (fun i => ringSum C n (fun j => f i j)) =
    ringSum C n (fun j => ringSum C m (fun i => f i j)) := by
  induction m with
  | zero => exact (ringSum_zero C n).symm
  | succ m ih =>
    simp only [ringSum]
    rw [ih, ← ringSum_add]

private theorem ringSum_succ_zero (C : CRing) (m : Nat) (f : Fin (m + 1) → C.R) :
    ringSum C (m + 1) f =
    C.add (f ⟨0, Nat.zero_lt_succ m⟩) (ringSum C m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction m with
  | zero =>
    simp only [ringSum, C.zero_add, add_zero]
  | succ m ih =>
    change C.add (ringSum C (m + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
           C.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
                 (C.add (ringSum C m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
                        (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), C.add_assoc]

private theorem ringSum_split (C : CRing) (a b : Nat) (f : Fin (a + b) → C.R) :
    ringSum C (a + b) f =
    C.add (ringSum C a (fun i => f ⟨i.val, by omega⟩))
          (ringSum C b (fun j => f ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero =>
    simp only [ringSum, add_zero]
    rfl
  | succ b ih =>
    have h1 : ringSum C (a + (b + 1)) f =
        C.add (ringSum C (a + b) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (f ⟨a + b, Nat.lt_succ_self (a + b)⟩) := rfl
    rw [h1, ih, C.add_assoc]
    rfl

private theorem ringSum_cast (C : CRing) {m n : Nat} (h : m = n) (f : Fin n → C.R) :
    ringSum C n f = ringSum C m (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

private theorem ringSum_cancel_antisym (C : CRing) (m : Nat) (f : Fin m → Fin m → C.R)
    (hdiag : ∀ i, f i i = C.zero)
    (hanti : ∀ i j, i.val < j.val → C.add (f i j) (f j i) = C.zero) :
    ringSum C m (fun i => ringSum C m (fun j => f i j)) = C.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ringSum]
    rw [ringSum_add]
    have hih := ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      (fun i => hdiag ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i j hij => hanti ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij)
    rw [hih, C.zero_add, hdiag ⟨m, Nat.lt_succ_self m⟩, add_zero, ← ringSum_add]
    have hpair : ∀ i : Fin m,
        C.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩)
              (f ⟨m, Nat.lt_succ_self m⟩ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = C.zero :=
      fun i => hanti ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ i.isLt
    rw [ringSum_congr C hpair, ringSum_zero]

/-! ### 2. Transport lemmas for casts across `Nat` equalities -/

private theorem cast_add (A : CosimpCRing) {m n : Nat} (h : m = n) (x y : (A.obj m).R) :
    h ▸ (A.obj m).add x y = (A.obj n).add (h ▸ x) (h ▸ y) := by
  subst h; rfl

private theorem cast_mul (A : CosimpCRing) {m n : Nat} (h : m = n) (x y : (A.obj m).R) :
    h ▸ (A.obj m).mul x y = (A.obj n).mul (h ▸ x) (h ▸ y) := by
  subst h; rfl

private theorem cast_zero (A : CosimpCRing) {m n : Nat} (h : m = n) :
    h ▸ (A.obj m).zero = (A.obj n).zero := by
  subst h; rfl

private theorem cast_signMul (A : CosimpCRing) {m n : Nat} (h : m = n) (k : Nat) (x : (A.obj m).R) :
    h ▸ signMul (A.obj m) k x = signMul (A.obj n) k (h ▸ x) := by
  subst h; rfl

private theorem cast_ringSum (A : CosimpCRing) {m n : Nat} (h : m = n) (k : Nat)
    (f : Fin k → (A.obj m).R) :
    h ▸ ringSum (A.obj m) k f = ringSum (A.obj n) k (fun i => h ▸ f i) := by
  subst h; rfl

private theorem cast_coface_eq (A : CosimpCRing) {m n : Nat} (h : m = n)
    (h1 : m + 1 = n + 1) (i : Fin (m + 2)) (j : Fin (n + 2)) (hij : i.val = j.val)
    (x : (A.obj m).R) :
    h1 ▸ (A.coface m i).toFun x = (A.coface n j).toFun (h ▸ x) := by
  subst h
  have hfin : i = j := Fin.ext hij
  subst hfin
  rfl

private theorem cast_coboundary (A : CosimpCRing) {m n : Nat} (h : m = n) (h1 : m + 1 = n + 1)
    (x : (A.obj m).R) :
    h1 ▸ coboundary A m x = coboundary A n (h ▸ x) := by
  subst h; rfl

private theorem cast_trans {A : CosimpCRing} {a b c : Nat} (h1 : a = b) (h2 : b = c) (x : (A.obj a).R) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private theorem cast_eq_iff {A : CosimpCRing} {a b : Nat} (h : a = b) (x : (A.obj a).R) (y : (A.obj b).R) :
    (h ▸ x = y) ↔ (x = h.symm ▸ y) := by
  subst h; exact Iff.rfl

private theorem level_cast {A B : CosimpCRing} (f : CosimpCRingHom A B) {m n : Nat} (h : m = n)
    (x : (A.obj m).R) :
    (f.level n).toFun (h ▸ x) = h ▸ (f.level m).toFun x := by
  subst h; rfl

/-! ### 3. Coface commutation lemmas for `padBack`, `padFront`, `padGap` -/

private theorem coface_padBack_le (A : CosimpCRing) (p q : Nat) (k : Fin (p + 2)) (x : (A.obj p).R)
    (h : p + 1 + q = p + q + 1) :
    (A.coface (p + q) ⟨k.val, by omega⟩).toFun (padBack A p q x) =
    h ▸ padBack A (p + 1) q ((A.coface p k).toFun x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (A.coface (p + q + 1) ⟨k.val, by omega⟩).toFun
        ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) =
      h ▸ (A.coface (p + 1 + q) ⟨p + 1 + q + 1, Nat.lt_succ_self _⟩).toFun
        (padBack A (p + 1) q ((A.coface p k).toFun x))
    have hlt : k.val < p + q + 2 := by omega
    have hcc := A.coface_coface (p + q) ⟨k.val, hlt⟩ ⟨p + q + 2, Nat.lt_succ_self _⟩ hlt (padBack A p q x)
    have hcc' : (A.coface (p + q + 1) ⟨p + q + 2, Nat.lt_succ_self _⟩).toFun
          ((A.coface (p + q) ⟨k.val, hlt⟩).toFun (padBack A p q x)) =
        (A.coface (p + q + 1) ⟨k.val, by omega⟩).toFun
          ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) := hcc
    rw [← hcc']
    have hq : p + 1 + q = p + q + 1 := by omega
    rw [ih hq]
    exact (cast_coface_eq A hq h ⟨p + 1 + q + 1, Nat.lt_succ_self _⟩ ⟨p + q + 2, Nat.lt_succ_self _⟩
      (by omega) _).symm

private theorem coface_padBack_gt (A : CosimpCRing) (p q : Nat) (k : Fin (p + q + 2))
    (hk : p < k.val) (x : (A.obj p).R) :
    (A.coface (p + q) k).toFun (padBack A p q x) = padBack A p (q + 1) x := by
  induction q with
  | zero =>
    have hkeq : k = ⟨p + 1, Nat.lt_succ_self (p + 1)⟩ := Fin.ext (show k.val = p + 1 by omega)
    rw [hkeq]; rfl
  | succ q ih =>
    by_cases hlast : k.val = p + q + 2
    · have hkeq : k = ⟨p + q + 2, Nat.lt_succ_self _⟩ := Fin.ext hlast
      rw [hkeq]; rfl
    · have hlt : k.val < p + q + 2 := by omega
      have hcc := A.coface_coface (p + q) ⟨k.val, hlt⟩ ⟨p + q + 2, Nat.lt_succ_self _⟩
        hlt (padBack A p q x)
      have hkeq : k = ⟨k.val, by omega⟩ := Fin.ext rfl
      change (A.coface (p + q + 1) k).toFun
          ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) =
        (A.coface (p + q + 1) ⟨p + q + 2, Nat.lt_succ_self _⟩).toFun (padBack A p (q + 1) x)
      have hcc' : (A.coface (p + q + 1) k).toFun
            ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) =
          (A.coface (p + q + 1) ⟨p + q + 2, Nat.lt_succ_self _⟩).toFun
            ((A.coface (p + q) ⟨k.val, hlt⟩).toFun (padBack A p q x)) := by
        have h1 : (A.coface (p + q + 1) k).toFun
              ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) =
            (A.coface (p + q + 1) ⟨k.val, by omega⟩).toFun
              ((A.coface (p + q) ⟨p + q + 1, Nat.lt_succ_self _⟩).toFun (padBack A p q x)) :=
          congrArg (fun i => (A.coface (p + q + 1) i).toFun _) hkeq
        exact h1.trans hcc.symm
      rw [hcc', ih ⟨k.val, hlt⟩ hk]

private theorem padFront_zero (A : CosimpCRing) (q : Nat) (y : (A.obj q).R) :
    padFront A 0 q y = (Nat.zero_add q).symm ▸ y := by
  unfold padFront
  have aux : ∀ (m : Nat) (h : m = q) (z : (A.obj q).R),
      Eq.mpr (congrArg (fun n => (A.obj n).R) h) z = h.symm ▸ z := by
    intro m h z; subst h; rfl
  exact aux (0 + q) (Nat.zero_add q) y

private theorem padFront_succ (A : CosimpCRing) (p q : Nat) (y : (A.obj q).R) :
    padFront A (p + 1) q y =
    (by omega : p + q + 1 = p + 1 + q) ▸
      (A.coface (p + q) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A p q y) := rfl

private theorem coface_padFront_le (A : CosimpCRing) (p q : Nat) (k : Fin (p + q + 2))
    (hk : k.val ≤ p) (y : (A.obj q).R) (h : p + q + 1 = p + 1 + q) :
    h ▸ (A.coface (p + q) k).toFun (padFront A p q y) = padFront A (p + 1) q y := by
  induction p with
  | zero =>
    have hk0 : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (show k.val = 0 by omega)
    rw [hk0]; rfl
  | succ p ih =>
    by_cases hk0 : k.val = 0
    · have hk' : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
      rw [hk']; rfl
    · have hgt : 0 < k.val := by omega
      have h1 : p + q + 1 = p + 1 + q := by omega
      have h2 : p + q + 1 + 1 = p + 1 + q + 1 := by omega
      rw [padFront_succ A (p + 1) q y]
      conv => lhs; rw [padFront_succ A p q y]
      have hcf := cast_coface_eq A h1 h2 ⟨k.val, by omega⟩ k rfl
        ((A.coface (p + q) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A p q y))
      rw [← hcf, cast_trans]
      have hcc := A.coface_coface (p + q) ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val, by omega⟩ hgt (padFront A p q y)
      rw [hcc]
      dsimp only
      have hih := ih ⟨k.val - 1, by omega⟩ (show k.val - 1 ≤ p by omega) h1
      have hcf0 := cast_coface_eq A h1 h2 ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ rfl
        ((A.coface (p + q) ⟨k.val - 1, by omega⟩).toFun (padFront A p q y))
      rw [← hih]
      have h1' : (A.coface (p + 1 + q) ⟨0, Nat.zero_lt_succ _⟩).toFun
            (h1 ▸ (A.coface (p + q) ⟨k.val - 1, by omega⟩).toFun (padFront A p q y)) =
          h2 ▸ (A.coface (p + q + 1) ⟨0, Nat.zero_lt_succ _⟩).toFun
            ((A.coface (p + q) ⟨k.val - 1, by omega⟩).toFun (padFront A p q y)) := hcf0.symm
      rw [h1', cast_trans]

private theorem coface_padFront_ge (A : CosimpCRing) (p q : Nat) (k : Fin (q + 2))
    (y : (A.obj q).R) :
    (A.coface (p + q) ⟨p + k.val, by omega⟩).toFun (padFront A p q y) =
    padFront A p (q + 1) ((A.coface q k).toFun y) := by
  induction p with
  | zero =>
    rw [padFront_zero, padFront_zero]
    exact (cast_coface_eq A (Nat.zero_add q).symm (Nat.zero_add (q + 1)).symm k
      ⟨0 + k.val, by omega⟩ (show k.val = 0 + k.val by omega) y).symm
  | succ p ih =>
    rw [padFront_succ A p q y, padFront_succ A p (q + 1)]
    have h1 : p + q + 1 = p + 1 + q := by omega
    have h2 : p + q + 1 + 1 = p + 1 + q + 1 := by omega
    have hcf := cast_coface_eq A h1 h2 ⟨p + 1 + k.val, by omega⟩ ⟨p + 1 + k.val, by omega⟩ rfl
      ((A.coface (p + q) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A p q y))
    rw [← hcf]
    have hcc := A.coface_coface (p + q) ⟨0, Nat.zero_lt_succ _⟩ ⟨p + 1 + k.val, by omega⟩
      (show 0 < p + 1 + k.val by omega) (padFront A p q y)
    rw [hcc]
    have hsub : p + 1 + k.val - 1 = p + k.val := by omega
    have hfin : (⟨p + 1 + k.val - 1, by omega⟩ : Fin (p + q + 2)) = ⟨p + k.val, by omega⟩ :=
      Fin.ext hsub
    rw [hfin, ih]
    rfl

private theorem padBack_padBack (A : CosimpCRing) (p q r : Nat) (x : (A.obj p).R)
    (h : p + q + r = p + (q + r)) :
    h ▸ padBack A (p + q) r (padBack A p q x) = padBack A p (q + r) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change h ▸ (A.coface (p + q + r) ⟨p + q + r + 1, Nat.lt_succ_self _⟩).toFun
        (padBack A (p + q) r (padBack A p q x)) =
      (A.coface (p + (q + r)) ⟨p + (q + r) + 1, Nat.lt_succ_self _⟩).toFun
        (padBack A p (q + r) x)
    have hr : p + q + r = p + (q + r) := by omega
    rw [← ih hr]
    exact cast_coface_eq A hr h ⟨p + q + r + 1, Nat.lt_succ_self _⟩ ⟨p + (q + r) + 1, Nat.lt_succ_self _⟩
      (by omega) _

private theorem padFront_padFront (A : CosimpCRing) (p q r : Nat) (z : (A.obj r).R)
    (h : p + q + r = p + (q + r)) :
    h ▸ padFront A (p + q) r z = padFront A p (q + r) (padFront A q r z) := by
  induction p with
  | zero =>
    rw [padFront_zero]
    have aux : ∀ (m : Nat) (hm : m = q) (heq : m + r = 0 + (q + r)),
        heq ▸ padFront A m r z = (Nat.zero_add (q + r)).symm ▸ padFront A q r z := by
      intro m hm heq; subst hm; rfl
    exact aux (0 + q) (Nat.zero_add q) h
  | succ p ih =>
    have h1 : p + 1 + q = p + q + 1 := by omega
    have hp : p + q + r = p + (q + r) := by omega
    have h2 : p + q + r + 1 = p + 1 + q + r := by omega
    have hpf : padFront A (p + 1 + q) r z =
        h2 ▸ (A.coface (p + q + r) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A (p + q) r z) := by
      have aux : ∀ (m : Nat) (hm : m = p + q + 1),
          padFront A m r z = (congrArg (· + r) hm.symm) ▸ padFront A (p + q + 1) r z := by
        intro m hm; subst hm; rfl
      rw [aux (p + 1 + q) h1, padFront_succ, cast_trans]
    rw [hpf, padFront_succ, cast_trans, ← ih hp]
    have hcf := cast_coface_eq A hp (by omega : p + q + r + 1 = p + (q + r) + 1)
      ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ rfl (padFront A (p + q) r z)
    rw [← hcf, cast_trans]

private theorem padFront_padBack (A : CosimpCRing) (p q r : Nat) (y : (A.obj q).R)
    (h : p + q + r = p + (q + r)) :
    h ▸ padBack A (p + q) r (padFront A p q y) = padFront A p (q + r) (padBack A q r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change h ▸ (A.coface (p + q + r) ⟨p + q + r + 1, Nat.lt_succ_self _⟩).toFun
        (padBack A (p + q) r (padFront A p q y)) =
      padFront A p (q + r + 1)
        ((A.coface (q + r) ⟨q + r + 1, Nat.lt_succ_self _⟩).toFun (padBack A q r y))
    have hr : p + q + r = p + (q + r) := by omega
    rw [← coface_padFront_ge A p (q + r) ⟨q + r + 1, Nat.lt_succ_self _⟩ (padBack A q r y)]
    rw [← ih hr]
    exact cast_coface_eq A hr h ⟨p + q + r + 1, Nat.lt_succ_self _⟩ ⟨p + (q + r + 1), by omega⟩
      (by omega) _

private theorem coface_padGap_le (A : CosimpCRing) (j p r : Nat) (hj : j < p)
    (k : Fin (p + 2)) (hk : k.val ≤ j) (x : (A.obj p).R)
    (h : p + 1 + r = p + r + 1) :
    (A.coface (p + r) ⟨k.val, by omega⟩).toFun (padGap A j p r hj x) =
    h ▸ padGap A (j + 1) (p + 1) r (Nat.succ_lt_succ hj) ((A.coface p k).toFun x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (A.coface (p + r + 1) ⟨k.val, by omega⟩).toFun
        ((A.coface (p + r) ⟨j + 1, by omega⟩).toFun (padGap A j p r hj x)) =
      h ▸ (A.coface (p + 1 + r) ⟨j + 2, by omega⟩).toFun
        (padGap A (j + 1) (p + 1) r (Nat.succ_lt_succ hj) ((A.coface p k).toFun x))
    have hcc := A.coface_coface (p + r) ⟨k.val, by omega⟩ ⟨j + 2, by omega⟩
      (show k.val < j + 2 by omega) (padGap A j p r hj x)
    have hsub : (⟨(⟨j + 2, by omega⟩ : Fin (p + r + 3)).val - 1, by omega⟩ : Fin (p + r + 2)) = ⟨j + 1, by omega⟩ := Fin.ext (show j + 2 - 1 = j + 1 by omega)
    rw [hsub] at hcc
    rw [← hcc]
    have hr : p + 1 + r = p + r + 1 := by omega
    rw [ih hr]
    exact (cast_coface_eq A hr h ⟨j + 2, by omega⟩ ⟨j + 2, by omega⟩ rfl _).symm

private theorem coface_padGap_mid (A : CosimpCRing) (j p r : Nat) (hj : j < p)
    (k : Fin (p + r + 2)) (hk1 : j + 1 ≤ k.val) (hk2 : k.val ≤ j + r + 1) (x : (A.obj p).R) :
    (A.coface (p + r) k).toFun (padGap A j p r hj x) = padGap A j p (r + 1) hj x := by
  induction r with
  | zero =>
    have hk : k = ⟨j + 1, by omega⟩ := Fin.ext (show k.val = j + 1 by omega)
    rw [hk]; rfl
  | succ r ih =>
    by_cases hkj : k.val = j + 1
    · have hk : k = ⟨j + 1, by omega⟩ := Fin.ext hkj
      rw [hk]; rfl
    · have hgt : j + 1 < k.val := by omega
      change (A.coface (p + r + 1) k).toFun
          ((A.coface (p + r) ⟨j + 1, by omega⟩).toFun (padGap A j p r hj x)) =
        (A.coface (p + r + 1) ⟨j + 1, by omega⟩).toFun (padGap A j p (r + 1) hj x)
      have hcc := A.coface_coface (p + r) ⟨j + 1, by omega⟩ k hgt (padGap A j p r hj x)
      rw [hcc, ih ⟨k.val - 1, by omega⟩ (show j + 1 ≤ k.val - 1 by omega) (show k.val - 1 ≤ j + r + 1 by omega)]

private theorem coface_padGap_gt (A : CosimpCRing) (j p r : Nat) (hj : j < p)
    (k : Fin (p + 2)) (hk : j + 1 < k.val) (x : (A.obj p).R)
    (h : p + 1 + r = p + r + 1) :
    (A.coface (p + r) ⟨k.val + r, by omega⟩).toFun (padGap A j p r hj x) =
    h ▸ padGap A j (p + 1) r (Nat.lt_succ_of_lt hj) ((A.coface p k).toFun x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (A.coface (p + r + 1) ⟨k.val + (r + 1), by omega⟩).toFun
        ((A.coface (p + r) ⟨j + 1, by omega⟩).toFun (padGap A j p r hj x)) =
      h ▸ (A.coface (p + 1 + r) ⟨j + 1, by omega⟩).toFun
        (padGap A j (p + 1) r (Nat.lt_succ_of_lt hj) ((A.coface p k).toFun x))
    have hgt : j + 1 < k.val + (r + 1) := by omega
    have hcc := A.coface_coface (p + r) ⟨j + 1, by omega⟩ ⟨k.val + (r + 1), by omega⟩
      hgt (padGap A j p r hj x)
    rw [hcc]
    have hsub : (⟨(⟨k.val + (r + 1), by omega⟩ : Fin (p + r + 3)).val - 1, by omega⟩ : Fin (p + r + 2)) = ⟨k.val + r, by omega⟩ :=
      Fin.ext (show k.val + (r + 1) - 1 = k.val + r by omega)
    rw [hsub]
    have hr : p + 1 + r = p + r + 1 := by omega
    rw [ih hr]
    exact (cast_coface_eq A hr h ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩ rfl _).symm

private theorem padGap_zero_d0 (A : CosimpCRing) (p r : Nat) (x : (A.obj p).R)
    (h : p + 1 + r = r + 1 + p) :
    h ▸ padGap A 0 (p + 1) r (Nat.zero_lt_succ p) ((A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x) =
    padFront A (r + 1) p x := by
  induction r with
  | zero =>
    change h ▸ (A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x =
      (by omega : 0 + p + 1 = 0 + 1 + p) ▸
        (A.coface (0 + p) ⟨0, Nat.zero_lt_succ _⟩).toFun (padFront A 0 p x)
    rw [padFront_zero]
    have h0 : p = 0 + p := (Nat.zero_add p).symm
    have hcf := cast_coface_eq A h0 (by omega : p + 1 = 0 + p + 1)
      ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ rfl x
    rw [← hcf, cast_trans]
  | succ r ih =>
    change h ▸ (A.coface (p + 1 + r) ⟨1, by omega⟩).toFun
        (padGap A 0 (p + 1) r (Nat.zero_lt_succ p) ((A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x)) =
      padFront A (r + 1 + 1) p x
    have hr : p + 1 + r = r + 1 + p := by omega
    have h1 : r + 1 + p + 1 = r + 1 + 1 + p := by omega
    rw [← coface_padFront_le A (r + 1) p ⟨1, by omega⟩ (show 1 ≤ r + 1 by omega) x h1]
    rw [← ih hr]
    have hcf := cast_coface_eq A hr (by omega : p + 1 + r + 1 = r + 1 + p + 1)
      ⟨1, by omega⟩ ⟨1, by omega⟩ rfl
      (padGap A 0 (p + 1) r (Nat.zero_lt_succ p) ((A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x))
    rw [← hcf, cast_trans]

private theorem padGap_last_dlast (A : CosimpCRing) (p r : Nat) (x : (A.obj p).R)
    (h : p + 1 + r = p + (r + 1)) :
    h ▸ padGap A p (p + 1) r (Nat.lt_succ_self p)
      ((A.coface p ⟨p + 1, Nat.lt_succ_self _⟩).toFun x) =
    padBack A p (r + 1) x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change h ▸ (A.coface (p + 1 + r) ⟨p + 1, by omega⟩).toFun
        (padGap A p (p + 1) r (Nat.lt_succ_self p) ((A.coface p ⟨p + 1, Nat.lt_succ_self _⟩).toFun x)) =
      padBack A p (r + 1 + 1) x
    have hr : p + 1 + r = p + (r + 1) := by omega
    rw [← coface_padBack_gt A p (r + 1) ⟨p + 1, by omega⟩ (Nat.lt_succ_self p) x]
    rw [← ih hr]
    exact cast_coface_eq A hr h ⟨p + 1, by omega⟩ ⟨p + 1, by omega⟩ rfl _

private theorem padGap_d_j (A : CosimpCRing) (j p r : Nat) (hj : j < p) (x : (A.obj p).R)
    (h : p + 1 + r = p + (r + 1)) :
    h ▸ padGap A (j + 1) (p + 1) r (Nat.succ_lt_succ hj)
      ((A.coface p ⟨j + 1, by omega⟩).toFun x) =
    padGap A j p (r + 1) hj x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change h ▸ (A.coface (p + 1 + r) ⟨j + 2, by omega⟩).toFun
        (padGap A (j + 1) (p + 1) r (Nat.succ_lt_succ hj) ((A.coface p ⟨j + 1, by omega⟩).toFun x)) =
      padGap A j p (r + 1 + 1) hj x
    have hr : p + 1 + r = p + (r + 1) := by omega
    rw [← coface_padGap_mid A j p (r + 1) hj ⟨j + 2, by omega⟩ (show j + 1 ≤ j + 2 by omega)
      (show j + 2 ≤ j + (r + 1) + 1 by omega) x]
    rw [← ih hr]
    exact cast_coface_eq A hr h ⟨j + 2, by omega⟩ ⟨j + 2, by omega⟩ rfl _

private theorem padGap_d_jsucc (A : CosimpCRing) (j p r : Nat) (hj : j < p) (x : (A.obj p).R)
    (h : p + 1 + r = p + (r + 1)) :
    h ▸ padGap A j (p + 1) r (Nat.lt_succ_of_lt hj)
      ((A.coface p ⟨j + 1, by omega⟩).toFun x) =
    padGap A j p (r + 1) hj x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change h ▸ (A.coface (p + 1 + r) ⟨j + 1, by omega⟩).toFun
        (padGap A j (p + 1) r (Nat.lt_succ_of_lt hj) ((A.coface p ⟨j + 1, by omega⟩).toFun x)) =
      (A.coface (p + (r + 1)) ⟨j + 1, by omega⟩).toFun (padGap A j p (r + 1) hj x)
    have hr : p + 1 + r = p + (r + 1) := by omega
    rw [← ih hr]
    exact cast_coface_eq A hr h ⟨j + 1, by omega⟩ ⟨j + 1, by omega⟩ rfl _

/-! ### 4. Part (1): `delta^2 = 0`, `cup_assoc`, Leibniz rule, and naturality -/

private theorem coboundary_coboundary (A : CosimpCRing) (n : Nat) (x : (A.obj n).R) :
    coboundary A (n + 1) (coboundary A n x) = (A.obj (n + 2)).zero := by
  unfold coboundary
  have h1 : ∀ j : Fin (n + 3),
      signMul (A.obj (n + 2)) j.val
        ((A.coface (n + 1) j).toFun
          (ringSum (A.obj (n + 1)) (n + 2)
            (fun i => signMul (A.obj (n + 1)) i.val ((A.coface n i).toFun x)))) =
      ringSum (A.obj (n + 2)) (n + 2)
        (fun i => signMul (A.obj (n + 2)) (j.val + i.val)
          ((A.coface (n + 1) j).toFun ((A.coface n i).toFun x))) := by
    intro j
    rw [ringSum_map, ringSum_signMul]
    apply ringSum_congr
    intro i
    rw [signMul_map, signMul_add_nat]
  rw [ringSum_congr (A.obj (n + 2)) h1]
  let F : Fin (n + 3) → Fin (n + 3) → (A.obj (n + 2)).R := fun j i =>
    if hij : i.val < j.val then
      signMul (A.obj (n + 2)) (j.val + i.val)
        ((A.coface (n + 1) j).toFun ((A.coface n ⟨i.val, by omega⟩).toFun x))
    else if hji : j.val < i.val then
      signMul (A.obj (n + 2)) (j.val + (i.val - 1))
        ((A.coface (n + 1) j).toFun ((A.coface n ⟨i.val - 1, by omega⟩).toFun x))
    else
      (A.obj (n + 2)).zero
  have hrow : ∀ j : Fin (n + 3),
      ringSum (A.obj (n + 2)) (n + 2)
        (fun i => signMul (A.obj (n + 2)) (j.val + i.val)
          ((A.coface (n + 1) j).toFun ((A.coface n i).toFun x))) =
      ringSum (A.obj (n + 2)) (n + 3) (fun i => F j i) := by
    intro j
    have hsplit1 := ringSum_split (A.obj (n + 2)) j.val (n + 2 - j.val)
      (fun i : Fin (j.val + (n + 2 - j.val)) =>
        signMul (A.obj (n + 2)) (j.val + i.val)
          ((A.coface (n + 1) j).toFun ((A.coface n ⟨i.val, by omega⟩).toFun x)))
    have heq1 : j.val + (n + 2 - j.val) = n + 2 := by omega
    have hL : ringSum (A.obj (n + 2)) (n + 2)
        (fun i => signMul (A.obj (n + 2)) (j.val + i.val)
          ((A.coface (n + 1) j).toFun ((A.coface n i).toFun x))) =
        (A.obj (n + 2)).add
          (ringSum (A.obj (n + 2)) j.val (fun i =>
            signMul (A.obj (n + 2)) (j.val + i.val)
              ((A.coface (n + 1) j).toFun ((A.coface n ⟨i.val, by omega⟩).toFun x))))
          (ringSum (A.obj (n + 2)) (n + 2 - j.val) (fun k =>
            signMul (A.obj (n + 2)) (j.val + (j.val + k.val))
              ((A.coface (n + 1) j).toFun ((A.coface n ⟨j.val + k.val, by omega⟩).toFun x)))) := by
      rw [ringSum_cast (A.obj (n + 2)) heq1, hsplit1]
    have hsplit2 := ringSum_split (A.obj (n + 2)) j.val (1 + (n + 2 - j.val))
      (fun i : Fin (j.val + (1 + (n + 2 - j.val))) => F j ⟨i.val, by omega⟩)
    have heq2 : j.val + (1 + (n + 2 - j.val)) = n + 3 := by omega
    have hR : ringSum (A.obj (n + 2)) (n + 3) (fun i => F j i) =
        (A.obj (n + 2)).add
          (ringSum (A.obj (n + 2)) j.val (fun i => F j ⟨i.val, by omega⟩))
          (ringSum (A.obj (n + 2)) (1 + (n + 2 - j.val)) (fun k => F j ⟨j.val + k.val, by omega⟩)) := by
      rw [ringSum_cast (A.obj (n + 2)) heq2, hsplit2]
    rw [hL, hR]
    congr 1
    · apply ringSum_congr; intro i
      dsimp only [F]; rw [dif_pos i.isLt]
    · have h1add : 1 + (n + 2 - j.val) = (n + 2 - j.val) + 1 := Nat.add_comm _ _
      have hpeel : ringSum (A.obj (n + 2)) (1 + (n + 2 - j.val)) (fun k => F j ⟨j.val + k.val, by omega⟩) =
          (A.obj (n + 2)).add
            (F j ⟨j.val + 0, by omega⟩)
            (ringSum (A.obj (n + 2)) (n + 2 - j.val) (fun k => F j ⟨j.val + (k.val + 1), by omega⟩)) := by
        have hcast : ∀ m (hm : m = (n + 2 - j.val) + 1) (g : Fin m → (A.obj (n + 2)).R),
            ringSum (A.obj (n + 2)) m g = ringSum (A.obj (n + 2)) ((n + 2 - j.val) + 1) (fun i => g ⟨i.val, by omega⟩) := by
          intro m hm g; subst hm; rfl
        rw [hcast _ h1add _, ringSum_succ_zero]
      rw [hpeel]
      have hdiag0 : F j ⟨j.val + 0, by omega⟩ = (A.obj (n + 2)).zero := by
        dsimp only [F]
        have h1' : ¬ (j.val + 0 < j.val) := by omega
        have h2' : ¬ (j.val < j.val + 0) := by omega
        rw [dif_neg h1', dif_neg h2']
      rw [hdiag0, (A.obj (n + 2)).zero_add]
      apply ringSum_congr; intro k
      dsimp only [F]
      have h1' : ¬ (j.val + (k.val + 1) < j.val) := by omega
      have h2' : j.val < j.val + (k.val + 1) := by omega
      rw [dif_neg h1', dif_pos h2']
      have hsub : j.val + (k.val + 1) - 1 = j.val + k.val := by omega
      simp only [hsub]
  rw [ringSum_congr (A.obj (n + 2)) hrow]
  apply ringSum_cancel_antisym (A.obj (n + 2)) (n + 3) F
  · intro i
    dsimp only [F]
    rw [dif_neg (Nat.lt_irrefl _), dif_neg (Nat.lt_irrefl _)]
  · intro i j hij
    dsimp only [F]
    have hnot : ¬ (j.val < i.val) := by omega
    rw [dif_neg hnot, dif_pos hij, dif_pos hij]
    have hcc := A.coface_coface n ⟨i.val, by omega⟩ j hij x
    have hi' : (⟨i.val, Nat.lt_succ_of_lt (by omega : i.val < n + 2)⟩ : Fin (n + 3)) = i := Fin.ext rfl
    rw [hi'] at hcc
    rw [hcc]
    have hpar : j.val + i.val = (i.val + (j.val - 1)) + 1 := by omega
    rw [hpar, signMul_succ, add_right_neg]

private theorem cup_assoc (A : CosimpCRing) (p q r : Nat)
    (x : (A.obj p).R) (y : (A.obj q).R) (z : (A.obj r).R) :
    (have h : p + q + r = p + (q + r) := Nat.add_assoc p q r
     h ▸ cup A (p + q) r (cup A p q x y) z) = cup A p (q + r) x (cup A q r y z) := by
  have h : p + q + r = p + (q + r) := Nat.add_assoc p q r
  unfold cup
  have hpb_mul : ∀ (m s : Nat) (a b : (A.obj m).R),
      padBack A m s ((A.obj m).mul a b) = (A.obj (m + s)).mul (padBack A m s a) (padBack A m s b) := by
    intro m s a b
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, RingHom.map_mul]; rfl
  have hpf_mul : ∀ (s m : Nat) (a b : (A.obj m).R),
      padFront A s m ((A.obj m).mul a b) = (A.obj (s + m)).mul (padFront A s m a) (padFront A s m b) := by
    intro s m a b
    induction s with
    | zero =>
      rw [padFront_zero, padFront_zero, padFront_zero, cast_mul]
    | succ s ih =>
      rw [padFront_succ, padFront_succ, padFront_succ, ih, RingHom.map_mul, cast_mul]
  rw [hpb_mul, hpf_mul, cast_mul, cast_mul, (A.obj (p + (q + r))).mul_assoc]
  rw [padBack_padBack A p q r x h, padFront_padBack A p q r y h, padFront_padFront A p q r z h]

private theorem coboundary_cup (A : CosimpCRing) (p q : Nat)
    (x : (A.obj p).R) (y : (A.obj q).R) :
    coboundary A (p + q) (cup A p q x y) =
      (A.obj (p + q + 1)).add
        (have h1 : p + 1 + q = p + q + 1 := by omega
         h1 ▸ cup A (p + 1) q (coboundary A p x) y)
        (signMul (A.obj (p + q + 1)) p (cup A p (q + 1) x (coboundary A q y))) := by
  have h1 : p + 1 + q = p + q + 1 := by omega
  have hpb_sum : ∀ (m s k : Nat) (f : Fin k → (A.obj m).R),
      padBack A m s (ringSum (A.obj m) k f) =
      ringSum (A.obj (m + s)) k (fun i => padBack A m s (f i)) := by
    intro m s k f
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, ringSum_map]; rfl
  have hpb_sign : ∀ (m s k : Nat) (a : (A.obj m).R),
      padBack A m s (signMul (A.obj m) k a) = signMul (A.obj (m + s)) k (padBack A m s a) := by
    intro m s k a
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, signMul_map]; rfl
  have hpf_sum : ∀ (s m k : Nat) (f : Fin k → (A.obj m).R),
      padFront A s m (ringSum (A.obj m) k f) =
      ringSum (A.obj (s + m)) k (fun i => padFront A s m (f i)) := by
    intro s m k f
    induction s with
    | zero => rw [padFront_zero, cast_ringSum]; apply ringSum_congr; intro i; rw [padFront_zero]
    | succ s ih =>
      rw [padFront_succ, ih, ringSum_map, cast_ringSum]
      apply ringSum_congr; intro i; rw [padFront_succ]
  have hpf_sign : ∀ (s m k : Nat) (a : (A.obj m).R),
      padFront A s m (signMul (A.obj m) k a) = signMul (A.obj (s + m)) k (padFront A s m a) := by
    intro s m k a
    induction s with
    | zero => rw [padFront_zero, padFront_zero, cast_signMul]
    | succ s ih => rw [padFront_succ, padFront_succ, ih, signMul_map, cast_signMul]
  -- Expand LHS: split sum of length p + q + 2 = (p + 1) + (q + 1)
  have hlhs : coboundary A (p + q) (cup A p q x y) =
      (A.obj (p + q + 1)).add
        (ringSum (A.obj (p + q + 1)) (p + 1) (fun i =>
          signMul (A.obj (p + q + 1)) i.val
            ((A.obj (p + q + 1)).mul
              (h1 ▸ padBack A (p + 1) q ((A.coface p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun x))
              (h1 ▸ padFront A (p + 1) q y))))
        (ringSum (A.obj (p + q + 1)) (q + 1) (fun j =>
          signMul (A.obj (p + q + 1)) (p + 1 + j.val)
            ((A.obj (p + q + 1)).mul
              (padBack A p (q + 1) x)
              (padFront A p (q + 1) ((A.coface q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).toFun y))))) := by
    unfold coboundary cup
    have hsplit := ringSum_split (A.obj (p + q + 1)) (p + 1) (q + 1)
      (fun k : Fin ((p + 1) + (q + 1)) =>
        signMul (A.obj (p + q + 1)) k.val
          ((A.coface (p + q) ⟨k.val, by omega⟩).toFun
            ((A.obj (p + q)).mul (padBack A p q x) (padFront A p q y))))
    have hlen : (p + 1) + (q + 1) = p + q + 2 := by omega
    rw [ringSum_cast (A.obj (p + q + 1)) hlen, hsplit]
    congr 1
    · apply ringSum_congr; intro i
      dsimp only
      rw [RingHom.map_mul]
      rw [coface_padBack_le A p q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x h1]
      have hpf := coface_padFront_le A p q ⟨i.val, by omega⟩ (show i.val ≤ p by omega) y h1.symm
      have hpf' : (A.coface (p + q) ⟨i.val, by omega⟩).toFun (padFront A p q y) =
          h1 ▸ padFront A (p + 1) q y := (cast_eq_iff h1.symm _ _).mp hpf
      rw [hpf']
    · apply ringSum_congr; intro j
      dsimp only
      rw [RingHom.map_mul]
      rw [coface_padBack_gt A p q ⟨p + 1 + j.val, by omega⟩ (show p < p + 1 + j.val by omega) x]
      have hidx : (⟨p + 1 + j.val, by omega⟩ : Fin (p + q + 2)) = ⟨p + (j.val + 1), by omega⟩ :=
        Fin.ext (show p + 1 + j.val = p + (j.val + 1) by omega)
      rw [hidx, coface_padFront_ge A p q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ y]
  -- Expand RHS first summand: peel off last term (index p + 1)
  have hrhs1 : (h1 ▸ cup A (p + 1) q (coboundary A p x) y) =
      (A.obj (p + q + 1)).add
        (ringSum (A.obj (p + q + 1)) (p + 1) (fun i =>
          signMul (A.obj (p + q + 1)) i.val
            ((A.obj (p + q + 1)).mul
              (h1 ▸ padBack A (p + 1) q ((A.coface p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun x))
              (h1 ▸ padFront A (p + 1) q y))))
        (signMul (A.obj (p + q + 1)) (p + 1)
          ((A.obj (p + q + 1)).mul
            (padBack A p (q + 1) x)
            (h1 ▸ padFront A (p + 1) q y))) := by
    unfold cup coboundary
    rw [hpb_sum, ringSum_mul_right, cast_ringSum]
    change (A.obj (p + q + 1)).add
        (ringSum (A.obj (p + q + 1)) (p + 1) (fun i =>
          h1 ▸ (A.obj (p + 1 + q)).mul
            (padBack A (p + 1) q (signMul (A.obj (p + 1)) i.val ((A.coface p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).toFun x)))
            (padFront A (p + 1) q y)))
        (h1 ▸ (A.obj (p + 1 + q)).mul
          (padBack A (p + 1) q (signMul (A.obj (p + 1)) (p + 1) ((A.coface p ⟨p + 1, Nat.lt_succ_self _⟩).toFun x)))
          (padFront A (p + 1) q y)) = _
    congr 1
    · apply ringSum_congr; intro i
      rw [hpb_sign, signMul_mul_left, cast_signMul, cast_mul]
    · rw [hpb_sign, signMul_mul_left, cast_signMul, cast_mul]
      congr 1; congr 1
      have hpb_eq := coface_padBack_le A p q ⟨p + 1, Nat.lt_succ_self _⟩ x h1
      rw [← hpb_eq, coface_padBack_gt A p q ⟨p + 1, by omega⟩ (Nat.lt_succ_self p) x]
  -- Expand RHS second summand: peel off first term (index 0)
  have hrhs2 : signMul (A.obj (p + q + 1)) p (cup A p (q + 1) x (coboundary A q y)) =
      (A.obj (p + q + 1)).add
        (signMul (A.obj (p + q + 1)) p
          ((A.obj (p + q + 1)).mul
            (padBack A p (q + 1) x)
            (h1 ▸ padFront A (p + 1) q y)))
        (ringSum (A.obj (p + q + 1)) (q + 1) (fun j =>
          signMul (A.obj (p + q + 1)) (p + 1 + j.val)
            ((A.obj (p + q + 1)).mul
              (padBack A p (q + 1) x)
              (padFront A p (q + 1) ((A.coface q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).toFun y))))) := by
    unfold cup coboundary
    rw [hpf_sum, ringSum_mul_left]
    change signMul (A.obj (p + q + 1)) p (ringSum (A.obj (p + q + 1)) (q + 2) _) = _
    rw [ringSum_signMul, ringSum_succ_zero]
    congr 1
    · rw [hpf_sign, signMul_mul_right]
      change signMul (A.obj (p + q + 1)) p (signMul (A.obj (p + q + 1)) 0 _) = _
      rw [← signMul_add_nat]
      have h0 : p + 0 = p := Nat.add_zero p
      rw [h0]
      congr 1; congr 1
      rw [← coface_padFront_ge A p q ⟨0, Nat.zero_lt_succ _⟩ y]
      have hpf := coface_padFront_le A p q ⟨p + 0, by omega⟩ (show p + 0 ≤ p by omega) y h1.symm
      exact (cast_eq_iff h1.symm _ _).mp hpf
    · apply ringSum_congr; intro j
      rw [hpf_sign, signMul_mul_right]
      change signMul (A.obj (p + q + 1)) p (signMul (A.obj (p + q + 1)) (j.val + 1) _) = _
      rw [← signMul_add_nat]
      have hpar : p + (j.val + 1) = p + 1 + j.val := by omega
      rw [hpar]; rfl
  -- Combine and cancel the middle boundary terms
  rw [hlhs, hrhs1, hrhs2]
  have hcancel : (A.obj (p + q + 1)).add
      (signMul (A.obj (p + q + 1)) (p + 1)
        ((A.obj (p + q + 1)).mul (padBack A p (q + 1) x) (h1 ▸ padFront A (p + 1) q y)))
      (signMul (A.obj (p + q + 1)) p
        ((A.obj (p + q + 1)).mul (padBack A p (q + 1) x) (h1 ▸ padFront A (p + 1) q y))) =
      (A.obj (p + q + 1)).zero := by
    rw [signMul_succ, (A.obj (p + q + 1)).add_left_neg]
  rw [(A.obj (p + q + 1)).add_assoc, ← (A.obj (p + q + 1)).add_assoc
      (signMul (A.obj (p + q + 1)) (p + 1) _), hcancel, (A.obj (p + q + 1)).zero_add]

private theorem map_coboundary {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (n : Nat) (x : (A.obj n).R) :
    (f.level (n + 1)).toFun (coboundary A n x) = coboundary B n ((f.level n).toFun x) := by
  unfold coboundary
  rw [ringSum_map]
  apply ringSum_congr; intro i
  rw [signMul_map, f.comm_coface]

private theorem map_padBack {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (p q : Nat) (x : (A.obj p).R) :
    (f.level (p + q)).toFun (padBack A p q x) = padBack B p q ((f.level p).toFun x) := by
  induction q with
  | zero => rfl
  | succ q ih => change (f.level (p + q + 1)).toFun ((A.coface (p + q) _).toFun (padBack A p q x)) = _; rw [f.comm_coface, ih]; rfl

private theorem map_padFront {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (p q : Nat) (y : (A.obj q).R) :
    (f.level (p + q)).toFun (padFront A p q y) = padFront B p q ((f.level q).toFun y) := by
  induction p with
  | zero => rw [padFront_zero, padFront_zero, level_cast]
  | succ p ih => rw [padFront_succ, padFront_succ, level_cast, f.comm_coface, ih]

private theorem map_padGap {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (j p r : Nat) (hj : j < p) (x : (A.obj p).R) :
    (f.level (p + r)).toFun (padGap A j p r hj x) = padGap B j p r hj ((f.level p).toFun x) := by
  induction r with
  | zero => rfl
  | succ r ih => change (f.level (p + r + 1)).toFun ((A.coface (p + r) _).toFun (padGap A j p r hj x)) = _; rw [f.comm_coface, ih]; rfl

private theorem map_cup {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (p q : Nat) (x : (A.obj p).R) (y : (A.obj q).R) :
    (f.level (p + q)).toFun (cup A p q x y) =
    cup B p q ((f.level p).toFun x) ((f.level q).toFun y) := by
  unfold cup
  rw [(f.level (p + q)).map_mul, map_padBack, map_padFront]

private theorem map_cup1 {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (p q : Nat) (hq : 1 ≤ q) (x : (A.obj p).R) (y : (A.obj q).R) :
    (f.level (p + q - 1)).toFun (cup1 A p q hq x y) =
    cup1 B p q hq ((f.level p).toFun x) ((f.level q).toFun y) := by
  unfold cup1 cup1Left cup1Right
  rw [ringSum_map]
  apply ringSum_congr; intro j
  rw [(f.level (p + q - 1)).map_mul, level_cast, level_cast, map_padGap, map_padFront, map_padBack]

private theorem map_massey {A B : CosimpCRing} (f : CosimpCRingHom A B)
    (p q r : Nat) (x : (A.obj p).R) (y : (A.obj q).R) (z : (A.obj r).R)
    (w : (A.obj (p + q + r - 1)).R) (hM : InMasseyTriple A p q r x y z w) :
    InMasseyTriple B p q r ((f.level p).toFun x) ((f.level q).toFun y)
      ((f.level r).toFun z) ((f.level (p + q + r - 1)).toFun w) := by
  rcases hM with ⟨hpq, hqr, hx, hy, hz, s, t, hs, ht, hw⟩
  refine ⟨hpq, hqr, ?_, ?_, ?_, (f.level (p + q - 1)).toFun s, (f.level (q + r - 1)).toFun t, ?_, ?_, ?_⟩
  · unfold IsCocycle at hx ⊢
    rw [← map_coboundary, hx, (f.level (p + 1)).map_zero]
  · unfold IsCocycle at hy ⊢
    rw [← map_coboundary, hy, (f.level (q + 1)).map_zero]
  · unfold IsCocycle at hz ⊢
    rw [← map_coboundary, hz, (f.level (r + 1)).map_zero]
  · dsimp only; rw [← map_coboundary, ← level_cast, hs, map_cup]
  · dsimp only; rw [← map_coboundary, ← level_cast, ht, map_cup]
  · rw [hw, (f.level (p + q + r - 1)).map_add, signMul_map, level_cast, level_cast, map_cup, map_cup]

/-! ### 5. Part (2): Steenrod `cup1` Hirsch identity & well-definedness of `Sq^{n-1}` in char 2 -/

private theorem coboundary_char2 (A : CosimpCRing) (hA : IsChar2 A) (n : Nat) (x : (A.obj n).R) :
    coboundary A n x = ringSum (A.obj (n + 1)) (n + 2) (fun i => (A.coface n i).toFun x) := by
  unfold coboundary
  apply ringSum_congr; intro i
  exact signMul_char2 (A.obj (n + 1)) (hA (n + 1)) i.val _

private theorem coboundary_cup1_char2 (A : CosimpCRing) (hA : IsChar2 A)
    (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : (A.obj p).R) (y : (A.obj q).R) :
    (have h : p + q - 1 + 1 = p + q := by omega
     h ▸ coboundary A (p + q - 1) (cup1 A p q hq x y)) =
    (A.obj (p + q)).add
      ((A.obj (p + q)).add
        (have h1 : (p + 1) + q - 1 = p + q := by omega
         h1 ▸ cup1 A (p + 1) q hq (coboundary A p x) y)
        (have h2 : p + (q + 1) - 1 = p + q := by omega
         h2 ▸ cup1 A p (q + 1) (Nat.le_trans hq (Nat.le_succ q)) x (coboundary A q y)))
      ((A.obj (p + q)).add
        (cup A p q x y)
        (have h3 : q + p = p + q := Nat.add_comm q p
         h3 ▸ cup A q p y x)) := by
  have h : p + q - 1 + 1 = p + q := by omega
  have h1 : (p + 1) + q - 1 = p + q := by omega
  have h2 : p + (q + 1) - 1 = p + q := by omega
  have h3 : q + p = p + q := Nat.add_comm q p
  -- Helper lemmas for pushing ringSum through padGap, padBack, padFront
  have hpg_sum : ∀ (j m r k : Nat) (hj : j < m) (f : Fin k → (A.obj m).R),
      padGap A j m r hj (ringSum (A.obj m) k f) =
      ringSum (A.obj (m + r)) k (fun i => padGap A j m r hj (f i)) := by
    intro j m r k hj f
    induction r with
    | zero => rfl
    | succ r ih => simp only [padGap, ih, ringSum_map]; rfl
  have hpb_sum : ∀ (m s k : Nat) (f : Fin k → (A.obj m).R),
      padBack A m s (ringSum (A.obj m) k f) =
      ringSum (A.obj (m + s)) k (fun i => padBack A m s (f i)) := by
    intro m s k f
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, ringSum_map]; rfl
  have hpf_sum : ∀ (s m k : Nat) (f : Fin k → (A.obj m).R),
      padFront A s m (ringSum (A.obj m) k f) =
      ringSum (A.obj (s + m)) k (fun i => padFront A s m (f i)) := by
    intro s m k f
    induction s with
    | zero => rw [padFront_zero, cast_ringSum]; apply ringSum_congr; intro i; rw [padFront_zero]
    | succ s ih =>
      rw [padFront_succ, ih, ringSum_map, cast_ringSum]
      apply ringSum_congr; intro i; rw [padFront_succ]
  -- Define the 5 canonical sum pieces in A.obj (p + q)
  -- Piece A: sum_{j=0}^{p-1} sum_{k=0}^{j} u_{j+1,p+1,q}(d^k x) * v_{j+1,p+1,q}(y)
  let termA : ∀ (j : Fin p) (k : Fin (j.val + 1)), (A.obj (p + q)).R := fun j k =>
    (A.obj (p + q)).mul
      ((by omega : p + 1 + (q - 1) = p + q) ▸
        padGap A (j.val + 1) (p + 1) (q - 1) (Nat.succ_lt_succ j.isLt)
          ((A.coface p ⟨k.val, by omega⟩).toFun x))
      ((by omega : j.val + 1 + (q + (p - 1 - j.val)) = p + q) ▸
        padFront A (j.val + 1) (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y))
  -- Piece B: sum_{j=0}^{p-1} sum_{r=0}^{q-1} u_{j,p,q+1}(x) * v_{j,p,q+1}(d^{r+1} y)
  let termB : ∀ (j : Fin p) (r : Fin q), (A.obj (p + q)).R := fun j r =>
    (A.obj (p + q)).mul
      ((by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x)
      ((by omega : j.val + (q + 1 + (p - 1 - j.val)) = p + q) ▸
        padFront A j.val (q + 1 + (p - 1 - j.val))
          (padBack A (q + 1) (p - 1 - j.val) ((A.coface q ⟨r.val + 1, by omega⟩).toFun y)))
  -- Piece C: sum_{j=0}^{p-1} sum_{t=0}^{p-1-j} u_{j,p+1,q}(d^{j+2+t} x) * v_{j,p+1,q}(y)
  let termC : ∀ (j : Fin p) (t : Fin (p - j.val)), (A.obj (p + q)).R := fun j t =>
    (A.obj (p + q)).mul
      ((by omega : p + 1 + (q - 1) = p + q) ▸
        padGap A j.val (p + 1) (q - 1) (Nat.lt_succ_of_lt j.isLt)
          ((A.coface p ⟨j.val + 2 + t.val, by omega⟩).toFun x))
      ((by omega : j.val + (q + (p - j.val)) = p + q) ▸
        padFront A j.val (q + (p - j.val)) (padBack A q (p - j.val) y))
  -- Piece D (boundary r=0 in x cup1 dy, equals k'=j'+1 in dx cup1 y for j' in 1..p):
  let termD : Fin p → (A.obj (p + q)).R := fun j =>
    (A.obj (p + q)).mul
      ((by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x)
      ((by omega : j.val + (q + 1 + (p - 1 - j.val)) = p + q) ▸
        padFront A j.val (q + 1 + (p - 1 - j.val))
          (padBack A (q + 1) (p - 1 - j.val) ((A.coface q ⟨0, Nat.zero_lt_succ _⟩).toFun y)))
  -- Piece E (boundary r=q+1 in x cup1 dy, equals k'=j'+1 in dx cup1 y for j' in 0..p-1):
  let termE : Fin p → (A.obj (p + q)).R := fun j =>
    (A.obj (p + q)).mul
      ((by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x)
      ((by omega : j.val + (q + 1 + (p - 1 - j.val)) = p + q) ▸
        padFront A j.val (q + 1 + (p - 1 - j.val))
          (padBack A (q + 1) (p - 1 - j.val) ((A.coface q ⟨q + 1, Nat.lt_succ_self _⟩).toFun y)))
  let sumA := ringSum (A.obj (p + q)) p (fun j => ringSum (A.obj (p + q)) (j.val + 1) (termA j))
  let sumB := ringSum (A.obj (p + q)) p (fun j => ringSum (A.obj (p + q)) q (termB j))
  let sumC := ringSum (A.obj (p + q)) p (fun j => ringSum (A.obj (p + q)) (p - j.val) (termC j))
  let sumD := ringSum (A.obj (p + q)) p termD
  let sumE := ringSum (A.obj (p + q)) p termE
  -- (I) Show LHS = sumA + sumB + sumC
  have hLHS : h ▸ coboundary A (p + q - 1) (cup1 A p q hq x y) =
      (A.obj (p + q)).add ((A.obj (p + q)).add sumA sumB) sumC := by
    rw [coboundary_char2 A hA, cast_ringSum]
    unfold cup1
    have hswap : ringSum (A.obj (p + q)) (p + q - 1 + 2)
        (fun k => h ▸ (A.coface (p + q - 1) k).toFun
          (ringSum (A.obj (p + q - 1)) p
            (fun j => (A.obj (p + q - 1)).mul (cup1Left A p q j hq x) (cup1Right A p q j hq y)))) =
        ringSum (A.obj (p + q)) p (fun j =>
          ringSum (A.obj (p + q)) (p + q - 1 + 2) (fun k =>
            h ▸ (A.coface (p + q - 1) k).toFun
              ((A.obj (p + q - 1)).mul (cup1Left A p q j hq x) (cup1Right A p q j hq y)))) := by
      have hm : ∀ k : Fin (p + q - 1 + 2),
          h ▸ (A.coface (p + q - 1) k).toFun
            (ringSum (A.obj (p + q - 1)) p
              (fun j => (A.obj (p + q - 1)).mul (cup1Left A p q j hq x) (cup1Right A p q j hq y))) =
          ringSum (A.obj (p + q)) p (fun j =>
            h ▸ (A.coface (p + q - 1) k).toFun
              ((A.obj (p + q - 1)).mul (cup1Left A p q j hq x) (cup1Right A p q j hq y))) := by
        intro k; rw [ringSum_map, cast_ringSum]
      rw [ringSum_congr (A.obj (p + q)) hm, ringSum_comm]
    rw [hswap]
    rw [← ringSum_add, ← ringSum_add]
    apply ringSum_congr; intro j
    -- Split k in 0..p+q into (j+1) + q + (p-1-j)
    have hlen : ((j.val + 1) + q) + (p - j.val) = p + q - 1 + 2 := by omega
    rw [ringSum_cast (A.obj (p + q)) hlen, ringSum_split, ringSum_split]
    congr 1
    · congr 1
      · -- Region 1: 0 <= k <= j -> termA j k
        apply ringSum_congr; intro k
        dsimp only
        rw [RingHom.map_mul, cast_mul]
        congr 1
        · unfold cup1Left
          have hL := cast_coface_eq A (by omega : p + (q - 1) = p + q - 1)
            (by omega : p + (q - 1) + 1 = p + q - 1 + 1) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ rfl
            (padGap A j.val p (q - 1) j.isLt x)
          rw [← hL, cast_trans, coface_padGap_le A j.val p (q - 1) j.isLt ⟨k.val, by omega⟩
            (show k.val ≤ j.val by omega) x (by omega : p + 1 + (q - 1) = p + (q - 1) + 1), cast_trans]
        · unfold cup1Right
          have hR := cast_coface_eq A (by omega : j.val + (q + (p - 1 - j.val)) = p + q - 1)
            (by omega : j.val + (q + (p - 1 - j.val)) + 1 = p + q - 1 + 1) ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ rfl
            (padFront A j.val (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y))
          rw [← hR, cast_trans]
          have hpf := coface_padFront_le A j.val (q + (p - 1 - j.val)) ⟨k.val, by omega⟩
            (show k.val ≤ j.val by omega) (padBack A q (p - 1 - j.val) y)
            (by omega : j.val + (q + (p - 1 - j.val)) + 1 = j.val + 1 + (q + (p - 1 - j.val)))
          rw [← hpf, cast_trans]
      · -- Region 2: j + 1 <= k <= j + q -> termB j r (k = j + 1 + r)
        apply ringSum_congr; intro r
        dsimp only
        rw [RingHom.map_mul, cast_mul]
        congr 1
        · unfold cup1Left
          have hL := cast_coface_eq A (by omega : p + (q - 1) = p + q - 1)
            (by omega : p + (q - 1) + 1 = p + q - 1 + 1) ⟨j.val + 1 + r.val, by omega⟩ ⟨j.val + 1 + r.val, by omega⟩ rfl
            (padGap A j.val p (q - 1) j.isLt x)
          rw [← hL, cast_trans, coface_padGap_mid A j.val p (q - 1) j.isLt ⟨j.val + 1 + r.val, by omega⟩
            (show j.val + 1 ≤ j.val + 1 + r.val by omega)
            (show j.val + 1 + r.val ≤ j.val + (q - 1) + 1 by omega) x]
          have haux : ∀ (m : Nat) (hm : m = q) (heq : p + m = p + q),
              heq ▸ padGap A j.val p m j.isLt x = (by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x := by
            intro m hm heq; subst hm; rfl
          exact haux (q - 1 + 1) (by omega) _
        · unfold cup1Right
          have hR := cast_coface_eq A (by omega : j.val + (q + (p - 1 - j.val)) = p + q - 1)
            (by omega : j.val + (q + (p - 1 - j.val)) + 1 = p + q - 1 + 1)
            ⟨j.val + (r.val + 1), by omega⟩ ⟨j.val + 1 + r.val, by omega⟩ (show j.val + (r.val + 1) = j.val + 1 + r.val by omega)
            (padFront A j.val (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y))
          rw [← hR, cast_trans, coface_padFront_ge A j.val (q + (p - 1 - j.val)) ⟨r.val + 1, by omega⟩
            (padBack A q (p - 1 - j.val) y)]
          rw [coface_padBack_le A q (p - 1 - j.val) ⟨r.val + 1, by omega⟩ y
            (by omega : q + 1 + (p - 1 - j.val) = q + (p - 1 - j.val) + 1)]
          have hpf_cast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (heq1 : j.val + m1 = p + q) (heq2 : j.val + m2 = p + q) (z : (A.obj m1).R),
              heq2 ▸ padFront A j.val m2 (hm ▸ z) = heq1 ▸ padFront A j.val m1 z := by
            intro m1 m2 hm heq1 heq2 z; subst hm; rfl
          exact hpf_cast _ _ _ (by omega) (by omega) _
    · -- Region 3: j + 1 + q <= k <= p + q -> termC j t (k = j + 1 + q + t)
      apply ringSum_congr; intro t
      dsimp only
      rw [RingHom.map_mul, cast_mul]
      congr 1
      · unfold cup1Left
        have hL := cast_coface_eq A (by omega : p + (q - 1) = p + q - 1)
          (by omega : p + (q - 1) + 1 = p + q - 1 + 1)
          ⟨(j.val + 2 + t.val) + (q - 1), by omega⟩ ⟨j.val + 1 + q + t.val, by omega⟩
          (show (j.val + 2 + t.val) + (q - 1) = j.val + 1 + q + t.val by omega)
          (padGap A j.val p (q - 1) j.isLt x)
        rw [← hL, cast_trans, coface_padGap_gt A j.val p (q - 1) j.isLt ⟨j.val + 2 + t.val, by omega⟩
          (show j.val + 1 < j.val + 2 + t.val by omega) x
          (by omega : p + 1 + (q - 1) = p + (q - 1) + 1), cast_trans]
      · unfold cup1Right
        have hR := cast_coface_eq A (by omega : j.val + (q + (p - 1 - j.val)) = p + q - 1)
          (by omega : j.val + (q + (p - 1 - j.val)) + 1 = p + q - 1 + 1)
          ⟨j.val + (q + 1 + t.val), by omega⟩ ⟨j.val + 1 + q + t.val, by omega⟩
          (show j.val + (q + 1 + t.val) = j.val + 1 + q + t.val by omega)
          (padFront A j.val (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y))
        rw [← hR, cast_trans, coface_padFront_ge A j.val (q + (p - 1 - j.val)) ⟨q + 1 + t.val, by omega⟩
          (padBack A q (p - 1 - j.val) y)]
        rw [coface_padBack_gt A q (p - 1 - j.val) ⟨q + 1 + t.val, by omega⟩
          (show q < q + 1 + t.val by omega) y]
        have hsub : p - 1 - j.val + 1 = p - j.val := by omega
        have hpf_cast : ∀ (m1 m2 : Nat) (hm : m1 = m2) (heq1 : j.val + (q + m1) = p + q) (heq2 : j.val + (q + m2) = p + q),
            heq1 ▸ padFront A j.val (q + m1) (padBack A q m1 y) =
            heq2 ▸ padFront A j.val (q + m2) (padBack A q m2 y) := by
          intro m1 m2 hm heq1 heq2; subst hm; rfl
        exact hpf_cast _ _ hsub (by omega) (by omega)
  -- (II) Show h2 ▸ cup1 A p (q + 1) _ x (coboundary A q y) = sumD + sumB + sumE
  have hCup1Dy : h2 ▸ cup1 A p (q + 1) (Nat.le_trans hq (Nat.le_succ q)) x (coboundary A q y) =
      (A.obj (p + q)).add ((A.obj (p + q)).add sumD sumB) sumE := by
    unfold cup1
    rw [cast_ringSum A h2, coboundary_char2 A hA]
    rw [← ringSum_add, ← ringSum_add]
    apply ringSum_congr; intro j
    rw [cast_mul A h2]
    unfold cup1Left cup1Right
    dsimp only
    rw [hpb_sum, hpf_sum, cast_ringSum A]
    change (A.obj (p + q)).mul (padGap A j.val p q j.isLt x)
      (ringSum (A.obj (p + q)) (q + 2) (fun i =>
        (by omega : j.val + (q + 1 + (p - 1 - j.val)) = p + q) ▸
          padFront A j.val (q + 1 + (p - 1 - j.val))
            (padBack A (q + 1) (p - 1 - j.val) ((A.coface q i).toFun y)))) = _
    rw [ringSum_mul_left]
    -- Peel off last term (q + 1) and first term (0) from sum of length q + 2
    change (A.obj (p + q)).add (ringSum (A.obj (p + q)) (q + 1) _) _ = _
    rw [ringSum_succ_zero]
  -- (III) Show h1 ▸ cup1 A (p + 1) q _ (coboundary A p x) y = (sumA + sumC) + (sumD + sumE) + (cup x y + cup y x)
  have hCup1Dx : h1 ▸ cup1 A (p + 1) q hq (coboundary A p x) y =
      (A.obj (p + q)).add
        ((A.obj (p + q)).add
          ((A.obj (p + q)).add sumA sumC)
          ((A.obj (p + q)).add sumD sumE))
        ((A.obj (p + q)).add (cup A p q x y) (h3 ▸ cup A q p y x)) := by
    unfold cup1
    rw [cast_ringSum, coboundary_char2 A hA]
    -- For each j' in Fin (p + 1), expand the inner sum over k in Fin (p + 2)
    have hrow : ∀ j' : Fin (p + 1),
        h1 ▸ (A.obj (p + 1 + q - 1)).mul
          (cup1Left A (p + 1) q j' hq (ringSum (A.obj (p + 1)) (p + 2) (fun k => (A.coface p k).toFun x)))
          (cup1Right A (p + 1) q j' hq y) =
        ringSum (A.obj (p + q)) (p + 2) (fun k =>
          (A.obj (p + q)).mul
            ((by omega : p + 1 + (q - 1) = p + q) ▸
              padGap A j'.val (p + 1) (q - 1) j'.isLt ((A.coface p k).toFun x))
            ((by omega : j'.val + (q + (p - j'.val)) = p + q) ▸
              padFront A j'.val (q + (p - j'.val)) (padBack A q (p - j'.val) y))) := by
      intro j'
      unfold cup1Left cup1Right
      dsimp only
      rw [hpg_sum, cast_mul A h1, cast_ringSum A, cast_ringSum A, ringSum_mul_right]
      apply ringSum_congr; intro k
      rw [cast_trans, cast_trans]
      congr 1
    rw [ringSum_congr (A.obj (p + q)) hrow]
    -- Split each row j' in Fin (p + 1) into 4 pieces:
    -- k < j' (length j'), k = j', k = j' + 1, k >= j' + 2 (length p - j')
    let rowTerm : Fin (p + 1) → Fin (p + 2) → (A.obj (p + q)).R := fun j' k =>
      (A.obj (p + q)).mul
        ((by omega : p + 1 + (q - 1) = p + q) ▸
          padGap A j'.val (p + 1) (q - 1) j'.isLt ((A.coface p k).toFun x))
        ((by omega : j'.val + (q + (p - j'.val)) = p + q) ▸
          padFront A j'.val (q + (p - j'.val)) (padBack A q (p - j'.val) y))
    have hsplitRow : ∀ j' : Fin (p + 1),
        ringSum (A.obj (p + q)) (p + 2) (rowTerm j') =
        (A.obj (p + q)).add
          ((A.obj (p + q)).add
            (ringSum (A.obj (p + q)) j'.val (fun k => rowTerm j' ⟨k.val, by omega⟩))
            (ringSum (A.obj (p + q)) (p - j'.val) (fun t => rowTerm j' ⟨j'.val + 2 + t.val, by omega⟩)))
          ((A.obj (p + q)).add
            (rowTerm j' ⟨j'.val, by omega⟩)
            (rowTerm j' ⟨j'.val + 1, by omega⟩)) := by
      intro j'
      have hlen : ((j'.val + 1) + 1) + (p - j'.val) = p + 2 := by omega
      rw [ringSum_cast (A.obj (p + q)) hlen, ringSum_split]
      let C := A.obj (p + q)
      let a := ringSum C j'.val (fun k => rowTerm j' ⟨k.val, by omega⟩)
      let b := rowTerm j' ⟨j'.val, by omega⟩
      let c := rowTerm j' ⟨j'.val + 1, by omega⟩
      let d := ringSum C (p - j'.val) (fun t => rowTerm j' ⟨j'.val + 2 + t.val, by omega⟩)
      change C.add (C.add (C.add a b) c) d = C.add (C.add a d) (C.add b c)
      rw [C.add_assoc (C.add a b) c d, C.add_assoc a b (C.add c d)]
      rw [C.add_comm c d, ← C.add_assoc b d c, C.add_comm b d, C.add_assoc d b c]
      rw [← C.add_assoc a d (C.add b c)]
    rw [ringSum_congr (A.obj (p + q)) hsplitRow, ringSum_add, ringSum_add, ringSum_add]
    -- Piece 1: sum_{j'=0}^{p} sum_{k<j'} = sumA (j'=0 term is 0, j'=j+1 matches termA j)
    have hP1 : ringSum (A.obj (p + q)) (p + 1)
        (fun j' => ringSum (A.obj (p + q)) j'.val (fun k => rowTerm j' ⟨k.val, by omega⟩)) = sumA := by
      rw [ringSum_succ_zero]
      have hz0 : ringSum (A.obj (p + q)) 0 (fun k => rowTerm ⟨0, Nat.zero_lt_succ p⟩ ⟨k.val, by omega⟩) = (A.obj (p + q)).zero := rfl
      rw [hz0, (A.obj (p + q)).zero_add]
      apply ringSum_congr; intro j
      apply ringSum_congr; intro k
      dsimp only [rowTerm, termA]
      have hsub : p - (j.val + 1) = p - 1 - j.val := by omega
      congr 1
      have haux : ∀ (m : Nat) (hm : m = p - 1 - j.val) (heq : j.val + 1 + (q + m) = p + q),
          heq ▸ padFront A (j.val + 1) (q + m) (padBack A q m y) =
          (by omega : j.val + 1 + (q + (p - 1 - j.val)) = p + q) ▸
            padFront A (j.val + 1) (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y) := by
        intro m hm heq; subst hm; rfl
      exact haux (p - (j.val + 1)) hsub _
    -- Piece 2: sum_{j'=0}^{p} sum_{t<p-j'} = sumC (j'=p term is 0, j'=j matches termC j)
    have hP2 : ringSum (A.obj (p + q)) (p + 1)
        (fun j' => ringSum (A.obj (p + q)) (p - j'.val) (fun t => rowTerm j' ⟨j'.val + 2 + t.val, by omega⟩)) =
        sumC := by
      change (A.obj (p + q)).add (ringSum (A.obj (p + q)) p _)
          (ringSum (A.obj (p + q)) (p - p) (fun t => rowTerm ⟨p, Nat.lt_succ_self p⟩ ⟨p + 2 + t.val, by omega⟩)) = sumC
      have hzero : ringSum (A.obj (p + q)) (p - p) (fun t => rowTerm ⟨p, Nat.lt_succ_self p⟩ ⟨p + 2 + t.val, by omega⟩) =
          (A.obj (p + q)).zero := by
        rw [ringSum_cast (A.obj (p + q)) (Nat.sub_self p).symm]; rfl
      rw [hzero, add_zero]
    -- Piece 3: sum_{j'=0}^{p} rowTerm j' j' = (h3 ▸ cup y x) + sumD
    have hP3 : ringSum (A.obj (p + q)) (p + 1) (fun j' => rowTerm j' ⟨j'.val, by omega⟩) =
        (A.obj (p + q)).add (h3 ▸ cup A q p y x) sumD := by
      rw [ringSum_succ_zero]
      congr 1
      · -- j' = 0 -> h3 ▸ cup A q p y x
        dsimp only [rowTerm]
        unfold cup
        rw [cast_mul, (A.obj (p + q)).mul_comm]
        congr 1
        · rw [padFront_zero, cast_trans]
          have hsub : p - 0 = p := Nat.sub_zero p
          have hpb : ∀ (m : Nat) (hm : m = p),
              (by omega : q + m = p + q) ▸ padBack A q m y = h3 ▸ padBack A q p y := by
            intro m hm; subst hm; rfl
          exact hpb (p - 0) hsub
        · have hpg := padGap_zero_d0 A p (q - 1) x (by omega : p + 1 + (q - 1) = (q - 1) + 1 + p)
          have hq1 : (q - 1) + 1 = q := by omega
          have htr : (by omega : p + 1 + (q - 1) = p + q) ▸
              padGap A 0 (p + 1) (q - 1) (Nat.zero_lt_succ p) ((A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x) =
              (by omega : (q - 1) + 1 + p = p + q) ▸
                ((by omega : p + 1 + (q - 1) = (q - 1) + 1 + p) ▸
                  padGap A 0 (p + 1) (q - 1) (Nat.zero_lt_succ p) ((A.coface p ⟨0, Nat.zero_lt_succ _⟩).toFun x)) := by
            rw [cast_trans]
          rw [htr, hpg]
          have hpf : ∀ (m : Nat) (hm : m = q),
              (by omega : m + p = p + q) ▸ padFront A m p x = h3 ▸ padFront A q p x := by
            intro m hm; subst hm; rfl
          exact hpf ((q - 1) + 1) hq1
      · -- j' = j + 1 -> termD j
        apply ringSum_congr; intro j
        dsimp only [rowTerm, termD]
        congr 1
        · have hpg := padGap_d_j A j.val p (q - 1) j.isLt x (by omega : p + 1 + (q - 1) = p + ((q - 1) + 1))
          have hq1 : (q - 1) + 1 = q := by omega
          have htr : (by omega : p + 1 + (q - 1) = p + q) ▸
              padGap A (j.val + 1) (p + 1) (q - 1) (Nat.succ_lt_succ j.isLt)
                ((A.coface p ⟨j.val + 1, by omega⟩).toFun x) =
              (by omega : p + ((q - 1) + 1) = p + q) ▸
                ((by omega : p + 1 + (q - 1) = p + ((q - 1) + 1)) ▸
                  padGap A (j.val + 1) (p + 1) (q - 1) (Nat.succ_lt_succ j.isLt)
                    ((A.coface p ⟨j.val + 1, by omega⟩).toFun x)) := by
            rw [cast_trans]
          rw [htr, hpg]
          have hcast_pg : ∀ (m : Nat) (hm : m = q),
              (by omega : p + m = p + q) ▸ padGap A j.val p m j.isLt x =
              (by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x := by
            intro m hm; subst hm; rfl
          exact hcast_pg ((q - 1) + 1) hq1
        · have hsub : p - (j.val + 1) = p - 1 - j.val := by omega
          have hLHS_r : (by omega : (j.val + 1) + (q + (p - (j.val + 1))) = p + q) ▸
              padFront A (j.val + 1) (q + (p - (j.val + 1))) (padBack A q (p - (j.val + 1)) y) =
              (by omega : (j.val + 1) + (q + (p - 1 - j.val)) = p + q) ▸
                padFront A (j.val + 1) (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y) := by
            have hstep : ∀ (m : Nat) (hm : m = p - 1 - j.val),
                (by omega : (j.val + 1) + (q + m) = p + q) ▸ padFront A (j.val + 1) (q + m) (padBack A q m y) =
                (by omega : (j.val + 1) + (q + (p - 1 - j.val)) = p + q) ▸
                  padFront A (j.val + 1) (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) y) := by
              intro m hm; subst hm; rfl
            exact hstep (p - (j.val + 1)) hsub
          rw [hLHS_r]
          let s := p - 1 - j.val
          have hpb := coface_padBack_le A q s ⟨0, Nat.zero_lt_succ _⟩ y (by omega : q + 1 + s = q + s + 1)
          have hpf1 : (by omega : j.val + (q + 1 + s) = p + q) ▸
              padFront A j.val (q + 1 + s) (padBack A (q + 1) s ((A.coface q ⟨0, Nat.zero_lt_succ _⟩).toFun y)) =
              (by omega : j.val + (q + s + 1) = p + q) ▸
                padFront A j.val (q + s + 1) ((A.coface (q + s) ⟨0, Nat.zero_lt_succ _⟩).toFun (padBack A q s y)) := by
            have hcast_pf : ∀ (m1 m2 : Nat) (hm : m1 = m2) (heq1 : j.val + m1 = p + q) (heq2 : j.val + m2 = p + q) (z : (A.obj m1).R),
                heq1 ▸ padFront A j.val m1 z = heq2 ▸ padFront A j.val m2 (hm ▸ z) := by
              intro m1 m2 hm heq1 heq2 z; subst hm; rfl
            rw [hcast_pf (q + 1 + s) (q + s + 1) (by omega) (by omega) (by omega) _, ← hpb]
          rw [hpf1, ← coface_padFront_ge A j.val (q + s) ⟨0, Nat.zero_lt_succ _⟩ (padBack A q s y)]
          have hpf2 := coface_padFront_le A j.val (q + s) ⟨j.val + 0, by omega⟩ (show j.val + 0 ≤ j.val by omega)
            (padBack A q s y) (by omega : j.val + (q + s) + 1 = j.val + 1 + (q + s))
          rw [← hpf2, cast_trans]
    -- Piece 4: sum_{j'=0}^{p} rowTerm j' (j' + 1) = sumE + cup x y
    have hP4 : ringSum (A.obj (p + q)) (p + 1) (fun j' => rowTerm j' ⟨j'.val + 1, by omega⟩) =
        (A.obj (p + q)).add sumE (cup A p q x y) := by
      simp only [ringSum]
      congr 1
      · -- j' = j < p -> termE j
        apply ringSum_congr; intro j
        dsimp only [rowTerm, termE]
        congr 1
        · have hpg := padGap_d_jsucc A j.val p (q - 1) j.isLt x (by omega : p + 1 + (q - 1) = p + ((q - 1) + 1))
          have hq1 : (q - 1) + 1 = q := by omega
          have htr : (by omega : p + 1 + (q - 1) = p + q) ▸
              padGap A j.val (p + 1) (q - 1) (Nat.lt_succ_of_lt j.isLt)
                ((A.coface p ⟨j.val + 1, by omega⟩).toFun x) =
              (by omega : p + ((q - 1) + 1) = p + q) ▸
                ((by omega : p + 1 + (q - 1) = p + ((q - 1) + 1)) ▸
                  padGap A j.val (p + 1) (q - 1) (Nat.lt_succ_of_lt j.isLt)
                    ((A.coface p ⟨j.val + 1, by omega⟩).toFun x)) := by
            rw [cast_trans]
          rw [htr, hpg]
          have hcast_pg : ∀ (m : Nat) (hm : m = q),
              (by omega : p + m = p + q) ▸ padGap A j.val p m j.isLt x =
              (by omega : p + q = p + q) ▸ padGap A j.val p q j.isLt x := by
            intro m hm; subst hm; rfl
          exact hcast_pg ((q - 1) + 1) hq1
        · let s := p - 1 - j.val
          have hsub : p - j.val = s + 1 := by omega
          have hpb1 := coface_padBack_le A q s ⟨q + 1, Nat.lt_succ_self _⟩ y (by omega : q + 1 + s = q + s + 1)
          have hpb2 := coface_padBack_gt A q s ⟨q + 1, by omega⟩ (Nat.lt_succ_self q) y
          have hpb_eq : (by omega : q + 1 + s = q + (s + 1)) ▸
              padBack A (q + 1) s ((A.coface q ⟨q + 1, Nat.lt_succ_self _⟩).toFun y) =
              padBack A q (s + 1) y := by
            rw [← hpb2, hpb1]
          have hcast_pf : ∀ (m1 m2 : Nat) (hm : m1 = m2) (heq1 : j.val + m1 = p + q) (heq2 : j.val + m2 = p + q) (z : (A.obj m1).R),
              heq1 ▸ padFront A j.val m1 z = heq2 ▸ padFront A j.val m2 (hm ▸ z) := by
            intro m1 m2 hm heq1 heq2 z; subst hm; rfl
          rw [hcast_pf (q + 1 + s) (q + (s + 1)) (by omega) (by omega) (by omega) _, hpb_eq]
          have hstep : ∀ (m : Nat) (hm : m = s + 1),
              (by omega : j.val + (q + m) = p + q) ▸ padFront A j.val (q + m) (padBack A q m y) =
              (by omega : j.val + (q + (s + 1)) = p + q) ▸ padFront A j.val (q + (s + 1)) (padBack A q (s + 1) y) := by
            intro m hm; subst hm; rfl
          exact hstep (p - j.val) hsub
      · -- j' = p -> cup A p q x y
        dsimp only [rowTerm]
        unfold cup
        congr 1
        · have hpg := padGap_last_dlast A p (q - 1) x (by omega : p + 1 + (q - 1) = p + ((q - 1) + 1))
          have hq1 : (q - 1) + 1 = q := by omega
          have htr : (by omega : p + 1 + (q - 1) = p + q) ▸
              padGap A p (p + 1) (q - 1) (Nat.lt_succ_self p)
                ((A.coface p ⟨p + 1, Nat.lt_succ_self _⟩).toFun x) =
              (by omega : p + ((q - 1) + 1) = p + q) ▸
                ((by omega : p + 1 + (q - 1) = p + ((q - 1) + 1)) ▸
                  padGap A p (p + 1) (q - 1) (Nat.lt_succ_self p)
                    ((A.coface p ⟨p + 1, Nat.lt_succ_self _⟩).toFun x)) := by
            rw [cast_trans]
          rw [htr, hpg]
          have hpb : ∀ (m : Nat) (hm : m = q),
              (by omega : p + m = p + q) ▸ padBack A p m x = padBack A p q x := by
            intro m hm; subst hm; rfl
          exact hpb ((q - 1) + 1) hq1
        · have h0 : p - p = 0 := Nat.sub_self p
          have hpf : ∀ (m : Nat) (hm : m = 0),
              (by omega : p + (q + m) = p + q) ▸ padFront A p (q + m) (padBack A q m y) =
              padFront A p q y := by
            intro m hm; subst hm; rfl
          exact hpf (p - p) h0
    rw [hP1, hP2, hP3, hP4]
    let cyx : (A.obj (p + q)).R := h3 ▸ cup A q p y x
    let cxy0 : (A.obj (p + q)).R := cup A p q x y
    let C := A.obj (p + q)
    change C.add (C.add sumA sumC) (C.add (C.add cyx sumD) (C.add sumE cxy0)) =
           C.add (C.add (C.add sumA sumC) (C.add sumD sumE)) (C.add cxy0 cyx)
    rw [C.add_comm cyx sumD, add_add_add_comm C sumD cyx sumE cxy0]
    rw [C.add_comm cyx cxy0, ← C.add_assoc (C.add sumA sumC) (C.add sumD sumE) (C.add cxy0 cyx)]
  -- (IV) Combine (I), (II), (III) in characteristic 2: sumD, sumE, (cup x y + cup y x) cancel in pairs!
  change h ▸ coboundary A (p + q - 1) (cup1 A p q hq x y) =
    (A.obj (p + q)).add
      ((A.obj (p + q)).add
        (h1 ▸ cup1 A (p + 1) q hq (coboundary A p x) y)
        (h2 ▸ cup1 A p (q + 1) (Nat.le_trans hq (Nat.le_succ q)) x (coboundary A q y)))
      ((A.obj (p + q)).add (cup A p q x y) (h3 ▸ cup A q p y x))
  rw [hLHS, hCup1Dx, hCup1Dy]
  let cxy : (A.obj (p + q)).R := (A.obj (p + q)).add (cup A p q x y) (h3 ▸ cup A q p y x)
  let C := A.obj (p + q)
  change C.add (C.add sumA sumB) sumC =
         C.add (C.add (C.add (C.add (C.add sumA sumC) (C.add sumD sumE)) cxy)
                      (C.add (C.add sumD sumB) sumE)) cxy
  have hcancel_cxy : ∀ a : C.R, C.add (C.add a cxy) cxy = a := by
    intro a; rw [C.add_assoc, hA (p + q) cxy, add_zero]
  have hcancel_de : C.add (C.add sumD sumE) (C.add (C.add sumD sumB) sumE) = sumB := by
    rw [C.add_assoc sumD sumB sumE, C.add_comm sumB sumE, ← C.add_assoc sumD sumE sumB]
    rw [← C.add_assoc (C.add sumD sumE) (C.add sumD sumE) sumB, hA (p + q) (C.add sumD sumE), C.zero_add]
  rw [add_right_comm C (C.add (C.add sumA sumC) (C.add sumD sumE)) cxy (C.add (C.add sumD sumB) sumE)]
  rw [hcancel_cxy]
  rw [C.add_assoc (C.add sumA sumC) (C.add sumD sumE) (C.add (C.add sumD sumB) sumE), hcancel_de]
  rw [C.add_assoc sumA sumC sumB, C.add_comm sumC sumB, ← C.add_assoc sumA sumB sumC]

/-! ### 6. Well-definedness of `Sq^{n-1}` on cocycles and coboundaries in char 2 -/

private theorem cup1_add_left (A : CosimpCRing) (p q : Nat) (hq : 1 ≤ q)
    (x1 x2 : (A.obj p).R) (y : (A.obj q).R) :
    cup1 A p q hq ((A.obj p).add x1 x2) y =
    (A.obj (p + q - 1)).add (cup1 A p q hq x1 y) (cup1 A p q hq x2 y) := by
  have hpg_add : ∀ (j m r : Nat) (hj : j < m) (a b : (A.obj m).R),
      padGap A j m r hj ((A.obj m).add a b) =
      (A.obj (m + r)).add (padGap A j m r hj a) (padGap A j m r hj b) := by
    intro j m r hj a b
    induction r with
    | zero => rfl
    | succ r ih => simp only [padGap, ih, RingHom.map_add]; rfl
  unfold cup1 cup1Left
  rw [← ringSum_add]
  apply ringSum_congr; intro j
  rw [hpg_add, cast_add, right_distrib]

private theorem cup1_add_right (A : CosimpCRing) (p q : Nat) (hq : 1 ≤ q)
    (x : (A.obj p).R) (y1 y2 : (A.obj q).R) :
    cup1 A p q hq x ((A.obj q).add y1 y2) =
    (A.obj (p + q - 1)).add (cup1 A p q hq x y1) (cup1 A p q hq x y2) := by
  have hpb_add : ∀ (m s : Nat) (a b : (A.obj m).R),
      padBack A m s ((A.obj m).add a b) =
      (A.obj (m + s)).add (padBack A m s a) (padBack A m s b) := by
    intro m s a b
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, RingHom.map_add]; rfl
  have hpf_add : ∀ (s m : Nat) (a b : (A.obj m).R),
      padFront A s m ((A.obj m).add a b) =
      (A.obj (s + m)).add (padFront A s m a) (padFront A s m b) := by
    intro s m a b
    induction s with
    | zero => rw [padFront_zero, padFront_zero, padFront_zero, cast_add]
    | succ s ih => rw [padFront_succ, padFront_succ, padFront_succ, ih, RingHom.map_add, cast_add]
  unfold cup1 cup1Right
  rw [← ringSum_add]
  apply ringSum_congr; intro j
  rw [hpb_add, hpf_add, cast_add, (A.obj (p + q - 1)).left_distrib]

private theorem cup1_zero_left (A : CosimpCRing) (p q : Nat) (hq : 1 ≤ q) (y : (A.obj q).R) :
    cup1 A p q hq (A.obj p).zero y = (A.obj (p + q - 1)).zero := by
  have hpg_zero : ∀ (j m r : Nat) (hj : j < m),
      padGap A j m r hj (A.obj m).zero = (A.obj (m + r)).zero := by
    intro j m r hj
    induction r with
    | zero => rfl
    | succ r ih => simp only [padGap, ih, RingHom.map_zero]; rfl
  unfold cup1 cup1Left
  have hz : ∀ j : Fin p,
      (A.obj (p + q - 1)).mul ((by omega : p + (q - 1) = p + q - 1) ▸ padGap A j.val p (q - 1) j.isLt (A.obj p).zero)
        (cup1Right A p q j hq y) = (A.obj (p + q - 1)).zero := by
    intro j
    rw [hpg_zero, cast_zero, zero_mul]
  rw [ringSum_congr (A.obj (p + q - 1)) hz, ringSum_zero]

private theorem cup1_zero_right (A : CosimpCRing) (p q : Nat) (hq : 1 ≤ q) (x : (A.obj p).R) :
    cup1 A p q hq x (A.obj q).zero = (A.obj (p + q - 1)).zero := by
  have hpb_zero : ∀ (m s : Nat), padBack A m s (A.obj m).zero = (A.obj (m + s)).zero := by
    intro m s
    induction s with
    | zero => rfl
    | succ s ih => simp only [padBack, ih, RingHom.map_zero]; rfl
  have hpf_zero : ∀ (s m : Nat), padFront A s m (A.obj m).zero = (A.obj (s + m)).zero := by
    intro s m
    induction s with
    | zero => rw [padFront_zero, cast_zero]
    | succ s ih => rw [padFront_succ, ih, RingHom.map_zero, cast_zero]
  unfold cup1 cup1Right
  have hz : ∀ j : Fin p,
      (A.obj (p + q - 1)).mul (cup1Left A p q j hq x)
        ((by omega : j.val + (q + (p - 1 - j.val)) = p + q - 1) ▸
          padFront A j.val (q + (p - 1 - j.val)) (padBack A q (p - 1 - j.val) (A.obj q).zero)) =
      (A.obj (p + q - 1)).zero := by
    intro j
    rw [hpb_zero, hpf_zero, cast_zero, mul_zero]
  rw [ringSum_congr (A.obj (p + q - 1)) hz, ringSum_zero]

private theorem sqMinusOne_well_defined (A : CosimpCRing) (hA : IsChar2 A)
    (n : Nat) (hn : 1 ≤ n) (x y : (A.obj n).R)
    (hx : IsCocycle A n x) (hy : IsCocycle A n y) :
    IsCocycle A (n + n - 1) (cup1 A n n hn x x) ∧
    (IsCoboundary A n ((A.obj n).add x ((A.obj n).neg y)) →
      IsCoboundary A (n + n - 1)
        ((A.obj (n + n - 1)).add (cup1 A n n hn x x)
          ((A.obj (n + n - 1)).neg (cup1 A n n hn y y)))) := by
  constructor
  · -- Cocycle: delta(x cup1 x) = 0 in char 2
    unfold IsCocycle at hx ⊢
    have h := coboundary_cup1_char2 A hA n n hn hn x x
    dsimp only at h
    have hz2 : (A.obj (n + (n + 1) - 1)).zero = (A.obj (n + n)).zero := rfl
    rw [hx, cup1_zero_left, cup1_zero_right,
        cast_zero A (by omega : (n + 1) + n - 1 = n + n), hz2,
        (A.obj (n + n)).zero_add, (A.obj (n + n)).zero_add] at h
    rw [hA (n + n)] at h
    exact (cast_eq_iff (by omega : n + n - 1 + 1 = n + n) _ _).mp h |>.trans (cast_zero A _)
  · -- Coboundary invariance: if x - y = delta w, then x cup1 x - y cup1 y is a coboundary
    intro hcb
    cases n with
    | zero => omega
    | succ m =>
      rcases hcb with ⟨w, hw⟩
      have hneg_y : (A.obj (m + 1)).neg y = y := char2_neg_eq (A.obj (m + 1)) (hA (m + 1)) y
      rw [hneg_y] at hw
      have hxy : x = (A.obj (m + 1)).add y (coboundary A m w) := by
        rw [hw, (A.obj (m + 1)).add_comm y, (A.obj (m + 1)).add_assoc, hA (m + 1), add_zero]
      have hneg_c : (A.obj (m + 1 + (m + 1) - 1)).neg (cup1 A (m + 1) (m + 1) hn y y) =
          cup1 A (m + 1) (m + 1) hn y y := char2_neg_eq _ (hA _) _
      rw [hneg_c, hxy, cup1_add_left, cup1_add_right, cup1_add_right]
      -- Simplify (yy + ydw + (dwy + dwdw)) + yy = (ydw + dwy) + dwdw in char 2
      have hsimp : (A.obj (m + 1 + (m + 1) - 1)).add
          ((A.obj (m + 1 + (m + 1) - 1)).add
            ((A.obj (m + 1 + (m + 1) - 1)).add
              (cup1 A (m + 1) (m + 1) hn y y)
              (cup1 A (m + 1) (m + 1) hn y (coboundary A m w)))
            ((A.obj (m + 1 + (m + 1) - 1)).add
              (cup1 A (m + 1) (m + 1) hn (coboundary A m w) y)
              (cup1 A (m + 1) (m + 1) hn (coboundary A m w) (coboundary A m w))))
          (cup1 A (m + 1) (m + 1) hn y y) =
          (A.obj (m + 1 + (m + 1) - 1)).add
            ((A.obj (m + 1 + (m + 1) - 1)).add
              (cup1 A (m + 1) (m + 1) hn y (coboundary A m w))
              (cup1 A (m + 1) (m + 1) hn (coboundary A m w) y))
            (cup1 A (m + 1) (m + 1) hn (coboundary A m w) (coboundary A m w)) := by
        let C := A.obj (m + 1 + (m + 1) - 1)
        let a := cup1 A (m + 1) (m + 1) hn y y
        let b := cup1 A (m + 1) (m + 1) hn y (coboundary A m w)
        let c := cup1 A (m + 1) (m + 1) hn (coboundary A m w) y
        let d := cup1 A (m + 1) (m + 1) hn (coboundary A m w) (coboundary A m w)
        change C.add (C.add (C.add a b) (C.add c d)) a = C.add (C.add b c) d
        calc C.add (C.add (C.add a b) (C.add c d)) a
            = C.add (C.add a a) (C.add b (C.add c d)) := by
              rw [C.add_comm (C.add (C.add a b) (C.add c d)) a, ← C.add_assoc a (C.add a b) (C.add c d),
                  ← C.add_assoc a a b, C.add_assoc (C.add a a) b (C.add c d)]
          _ = C.add b (C.add c d) := by rw [hA _, C.zero_add]
          _ = C.add (C.add b c) d := (C.add_assoc b c d).symm
      rw [hsimp]
      cases m with
      | zero =>
        -- n = 1: cup1 1 1 a b = a * b, so y*dw + dw*y = 0 and dw*dw = delta(w*w)
        have hcup1_1 : ∀ (a b : (A.obj 1).R),
            cup1 A 1 1 hn a b = (A.obj 1).mul a b := by
          intro a b
          unfold cup1 cup1Left cup1Right
          simp only [ringSum, padFront_zero, (A.obj 1).zero_add]
          rfl
        have h11 : 0 + 1 + (0 + 1) - 1 = 1 := rfl
        show IsCoboundary A 1 _
        refine ⟨(A.obj 0).mul w w, ?_⟩
        rw [hcup1_1, hcup1_1, hcup1_1]
        rw [(A.obj 1).mul_comm (coboundary A 0 w) y, hA 1, (A.obj 1).zero_add]
        rw [coboundary_char2 A hA 0, coboundary_char2 A hA 0]
        simp only [ringSum, (A.obj 1).zero_add, RingHom.map_mul]
        let d0 := (A.coface 0 ⟨0, by omega⟩).toFun w
        let d1 := (A.coface 0 ⟨1, by omega⟩).toFun w
        change (A.obj 1).add ((A.obj 1).mul d0 d0) ((A.obj 1).mul d1 d1) =
               (A.obj 1).mul ((A.obj 1).add d0 d1) ((A.obj 1).add d0 d1)
        rw [(A.obj 1).left_distrib, right_distrib, right_distrib]
        rw [(A.obj 1).mul_comm d1 d0, (A.obj 1).add_assoc,
            ← (A.obj 1).add_assoc ((A.obj 1).mul d0 d1), hA 1, (A.obj 1).zero_add]
      | succ k =>
        -- n = k + 2 >= 2: use Hirsch on (y cup1 w), (w cup1 y), (w cup1 dw), and Leibniz on (w cup w)
        have hm1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hm2 : 1 ≤ k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
        have hdeg : (k + 2) + (k + 2) - 1 = (2 * k + 2) + 1 := by omega
        have heq1 : (k + 2) + (k + 1) - 1 = 2 * k + 2 := by omega
        have heq2 : (k + 1) + (k + 2) - 1 = 2 * k + 2 := by omega
        have heq3 : (k + 1) + (k + 1) = 2 * k + 2 := by omega
        -- Witness cochain z in degree 2k + 2 = (n + n - 1) - 1
        let z : (A.obj (2 * k + 2)).R :=
          (A.obj (2 * k + 2)).add
            ((A.obj (2 * k + 2)).add
              (heq1 ▸ cup1 A (k + 2) (k + 1) hm1 y w)
              (heq2 ▸ cup1 A (k + 1) (k + 2) hm2 w y))
            ((A.obj (2 * k + 2)).add
              (heq2 ▸ cup1 A (k + 1) (k + 2) hm2 w (coboundary A (k + 1) w))
              (heq3 ▸ cup A (k + 1) (k + 1) w w))
        have hcb_add : ∀ (d : Nat) (a b : (A.obj d).R),
            coboundary A d ((A.obj d).add a b) =
            (A.obj (d + 1)).add (coboundary A d a) (coboundary A d b) := by
          intro d a b
          rw [coboundary_char2 A hA, coboundary_char2 A hA, coboundary_char2 A hA, ← ringSum_add]
          apply ringSum_congr; intro i; exact (A.coface d i).map_add a b
        have hz_eq : hdeg.symm ▸ coboundary A (2 * k + 2) z =
            (A.obj (k + 2 + (k + 2) - 1)).add
              ((A.obj (k + 2 + (k + 2) - 1)).add
                (cup1 A (k + 2) (k + 2) hm2 y (coboundary A (k + 1) w))
                (cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) y))
              (cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) (coboundary A (k + 1) w)) := by
          dsimp only [z]
          rw [hcb_add, hcb_add, hcb_add, cast_add, cast_add, cast_add]
          -- Compute each of the 4 coboundaries using Hirsch and Leibniz
          have hd1 : hdeg.symm ▸ coboundary A (2 * k + 2) (heq1 ▸ cup1 A (k + 2) (k + 1) hm1 y w) =
              (A.obj (k + 2 + (k + 2) - 1)).add
                (cup1 A (k + 2) (k + 2) hm2 y (coboundary A (k + 1) w))
                ((A.obj (k + 2 + (k + 2) - 1)).add
                  ((by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸ cup A (k + 2) (k + 1) y w)
                  ((by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸ cup A (k + 1) (k + 2) w y)) := by
            have hh := coboundary_cup1_char2 A hA (k + 2) (k + 1) hm2 hm1 y w
            dsimp only at hh
            rw [hy, cup1_zero_left, cast_zero A (by omega : (k + 2 + 1) + (k + 1) - 1 = (k + 2) + (k + 1)), (A.obj _).zero_add] at hh
            have hcast := cast_coboundary A heq1 (by omega : (k + 2) + (k + 1) - 1 + 1 = 2 * k + 2 + 1)
              (cup1 A (k + 2) (k + 1) hm1 y w)
            rw [← hcast, cast_trans]
            have h' : (by omega : (k + 2) + (k + 1) - 1 + 1 = k + 2 + (k + 2) - 1) ▸
                coboundary A ((k + 2) + (k + 1) - 1) (cup1 A (k + 2) (k + 1) hm1 y w) =
                (by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸
                ((by omega : (k + 2) + (k + 1) - 1 + 1 = (k + 2) + (k + 1)) ▸
                  coboundary A ((k + 2) + (k + 1) - 1) (cup1 A (k + 2) (k + 1) hm1 y w)) :=
              (cast_trans (A := A) (by omega : (k + 2) + (k + 1) - 1 + 1 = (k + 2) + (k + 1))
                (by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) _).symm
            rw [h', hh]
            rfl
          have hd2 : hdeg.symm ▸ coboundary A (2 * k + 2) (heq2 ▸ cup1 A (k + 1) (k + 2) hm2 w y) =
              (A.obj (k + 2 + (k + 2) - 1)).add
                (cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) y)
                ((A.obj (k + 2 + (k + 2) - 1)).add
                  ((by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸ cup A (k + 1) (k + 2) w y)
                  ((by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸ cup A (k + 2) (k + 1) y w)) := by
            have hh := coboundary_cup1_char2 A hA (k + 1) (k + 2) hm1 hm2 w y
            dsimp only at hh
            have hz2 : (A.obj ((k + 1) + (k + 2 + 1) - 1)).zero = (A.obj ((k + 1) + (k + 2))).zero := rfl
            rw [hy, cup1_zero_right, hz2, add_zero] at hh
            have hcast := cast_coboundary A heq2 (by omega : (k + 1) + (k + 2) - 1 + 1 = 2 * k + 2 + 1)
              (cup1 A (k + 1) (k + 2) hm2 w y)
            rw [← hcast, cast_trans]
            have h' : (by omega : (k + 1) + (k + 2) - 1 + 1 = k + 2 + (k + 2) - 1) ▸
                coboundary A ((k + 1) + (k + 2) - 1) (cup1 A (k + 1) (k + 2) hm2 w y) =
                (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸
                ((by omega : (k + 1) + (k + 2) - 1 + 1 = (k + 1) + (k + 2)) ▸
                  coboundary A ((k + 1) + (k + 2) - 1) (cup1 A (k + 1) (k + 2) hm2 w y)) :=
              (cast_trans (A := A) (by omega : (k + 1) + (k + 2) - 1 + 1 = (k + 1) + (k + 2))
                (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) _).symm
            rw [h', hh, cast_add A, cast_add A, cast_trans, cast_trans]
          have hd3 : hdeg.symm ▸ coboundary A (2 * k + 2)
                (heq2 ▸ cup1 A (k + 1) (k + 2) hm2 w (coboundary A (k + 1) w)) =
              (A.obj (k + 2 + (k + 2) - 1)).add
                (cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) (coboundary A (k + 1) w))
                ((A.obj (k + 2 + (k + 2) - 1)).add
                  ((by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸
                    cup A (k + 1) (k + 2) w (coboundary A (k + 1) w))
                  ((by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸
                    cup A (k + 2) (k + 1) (coboundary A (k + 1) w) w)) := by
            have hh := coboundary_cup1_char2 A hA (k + 1) (k + 2) hm1 hm2 w (coboundary A (k + 1) w)
            dsimp only at hh
            have hz2 : (A.obj ((k + 1) + (k + 2 + 1) - 1)).zero = (A.obj ((k + 1) + (k + 2))).zero := rfl
            rw [coboundary_coboundary, cup1_zero_right, hz2, add_zero] at hh
            have hcast := cast_coboundary A heq2 (by omega : (k + 1) + (k + 2) - 1 + 1 = 2 * k + 2 + 1)
              (cup1 A (k + 1) (k + 2) hm2 w (coboundary A (k + 1) w))
            rw [← hcast, cast_trans]
            have h' : (by omega : (k + 1) + (k + 2) - 1 + 1 = k + 2 + (k + 2) - 1) ▸
                coboundary A ((k + 1) + (k + 2) - 1) (cup1 A (k + 1) (k + 2) hm2 w (coboundary A (k + 1) w)) =
                (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸
                ((by omega : (k + 1) + (k + 2) - 1 + 1 = (k + 1) + (k + 2)) ▸
                  coboundary A ((k + 1) + (k + 2) - 1) (cup1 A (k + 1) (k + 2) hm2 w (coboundary A (k + 1) w))) :=
              (cast_trans (A := A) (by omega : (k + 1) + (k + 2) - 1 + 1 = (k + 1) + (k + 2))
                (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) _).symm
            rw [h', hh, cast_add A, cast_add A, cast_trans, cast_trans]
          have hd4 : hdeg.symm ▸ coboundary A (2 * k + 2) (heq3 ▸ cup A (k + 1) (k + 1) w w) =
              (A.obj (k + 2 + (k + 2) - 1)).add
                ((by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸
                  cup A (k + 2) (k + 1) (coboundary A (k + 1) w) w)
                ((by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸
                  cup A (k + 1) (k + 2) w (coboundary A (k + 1) w)) := by
            have hcast := cast_coboundary A heq3 (by omega : (k + 1) + (k + 1) + 1 = 2 * k + 2 + 1)
              (cup A (k + 1) (k + 1) w w)
            rw [← hcast, cast_trans, coboundary_cup, signMul_char2 _ (hA _)]
            dsimp only
            rw [cast_add, cast_trans]
          rw [hd1, hd2, hd3, hd4]
          let C := A.obj (k + 2 + (k + 2) - 1)
          let p1 := cup1 A (k + 2) (k + 2) hm2 y (coboundary A (k + 1) w)
          let p2 := cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) y
          let p3 := cup1 A (k + 2) (k + 2) hm2 (coboundary A (k + 1) w) (coboundary A (k + 1) w)
          let q1 := (by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸ cup A (k + 2) (k + 1) y w
          let q2 := (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸ cup A (k + 1) (k + 2) w y
          let r1 := (by omega : (k + 1) + (k + 2) = k + 2 + (k + 2) - 1) ▸ cup A (k + 1) (k + 2) w (coboundary A (k + 1) w)
          let r2 := (by omega : (k + 2) + (k + 1) = k + 2 + (k + 2) - 1) ▸ cup A (k + 2) (k + 1) (coboundary A (k + 1) w) w
          change C.add (C.add (C.add p1 (C.add q1 q2)) (C.add p2 (C.add q2 q1)))
                       (C.add (C.add p3 (C.add r1 r2)) (C.add r2 r1)) =
                 C.add (C.add p1 p2) p3
          have hq : C.add (C.add q1 q2) (C.add q2 q1) = C.zero := by
            rw [C.add_comm q2 q1]; exact hA _ _
          have hr : C.add (C.add r1 r2) (C.add r2 r1) = C.zero := by
            rw [C.add_comm r2 r1]; exact hA _ _
          rw [add_add_add_comm C p1 (C.add q1 q2) p2 (C.add q2 q1), hq, add_zero]
          rw [C.add_assoc p3 (C.add r1 r2) (C.add r2 r1), hr, add_zero]
        have hcb_goal : IsCoboundary A ((2 * k + 2) + 1) (coboundary A (2 * k + 2) z) := ⟨z, rfl⟩
        have htr : ∀ (d1 d2 : Nat) (hd : d1 = d2) (a : (A.obj d1).R),
            IsCoboundary A d1 a → IsCoboundary A d2 (hd ▸ a) := by
          intro d1 d2 hd a ha; subst hd; exact ha
        rw [← hz_eq]
        exact htr _ _ hdeg.symm _ hcb_goal

/-! ### 7. Part (3): Mod-2 reduction `F(X, Z) -> F(X, F_2)` & `B(Z/2 x Z/2)` witness -/

private theorem z2ProdMul_assoc (a b c : Bool × Bool) :
    z2ProdMul (z2ProdMul a b) c = z2ProdMul a (z2ProdMul b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private theorem z2ProdMul_false_left (a : Bool × Bool) :
    z2ProdMul (false, false) a = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private theorem z2ProdMul_false_right (a : Bool × Bool) :
    z2ProdMul a (false, false) = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private def nerveZ2Prod : SimpSet where
  obj := fun n => Fin n → Bool × Bool
  face := nerveZ2ProdFace
  degen := nerveZ2ProdDegen
  face_face := by
    intro n i j hij s
    funext k
    unfold nerveZ2ProdFace
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals try dsimp only at *
    all_goals first
      | omega
      | rfl
      | rw [z2ProdMul_assoc]
  degen_degen := by
    intro n i j hij s
    funext k
    unfold nerveZ2ProdDegen
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals rfl
  face_degen_lt := by
    intro n i j hij s
    funext k
    unfold nerveZ2ProdFace nerveZ2ProdDegen
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals try dsimp only at *
    all_goals first
      | omega
      | rfl
      | (congr 1; exact Fin.ext (by dsimp only; omega))
  face_degen_eq := by
    intro n j s
    funext k
    unfold nerveZ2ProdFace nerveZ2ProdDegen
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals try dsimp only at *
    all_goals first
      | omega
      | rfl
      | rw [z2ProdMul_false_right]
  face_degen_succ := by
    intro n j s
    funext k
    unfold nerveZ2ProdFace nerveZ2ProdDegen
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals try dsimp only at *
    all_goals try rw [z2ProdMul_false_left]
    all_goals first
      | omega
      | rfl
  face_degen_gt := by
    intro n i j hij s
    funext k
    unfold nerveZ2ProdFace nerveZ2ProdDegen
    dsimp only
    repeat (any_goals first | omega | split)
    all_goals try dsimp only at *
    all_goals first
      | omega
      | rfl
      | (congr 1; exact Fin.ext (by dsimp only; omega))
      | (congr 1 <;> (congr 1; exact Fin.ext (by dsimp only; omega)))

private def mod2RingHom : RingHom ZRing F2Ring where
  toFun := fun z => Int.emod z (2 : Int) != (0 : Int)
  map_zero := rfl
  map_one := rfl
  map_add := by
    intro (x : Int) (y : Int)
    change ((x + y) % 2 != 0) = xor (x % 2 != 0) (y % 2 != 0)
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hadd : (x + y) % 2 = (x % 2 + y % 2) % 2 := Int.add_emod x y 2
    rw [hadd]
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1 <;> simp [*]
  map_neg := by
    intro (x : Int)
    change ((-x) % 2 != 0) = (x % 2 != 0)
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hneg : (-x) % 2 = (-(x % 2)) % 2 := by
      have h1 : (-x) % 2 = (0 - x) % 2 := by rw [Int.zero_sub]
      rw [h1, Int.sub_emod]; simp
    rw [hneg]
    rcases hx with hx0 | hx1 <;> simp [*]
  map_mul := by
    intro (x : Int) (y : Int)
    change ((x * y) % 2 != 0) = ((x % 2 != 0) && (y % 2 != 0))
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hmul : (x * y) % 2 = (x % 2 * (y % 2)) % 2 := Int.mul_emod x y 2
    rw [hmul]
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1 <;> simp [*]

private def mod2CosimpHom (X : SimpSet) :
    CosimpCRingHom (funcCosimpCRing X ZRing) (funcCosimpCRing X F2Ring) where
  level := fun _ =>
    { toFun := fun g s => mod2RingHom.toFun (g s)
      map_zero := funext fun _ => mod2RingHom.map_zero
      map_one := funext fun _ => mod2RingHom.map_one
      map_add := fun f g => funext fun s => mod2RingHom.map_add (f s) (g s)
      map_neg := fun f => funext fun s => mod2RingHom.map_neg (f s)
      map_mul := fun f g => funext fun s => mod2RingHom.map_mul (f s) (g s) }
  comm_coface := fun _ _ _ => rfl
  comm_codegen := fun _ _ _ => rfl

/-- Explicit 2-cocycle `u = u_1 cup u_2` on `B(Z/2 x Z/2)`. -/
private def witnessU : ((funcCosimpCRing nerveZ2Prod F2Ring).obj 2).R :=
  fun s => (s ⟨0, by omega⟩).1 && (s ⟨1, by omega⟩).2

private theorem witnessU_isCocycle :
    IsCocycle (funcCosimpCRing nerveZ2Prod F2Ring) 2 witnessU := by
  funext s
  change xor (xor (xor (xor false
    (witnessU (nerveZ2ProdFace 2 ⟨0, by omega⟩ s)))
    (witnessU (nerveZ2ProdFace 2 ⟨1, by omega⟩ s)))
    (witnessU (nerveZ2ProdFace 2 ⟨2, by omega⟩ s)))
    (witnessU (nerveZ2ProdFace 2 ⟨3, by omega⟩ s)) = false
  dsimp only [witnessU, nerveZ2ProdFace, z2ProdMul]
  rcases s ⟨0, by omega⟩ with ⟨a0, b0⟩
  rcases s ⟨1, by omega⟩ with ⟨a1, b1⟩
  rcases s ⟨2, by omega⟩ with ⟨a2, b2⟩
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

private def mkS3 (a b c : Bool × Bool) : Fin 3 → Bool × Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def mkS2 (a b : Bool × Bool) : Fin 2 → Bool × Bool
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private theorem witnessU_cup1_not_coboundary :
    ¬ IsCoboundary (funcCosimpCRing nerveZ2Prod F2Ring) 3
        (cup1 (funcCosimpCRing nerveZ2Prod F2Ring) 2 2 (Nat.le_succ 1) witnessU witnessU) := by
  intro ⟨β, hβ⟩
  let e0 : Bool × Bool := (false, false)
  let e1 : Bool × Bool := (true, false)
  let e2 : Bool × Bool := (false, true)
  let s1 := mkS3 e1 e1 e2
  let s2 := mkS3 e1 e2 e1
  let s3 := mkS3 e2 e1 e1
  let s4 := mkS3 e1 e1 e0
  let s5 := mkS3 e1 e0 e1
  let s6 := mkS3 e0 e1 e1
  let s7 := mkS3 e0 e0 e2
  let s8 := mkS3 e0 e2 e0
  let s9 := mkS3 e2 e0 e0
  let s10 := mkS3 e0 e0 e0
  let evalSum (f : (Fin 3 → Bool × Bool) → Bool) : Bool :=
    xor (xor (xor (xor (xor (xor (xor (xor (xor (f s1) (f s2)) (f s3)) (f s4)) (f s5))
      (f s6)) (f s7)) (f s8)) (f s9)) (f s10)
  have hRHS : evalSum (cup1 (funcCosimpCRing nerveZ2Prod F2Ring) 2 2 (Nat.le_succ 1) witnessU witnessU) = true := by
    rfl
  have hLHS : evalSum (coboundary (funcCosimpCRing nerveZ2Prod F2Ring) 2 β) = false := by
    have hface : ∀ (a b c : Bool × Bool),
        coboundary (funcCosimpCRing nerveZ2Prod F2Ring) 2 β (mkS3 a b c) =
        xor (xor (xor (β (mkS2 b c))
                      (β (mkS2 (z2ProdMul a b) c)))
                 (β (mkS2 a (z2ProdMul b c))))
            (β (mkS2 a b)) := by
      intro a b c
      change xor (xor (xor (xor false
        (β (nerveZ2ProdFace 2 ⟨0, by omega⟩ (mkS3 a b c))))
        (β (nerveZ2ProdFace 2 ⟨1, by omega⟩ (mkS3 a b c))))
        (β (nerveZ2ProdFace 2 ⟨2, by omega⟩ (mkS3 a b c))))
        (β (nerveZ2ProdFace 2 ⟨3, by omega⟩ (mkS3 a b c))) = _
      have hf0 : nerveZ2ProdFace 2 ⟨0, by omega⟩ (mkS3 a b c) = mkS2 b c := by
        funext k; rcases k with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      have hf1 : nerveZ2ProdFace 2 ⟨1, by omega⟩ (mkS3 a b c) = mkS2 (z2ProdMul a b) c := by
        funext k; rcases k with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      have hf2 : nerveZ2ProdFace 2 ⟨2, by omega⟩ (mkS3 a b c) = mkS2 a (z2ProdMul b c) := by
        funext k; rcases k with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      have hf3 : nerveZ2ProdFace 2 ⟨3, by omega⟩ (mkS3 a b c) = mkS2 a b := by
        funext k; rcases k with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      rw [hf0, hf1, hf2, hf3]
      generalize β (mkS2 b c) = x0
      cases x0 <;> rfl
    dsimp only [evalSum, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
    rw [hface, hface, hface, hface, hface, hface, hface, hface, hface, hface]
    dsimp only [z2ProdMul, e0, e1, e2]
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false]
    generalize β (mkS2 (true, false) (false, true)) = v1
    generalize β (mkS2 (false, false) (false, true)) = v2
    generalize β (mkS2 (true, false) (true, true)) = v3
    generalize β (mkS2 (true, false) (true, false)) = v4
    generalize β (mkS2 (false, true) (true, false)) = v5
    generalize β (mkS2 (true, true) (true, false)) = v6
    generalize β (mkS2 (true, false) (false, false)) = v7
    generalize β (mkS2 (false, false) (false, false)) = v8
    generalize β (mkS2 (false, false) (true, false)) = v9
    generalize β (mkS2 (false, true) (false, false)) = v10
    have h12 : xor (xor (xor (xor v1 v2) v3) v4) (xor (xor (xor v5 v6) v3) v1) = (xor (xor (xor v2 v4) v5) v6) := by
      cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> cases v5 <;> cases v6 <;> rfl
    have h123 : xor (xor (xor (xor v2 v4) v5) v6) (xor (xor (xor v4 v6) v10) v5) = (xor v2 v10) := by
      cases v2 <;> cases v4 <;> cases v5 <;> cases v6 <;> cases v10 <;> rfl
    have h4 : (xor (xor (xor v7 v8) v4) v4) = (xor v7 v8) := by
      cases v4 <;> cases v7 <;> cases v8 <;> rfl
    have h5 : (xor (xor (xor v9 v4) v4) v7) = (xor v7 v9) := by
      cases v4 <;> cases v7 <;> cases v9 <;> rfl
    have h6 : (xor (xor (xor v4 v4) v8) v9) = (xor v8 v9) := by
      cases v4 <;> cases v8 <;> cases v9 <;> rfl
    have h7 : (xor (xor (xor v2 v2) v2) v8) = (xor v2 v8) := by
      cases v2 <;> cases v8 <;> rfl
    have h8 : (xor (xor (xor v10 v10) v2) v2) = false := by
      cases v2 <;> cases v10 <;> rfl
    have h9 : (xor (xor (xor v8 v10) v10) v10) = (xor v8 v10) := by
      cases v8 <;> cases v10 <;> rfl
    have h10 : (xor (xor (xor v8 v8) v8) v8) = false := by
      cases v8 <;> rfl
    rw [h12, h123, h4, h5, h6, h7, h8, h9, h10]
    cases v2 <;> cases v7 <;> cases v8 <;> cases v9 <;> cases v10 <;> rfl
  rw [hβ] at hLHS
  rw [hRHS] at hLHS
  cases hLHS

theorem OMA.solution : type_of% @OMA.S_mo_510193.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact coboundary_coboundary
  · exact cup_assoc
  · exact coboundary_cup
  · intro A B f
    exact ⟨map_coboundary f, map_cup f, map_massey f⟩
  · intro A hA
    exact ⟨coboundary_cup1_char2 A hA, sqMinusOne_well_defined A hA⟩
  · exact fun A B f p q hq x y => map_cup1 f p q hq x y
  · intro X
    refine ⟨?_, mod2CosimpHom X, fun _ _ _ => rfl⟩
    intro n f
    funext s
    exact F2Ring.add_left_neg (f s)
  · refine ⟨nerveZ2Prod, rfl, HEq.rfl, HEq.rfl, witnessU, witnessU_isCocycle, ?_, witnessU_cup1_not_coboundary⟩
    have hch2 : IsChar2 (funcCosimpCRing nerveZ2Prod F2Ring) := fun _ f => funext fun s => F2Ring.add_left_neg (f s)
    exact (sqMinusOne_well_defined (funcCosimpCRing nerveZ2Prod F2Ring) hch2 2 (Nat.le_succ 1)
      witnessU witnessU witnessU_isCocycle witnessU_isCocycle).1

