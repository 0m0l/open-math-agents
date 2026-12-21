import OMAStatements.S_mo_417652

open OMA.S_mo_417652

/-! ## Section 1: Basic Commutative Ring, Sign, and Cochain Complex Lemmas -/

private theorem ring_add_right_neg (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [R.add_zero] at h
  exact h

private theorem ring_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a := by
  apply ring_add_left_cancel R (a := R.neg a)
  rw [ring_add_right_neg, R.add_left_neg]

private theorem ring_neg_add (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_add_left_cancel R (a := R.add a b)
  rw [ring_add_right_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
    R.add_comm b (R.neg a), R.add_assoc (R.neg a) b (R.neg b),
    ring_add_right_neg, R.add_zero, ring_add_right_neg]

private theorem ring_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, R.add_zero]
  exact ring_add_left_cancel R h

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, ring_zero_mul]

private theorem ring_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (a := R.mul a b)
  rw [← R.right_distrib, ring_add_right_neg, ring_zero_mul, ring_add_right_neg]

private theorem ring_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_neg_mul, R.mul_comm]

private theorem int_emod_two_eq (m : Int) : m % 2 = 0 ∨ m % 2 = 1 := by
  have hlt := Int.emod_lt_of_pos m (by decide : (0 : Int) < 2)
  have hge := Int.emod_nonneg m (by decide : (2 : Int) ≠ 0)
  by_cases h0 : m % 2 = 0
  · exact Or.inl h0
  · right
    have hpos : (0 : Int) < m % 2 := by
      cases Int.lt_or_eq_of_le hge with
      | inl h => exact h
      | inr h => exact absurd h.symm h0
    have hle1 : (1 : Int) ≤ m % 2 := hpos
    have hle2 : m % 2 ≤ 1 := Int.le_of_lt_add_one hlt
    exact Int.le_antisymm hle2 hle1

private theorem signUnit_add (R : CommRingData) (m n : Int) :
    signUnit R (m + n) = R.mul (signUnit R m) (signUnit R n) := by
  unfold signUnit
  have hmod : (m + n) % 2 = (m % 2 + n % 2) % 2 := Int.add_emod m n 2
  rcases int_emod_two_eq m with hm0 | hm1 <;> rcases int_emod_two_eq n with hn0 | hn1
  · rw [hmod, hm0, hn0]
    change R.one = R.mul R.one R.one
    rw [R.one_mul]
  · rw [hmod, hm0, hn1]
    change R.neg R.one = R.mul R.one (R.neg R.one)
    rw [R.one_mul]
  · rw [hmod, hm1, hn0]
    change R.neg R.one = R.mul (R.neg R.one) R.one
    rw [R.mul_one]
  · rw [hmod, hm1, hn1]
    change R.one = R.mul (R.neg R.one) (R.neg R.one)
    rw [ring_neg_mul, ring_mul_neg, R.one_mul, ring_neg_neg]

private theorem signUnit_mul_self (R : CommRingData) (k : Int) :
    R.mul (signUnit R k) (signUnit R k) = R.one := by
  unfold signUnit
  split
  · exact R.one_mul R.one
  · rw [ring_neg_mul, ring_mul_neg, R.one_mul, ring_neg_neg]

private theorem cc_add_right_neg {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x : C.Carrier n) : C.add x (C.neg x) = C.zero n := by
  rw [C.add_comm, C.add_left_neg]

private theorem cc_add_left_cancel {R : CommRingData} (C : CochainComplex R) {n : Int}
    {x y z : C.Carrier n} (h : C.add x y = C.add x z) : y = z := by
  have h1 := congrArg (C.add (C.neg x)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private theorem cc_neg_zero {R : CommRingData} (C : CochainComplex R) (n : Int) :
    C.neg (C.zero n) = C.zero n := by
  have h := C.add_left_neg (C.zero n)
  rw [C.add_zero] at h
  exact h

private theorem cc_neg_neg {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x : C.Carrier n) : C.neg (C.neg x) = x := by
  apply cc_add_left_cancel C (x := C.neg x)
  rw [cc_add_right_neg, C.add_left_neg]

private theorem cc_neg_add {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x y : C.Carrier n) : C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  apply cc_add_left_cancel C (x := C.add x y)
  rw [cc_add_right_neg, C.add_assoc, ← C.add_assoc y (C.neg x) (C.neg y),
    C.add_comm y (C.neg x), C.add_assoc (C.neg x) y (C.neg y),
    cc_add_right_neg, C.add_zero, cc_add_right_neg]

private theorem cc_zero_smul {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x : C.Carrier n) : C.smul R.zero x = C.zero n := by
  have h : C.add (C.smul R.zero x) (C.smul R.zero x) = C.add (C.smul R.zero x) (C.zero n) := by
    rw [← C.add_smul, R.zero_add, C.add_zero]
  exact cc_add_left_cancel C h

private theorem cc_smul_zero {R : CommRingData} (C : CochainComplex R) {n : Int}
    (r : R.Carrier) : C.smul r (C.zero n) = C.zero n := by
  have h : C.add (C.smul r (C.zero n)) (C.smul r (C.zero n)) =
      C.add (C.smul r (C.zero n)) (C.zero n) := by
    rw [← C.smul_add, C.zero_add, C.add_zero]
  exact cc_add_left_cancel C h

private theorem cc_smul_neg {R : CommRingData} (C : CochainComplex R) {n : Int}
    (r : R.Carrier) (x : C.Carrier n) : C.smul r (C.neg x) = C.neg (C.smul r x) := by
  apply cc_add_left_cancel C (x := C.smul r x)
  rw [← C.smul_add, cc_add_right_neg, cc_smul_zero, cc_add_right_neg]

private theorem cc_d_zero {R : CommRingData} (C : CochainComplex R) (n : Int) :
    C.d (C.zero n) = C.zero (n + 1) := by
  have h : C.add (C.d (C.zero n)) (C.d (C.zero n)) = C.add (C.d (C.zero n)) (C.zero (n + 1)) := by
    rw [← C.d_add, C.zero_add, C.add_zero]
  exact cc_add_left_cancel C h

private theorem cc_d_neg {R : CommRingData} (C : CochainComplex R) {n : Int}
    (x : C.Carrier n) : C.d (C.neg x) = C.neg (C.d x) := by
  apply cc_add_left_cancel C (x := C.d x)
  rw [← C.d_add, cc_add_right_neg, cc_d_zero, cc_add_right_neg]

private theorem cc_cast_trans {R : CommRingData} (C : CochainComplex R) {p q r : Int}
    (hp : p = q) (hq : q = r) (a : C.Carrier p) :
    hq ▸ (hp ▸ a) = (hp.trans hq) ▸ a := by
  subst hp; subst hq; rfl

private theorem cc_cast_zero {R : CommRingData} (C : CochainComplex R) {m n : Int}
    (h : m = n) : h ▸ C.zero m = C.zero n := by
  subst h; rfl

private theorem cc_cast_add {R : CommRingData} (C : CochainComplex R) {m n : Int}
    (h : m = n) (x y : C.Carrier m) :
    h ▸ C.add x y = C.add (h ▸ x) (h ▸ y) := by
  subst h; rfl

private theorem cc_cast_neg {R : CommRingData} (C : CochainComplex R) {m n : Int}
    (h : m = n) (x : C.Carrier m) :
    h ▸ C.neg x = C.neg (h ▸ x) := by
  subst h; rfl

private theorem cc_cast_smul {R : CommRingData} (C : CochainComplex R) {m n : Int}
    (h : m = n) (r : R.Carrier) (x : C.Carrier m) :
    h ▸ C.smul r x = C.smul r (h ▸ x) := by
  subst h; rfl

private theorem cc_cast_d {R : CommRingData} (C : CochainComplex R) {m n : Int}
    (h : m = n) (x : C.Carrier m) :
    C.d (h ▸ x) = (congrArg (· + 1) h) ▸ C.d x := by
  subst h; rfl

private theorem cc_map_zero {R : CommRingData} {C D : CochainComplex R}
    (f : CochainMap C D) (n : Int) : f.fn (C.zero n) = D.zero n := by
  have h : D.add (f.fn (C.zero n)) (f.fn (C.zero n)) = D.add (f.fn (C.zero n)) (D.zero n) := by
    rw [← f.map_add, C.zero_add, D.add_zero]
  exact cc_add_left_cancel D h

private theorem dg_comp_zero_left {R : CommRingData} (E : DGCategory R)
    {x y z : E.Ob} {m n : Int} (f : (E.Hom x y).Carrier n) :
    E.comp ((E.Hom y z).zero m) f = (E.Hom x z).zero (m + n) := by
  have h : (E.Hom x z).add (E.comp ((E.Hom y z).zero m) f) (E.comp ((E.Hom y z).zero m) f) =
      (E.Hom x z).add (E.comp ((E.Hom y z).zero m) f) ((E.Hom x z).zero (m + n)) := by
    rw [← E.comp_add_left, (E.Hom y z).zero_add, (E.Hom x z).add_zero]
  exact cc_add_left_cancel (E.Hom x z) h

private theorem dg_comp_zero_right {R : CommRingData} (E : DGCategory R)
    {x y z : E.Ob} {m n : Int} (g : (E.Hom y z).Carrier m) :
    E.comp g ((E.Hom x y).zero n) = (E.Hom x z).zero (m + n) := by
  have h : (E.Hom x z).add (E.comp g ((E.Hom x y).zero n)) (E.comp g ((E.Hom x y).zero n)) =
      (E.Hom x z).add (E.comp g ((E.Hom x y).zero n)) ((E.Hom x z).zero (m + n)) := by
    rw [← E.comp_add_right, (E.Hom x y).zero_add, (E.Hom x z).add_zero]
  exact cc_add_left_cancel (E.Hom x z) h

private theorem mod_act_zero_left {R : CommRingData} {E : DGCategory R} (M : DGModule E)
    {x y : E.Ob} {m n : Int} (f : (E.Hom x y).Carrier n) :
    M.act ((M.val y).zero m) f = (M.val x).zero (m + n) := by
  have h : (M.val x).add (M.act ((M.val y).zero m) f) (M.act ((M.val y).zero m) f) =
      (M.val x).add (M.act ((M.val y).zero m) f) ((M.val x).zero (m + n)) := by
    rw [← M.act_add_left, (M.val y).zero_add, (M.val x).add_zero]
  exact cc_add_left_cancel (M.val x) h

private theorem mod_act_zero_right {R : CommRingData} {E : DGCategory R} (M : DGModule E)
    {x y : E.Ob} {m n : Int} (v : (M.val y).Carrier m) :
    M.act v ((E.Hom x y).zero n) = (M.val x).zero (m + n) := by
  have h : (M.val x).add (M.act v ((E.Hom x y).zero n)) (M.act v ((E.Hom x y).zero n)) =
      (M.val x).add (M.act v ((E.Hom x y).zero n)) ((M.val x).zero (m + n)) := by
    rw [← M.act_add_right, (E.Hom x y).zero_add, (M.val x).add_zero]
  exact cc_add_left_cancel (M.val x) h

private theorem mod_act_neg_right {R : CommRingData} {E : DGCategory R} (M : DGModule E)
    {x y : E.Ob} {m n : Int} (v : (M.val y).Carrier m) (f : (E.Hom x y).Carrier n) :
    M.act v ((E.Hom x y).neg f) = (M.val x).neg (M.act v f) := by
  apply cc_add_left_cancel (M.val x) (x := M.act v f)
  rw [← M.act_add_right, cc_add_right_neg, mod_act_zero_right, cc_add_right_neg]

private theorem mod_act_cast_left {R : CommRingData} {E : DGCategory R} (M : DGModule E)
    {x y : E.Ob} {m₁ m₂ n : Int} (hm : m₁ = m₂)
    (v : (M.val y).Carrier m₁) (f : (E.Hom x y).Carrier n) :
    M.act (hm ▸ v) f = (congrArg (· + n) hm) ▸ M.act v f := by
  subst hm; rfl

private theorem mod_act_cast_right {R : CommRingData} {E : DGCategory R} (M : DGModule E)
    {x y : E.Ob} {m n₁ n₂ : Int} (hn : n₁ = n₂)
    (v : (M.val y).Carrier m) (f : (E.Hom x y).Carrier n₁) :
    M.act v (hn ▸ f) = (congrArg (m + ·) hn) ▸ M.act v f := by
  subst hn; rfl

/-! ## Section 2: Cohomology, Quasi-Isomorphisms, and Morita Equivalence Composition -/

private theorem isCoboundary_add {R : CommRingData} (C : CochainComplex R) {n : Int}
    {x y : C.Carrier n} (hx : IsCoboundary C x) (hy : IsCoboundary C y) :
    IsCoboundary C (C.add x y) := by
  rcases hx with ⟨m₁, hm₁, w₁, hw₁⟩
  rcases hy with ⟨m₂, hm₂, w₂, hw₂⟩
  have h12 : m₂ = m₁ := by
    have h := congrArg (· - 1) (hm₂.trans hm₁.symm)
    rw [Int.add_sub_cancel, Int.add_sub_cancel] at h
    exact h
  subst h12
  cases hm₁
  refine ⟨m₂, rfl, C.add w₁ w₂, ?_⟩
  change C.d (C.add w₁ w₂) = C.add x y
  rw [C.d_add]
  have hw₁' : C.d w₁ = x := hw₁
  have hw₂' : C.d w₂ = y := hw₂
  rw [hw₁', hw₂']

private theorem isCoboundary_neg {R : CommRingData} (C : CochainComplex R) {n : Int}
    {x : C.Carrier n} (hx : IsCoboundary C x) : IsCoboundary C (C.neg x) := by
  rcases hx with ⟨m, hm, w, hw⟩
  subst hm
  refine ⟨m, rfl, C.neg w, ?_⟩
  change C.d (C.neg w) = C.neg x
  rw [cc_d_neg]
  have hw' : C.d w = x := hw
  rw [hw']

private theorem isBijective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hg : IsBijective g) (hf : IsBijective f) : IsBijective (fun a => g (f a)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    exact hf.1 x y (hg.1 (f x) (f y) h)
  · intro c
    rcases hg.2 c with ⟨b, hb⟩
    rcases hf.2 b with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    dsimp only
    rw [ha, hb]

private theorem isQuasiIso_comp {R : CommRingData} {A B C : CochainComplex R}
    (g : CochainMap B C) (f : CochainMap A B)
    (hg : IsQuasiIso g) (hf : IsQuasiIso f) :
    IsQuasiIso
      { fn := fun x => g.fn (f.fn x)
        map_add := fun x y => by rw [f.map_add, g.map_add]
        map_smul := fun r x => by rw [f.map_smul, g.map_smul]
        map_d := fun x => by rw [f.map_d, g.map_d] } := by
  intro n
  have hfun : cochainMapCohom
      { fn := fun x => g.fn (f.fn x)
        map_add := fun x y => by rw [f.map_add, g.map_add]
        map_smul := fun r x => by rw [f.map_smul, g.map_smul]
        map_d := fun x => by rw [f.map_d, g.map_d] } n =
      fun a => cochainMapCohom g n (cochainMapCohom f n a) := by
    funext q
    induction q using Quot.ind with | _ _ => rfl
  rw [hfun]
  exact isBijective_comp (hg n) (hf n)

private theorem isQuasiEquiv_isMoritaEquiv {R : CommRingData} {C D : DGCategory R}
    (F : DGFunctor C D) (hF : IsQuasiEquiv F) : IsMoritaEquiv F := by
  refine ⟨hF.1, ?_⟩
  intro M hM y n z hz
  rcases hF.2 y with ⟨x, u, v, hdu, hdv, huv, _⟩
  have hzu_d : (M.val (F.obj x)).d (M.act z u) = (M.val (F.obj x)).zero (n + 0 + 1) := by
    rw [M.act_leibniz, hz, hdu, mod_act_zero_left, mod_act_zero_right,
      cc_smul_zero, cc_cast_zero, cc_cast_zero, (M.val (F.obj x)).zero_add]
  rcases hM x (n + 0) (M.act z u) hzu_d with ⟨m, hm, w0, hw0⟩
  let w : (M.val (F.obj x)).Carrier m := w0
  have hw : hm ▸ (M.val (F.obj x)).d w = M.act z u := hw0
  rcases huv with ⟨mh, hmh, hh, hhh⟩
  have hm_eq : m + 1 = n := by rw [hm, Int.add_zero]
  have hmh_eq : mh = -1 := by
    have h := congrArg (· - 1) hmh
    rw [Int.add_sub_cancel] at h
    exact h
  subst hmh_eq
  have hdwv : (M.val y).d (M.act w v) =
      (Int.add_right_comm m 1 0) ▸ M.act ((M.val (F.obj x)).d w) v := by
    rw [M.act_leibniz, hdv, mod_act_zero_right, cc_smul_zero, cc_cast_zero, (M.val y).add_zero]
  have hdzh : (M.val y).d (M.act z hh) =
      (Int.add_assoc n (-1) 1).symm ▸
        (M.val y).smul (signUnit R n) (M.act z ((D.Hom y y).d hh)) := by
    rw [M.act_leibniz, hz, mod_act_zero_left, cc_cast_zero, (M.val y).zero_add]
  have hhh' : (D.Hom y y).d hh =
      (D.Hom y y).add ((Int.add_zero 0) ▸ D.comp u v) ((D.Hom y y).neg (D.id y)) := hhh
  have hzh_val : M.act z ((D.Hom y y).d hh) =
      (M.val y).add
        (M.act z ((Int.add_zero 0) ▸ D.comp u v))
        ((M.val y).neg (M.act z (D.id y))) := by
    rw [hhh', M.act_add_right, mod_act_neg_right]
  have hdeg1 : m + 0 + 1 = n := by rw [Int.add_zero, hm_eq]
  have hdeg2 : n + -1 = m + 0 := by
    rw [Int.add_zero, ← hm_eq, Int.add_assoc]
    change m + 0 = m
    exact Int.add_zero m
  let term1 : (M.val y).Carrier (m + 0) := M.act w v
  let term2 : (M.val y).Carrier (m + 0) :=
    hdeg2 ▸ (M.val y).smul (signUnit R n) (M.act z hh)
  refine ⟨m + 0, hdeg1, (M.val y).add term1 ((M.val y).neg term2), ?_⟩
  rw [(M.val y).d_add, cc_d_neg, cc_cast_add, cc_cast_neg]
  have ht1 : hdeg1 ▸ (M.val y).d term1 = (Int.add_zero n) ▸ M.act z ((Int.add_zero 0) ▸ D.comp u v) := by
    change hdeg1 ▸ (M.val y).d (M.act w v) = _
    rw [hdwv, cc_cast_trans]
    have htr2 : (Int.add_right_comm m 1 0).trans hdeg1 =
        (congrArg (· + 0) hm).trans
          ((Int.add_assoc n 0 0).trans
            ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n))) := rfl
    rw [htr2]
    rw [← cc_cast_trans (M.val y) (congrArg (· + 0) hm)
      ((Int.add_assoc n 0 0).trans ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n)))]
    rw [← mod_act_cast_left M hm, hw]
    rw [← cc_cast_trans (M.val y) (Int.add_assoc n 0 0)
      ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n)), M.act_comp]
  have ht2 : hdeg1 ▸ (M.val y).d term2 =
      (M.val y).add
        ((Int.add_zero n) ▸ M.act z ((Int.add_zero 0) ▸ D.comp u v))
        ((M.val y).neg z) := by
    change hdeg1 ▸ (M.val y).d (hdeg2 ▸ (M.val y).smul (signUnit R n) (M.act z hh)) = _
    rw [cc_cast_d, (M.val y).d_smul, hdzh, ← cc_cast_smul, ← (M.val y).mul_smul,
      signUnit_mul_self, (M.val y).one_smul, cc_cast_trans, cc_cast_trans,
      hzh_val, cc_cast_add, cc_cast_neg]
    have hzid : ((Int.add_assoc n (-1) 1).symm.trans ((congrArg (· + 1) hdeg2).trans hdeg1)) ▸
        M.act z (D.id y) = z := by
      have heq : ((Int.add_assoc n (-1) 1).symm.trans ((congrArg (· + 1) hdeg2).trans hdeg1)) =
          Int.add_zero n := rfl
      rw [heq]
      exact M.act_id z
    rw [hzid]
  rw [ht1, ht2, cc_neg_add, cc_neg_neg, ← (M.val y).add_assoc, cc_add_right_neg, (M.val y).zero_add]

private theorem part3_comp_morita {R : CommRingData}
    (B Mdg E' E : DGCategory R)
    (ε : DGFunctor B Mdg) (q : DGFunctor Mdg E') (ι : DGFunctor E' E)
    (hε : IsQuasiEquiv ε) (hq : IsQuasiEquiv q) (hι : IsMoritaEquiv ι) :
    IsMoritaEquiv (dgFunctorComp ι (dgFunctorComp q ε)) := by
  have hεM := isQuasiEquiv_isMoritaEquiv ε hε
  have hqM := isQuasiEquiv_isMoritaEquiv q hq
  refine ⟨?_, ?_⟩
  · intro x y
    exact isQuasiIso_comp (ι.map _ _) ((dgFunctorComp q ε).map x y) (hι.1 _ _)
      (isQuasiIso_comp (q.map _ _) (ε.map x y) (hq.1 _ _) (hε.1 x y))
  · intro M hM
    have hM1 : ∀ u : Mdg.Ob, IsAcyclic ((restrictMod (dgFunctorComp ι q) M).val u) :=
      hεM.2 (restrictMod (dgFunctorComp ι q) M) hM
    have hM2 : ∀ v : E'.Ob, IsAcyclic ((restrictMod ι M).val v) :=
      hqM.2 (restrictMod ι M) hM1
    exact hι.2 M hM2

/-! ## Section 3: Part 1 — Strictly Directed Subcategory & Morita Equivalence -/

private structure DirectedHomCarrier {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) (i j : Fin n) (d : Int) where
  ltVal : i.val < j.val → (E.Hom (X i) (X j)).Carrier d
  eqVal : i = j → d = 0 → R.Carrier

private theorem directedHomCarrier_ext {R : CommRingData} {n : Nat}
    {E : DGCategory R} {X : Fin n → E.Ob} {i j : Fin n} {d : Int}
    {a b : DirectedHomCarrier E X i j d}
    (hlt : ∀ h : i.val < j.val, a.ltVal h = b.ltVal h)
    (heq : ∀ (hij : i = j) (hd : d = 0), a.eqVal hij hd = b.eqVal hij hd) :
    a = b := by
  cases a; cases b
  congr
  · funext h; exact hlt h
  · funext hij; funext hd; exact heq hij hd

private abbrev directedHom {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) (i j : Fin n) : CochainComplex R where
  Carrier := DirectedHomCarrier E X i j
  zero d := ⟨fun _ => (E.Hom (X i) (X j)).zero d, fun _ _ => R.zero⟩
  add a b := ⟨fun h => (E.Hom (X i) (X j)).add (a.ltVal h) (b.ltVal h),
              fun hij hd => R.add (a.eqVal hij hd) (b.eqVal hij hd)⟩
  neg a := ⟨fun h => (E.Hom (X i) (X j)).neg (a.ltVal h),
            fun hij hd => R.neg (a.eqVal hij hd)⟩
  smul r a := ⟨fun h => (E.Hom (X i) (X j)).smul r (a.ltVal h),
               fun hij hd => R.mul r (a.eqVal hij hd)⟩
  d a := ⟨fun h => (E.Hom (X i) (X j)).d (a.ltVal h), fun _ _ => R.zero⟩
  add_assoc _ _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).add_assoc _ _ _)
    (fun _ _ => R.add_assoc _ _ _)
  zero_add _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).zero_add _)
    (fun _ _ => R.zero_add _)
  add_zero _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).add_zero _)
    (fun _ _ => R.add_zero _)
  add_left_neg _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).add_left_neg _)
    (fun _ _ => R.add_left_neg _)
  add_comm _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).add_comm _ _)
    (fun _ _ => R.add_comm _ _)
  smul_add _ _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).smul_add _ _ _)
    (fun _ _ => R.left_distrib _ _ _)
  add_smul _ _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).add_smul _ _ _)
    (fun _ _ => R.right_distrib _ _ _)
  mul_smul _ _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).mul_smul _ _ _)
    (fun _ _ => R.mul_assoc _ _ _)
  one_smul _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).one_smul _)
    (fun _ _ => R.one_mul _)
  d_add _ _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).d_add _ _)
    (fun _ _ => (R.zero_add R.zero).symm)
  d_smul r _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).d_smul _ _)
    (fun _ _ => (ring_mul_zero R r).symm)
  d_d _ := directedHomCarrier_ext (fun _ => (E.Hom (X i) (X j)).d_d _)
    (fun _ _ => rfl)

private def directedHomEval {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) (i j : Fin n) :
    CochainMap (directedHom E X i j) (E.Hom (X i) (X j)) where
  fn {d} a :=
    if hlt : i.val < j.val then a.ltVal hlt
    else if heq : i = j then
      if hd : d = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul (a.eqVal heq hd) (E.id (X i)))
      else (E.Hom (X i) (X j)).zero d
    else (E.Hom (X i) (X j)).zero d
  map_add {d} a b := by
    by_cases hlt : i.val < j.val
    · rw [dif_pos hlt, dif_pos hlt, dif_pos hlt]
    · rw [dif_neg hlt, dif_neg hlt, dif_neg hlt]
      by_cases heq : i = j
      · subst heq
        rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
        by_cases hd : d = 0
        · subst hd
          rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
          exact (E.Hom (X i) (X i)).add_smul _ _ _
        · rw [dif_neg hd, dif_neg hd, dif_neg hd, (E.Hom (X i) (X i)).zero_add]
      · rw [dif_neg heq, dif_neg heq, dif_neg heq, (E.Hom (X i) (X j)).zero_add]
  map_smul {d} r a := by
    by_cases hlt : i.val < j.val
    · rw [dif_pos hlt, dif_pos hlt]
    · rw [dif_neg hlt, dif_neg hlt]
      by_cases heq : i = j
      · subst heq
        rw [dif_pos rfl, dif_pos rfl]
        by_cases hd : d = 0
        · subst hd
          rw [dif_pos rfl, dif_pos rfl]
          exact (E.Hom (X i) (X i)).mul_smul _ _ _
        · rw [dif_neg hd, dif_neg hd, cc_smul_zero]
      · rw [dif_neg heq, dif_neg heq, cc_smul_zero]
  map_d {d} a := by
    by_cases hlt : i.val < j.val
    · rw [dif_pos hlt, dif_pos hlt]
    · rw [dif_neg hlt, dif_neg hlt]
      by_cases heq : i = j
      · subst heq
        rw [dif_pos rfl, dif_pos rfl]
        by_cases hd : d = 0
        · subst hd
          rw [dif_neg (by decide : (0 : Int) + 1 ≠ 0), dif_pos rfl]
          change (E.Hom (X i) (X i)).zero (0 + 1) =
            (E.Hom (X i) (X i)).d ((E.Hom (X i) (X i)).smul (a.eqVal rfl rfl) (E.id (X i)))
          rw [(E.Hom (X i) (X i)).d_smul, E.d_id, cc_smul_zero]
        · by_cases hd1 : d + 1 = 0
          · rw [dif_pos hd1, dif_neg hd, cc_d_zero]
            change hd1 ▸ (E.Hom (X i) (X i)).smul R.zero (E.id (X i)) = _
            rw [cc_zero_smul, cc_cast_zero]
          · rw [dif_neg hd1, dif_neg hd, cc_d_zero]
      · rw [dif_neg heq, dif_neg heq, cc_d_zero]

private def directedId {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) (i : Fin n) :
    DirectedHomCarrier E X i i 0 where
  ltVal h := absurd h (Nat.lt_irrefl i.val)
  eqVal _ _ := R.one

private def directedComp {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) {i j k : Fin n} {m l : Int}
    (g : DirectedHomCarrier E X j k m) (f : DirectedHomCarrier E X i j l) :
    DirectedHomCarrier E X i k (m + l) where
  ltVal _ := E.comp ((directedHomEval E X j k).fn g) ((directedHomEval E X i j).fn f)
  eqVal hik _ :=
    if hij : i = j then
      if hm : m = 0 then
        if hl : l = 0 then R.mul (g.eqVal (hij.symm.trans hik) hm) (f.eqVal hij hl)
        else R.zero
      else R.zero
    else R.zero

private theorem directedHomEval_id {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) (i : Fin n) :
    (directedHomEval E X i i).fn (directedId E X i) = E.id (X i) := by
  change (if hlt : i.val < i.val then _ else if heq : i = i then
    if hd : (0 : Int) = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul R.one (E.id (X i)))
    else _ else _) = E.id (X i)
  rw [dif_neg (Nat.lt_irrefl i.val), dif_pos rfl, dif_pos rfl]
  exact (E.Hom (X i) (X i)).one_smul (E.id (X i))

private theorem directedHomEval_comp {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) {i j k : Fin n} {m l : Int}
    (g : DirectedHomCarrier E X j k m) (f : DirectedHomCarrier E X i j l) :
    (directedHomEval E X i k).fn (directedComp E X g f) =
      E.comp ((directedHomEval E X j k).fn g) ((directedHomEval E X i j).fn f) := by
  unfold directedHomEval
  dsimp only
  by_cases hik : i.val < k.val
  · rw [dif_pos hik]; rfl
  · rw [dif_neg hik]
    by_cases heq : i = k
    · subst heq
      rw [dif_pos rfl]
      by_cases hij : i = j
      · subst hij
        rw [dif_neg (Nat.lt_irrefl i.val), dif_pos rfl, dif_neg (Nat.lt_irrefl i.val), dif_pos rfl]
        by_cases hm : m = 0
        · subst hm
          by_cases hl : l = 0
          · subst hl
            rw [dif_pos (Int.add_zero 0), dif_pos rfl, dif_pos rfl]
            change (Int.add_zero 0) ▸ (E.Hom (X i) (X i)).smul
              (if hij : i = i then if hm : (0 : Int) = 0 then if hl : (0 : Int) = 0 then
                R.mul (g.eqVal rfl hm) (f.eqVal hij hl) else R.zero else R.zero else R.zero)
              (E.id (X i)) =
              E.comp ((E.Hom (X i) (X i)).smul (g.eqVal rfl rfl) (E.id (X i)))
                ((E.Hom (X i) (X i)).smul (f.eqVal rfl rfl) (E.id (X i)))
            rw [dif_pos rfl, dif_pos rfl, dif_pos rfl,
              E.comp_smul_left, E.comp_smul_right, (E.Hom (X i) (X i)).mul_smul]
            have hid : E.comp (E.id (X i)) (E.id (X i)) = E.id (X i) := E.comp_id (E.id (X i))
            rw [hid]
          · have hml : 0 + l ≠ 0 := by rw [Int.zero_add]; exact hl
            rw [dif_neg hml, dif_neg hl, dg_comp_zero_right]
        · rw [dif_neg hm, dg_comp_zero_left]
          by_cases hml : m + l = 0
          · rw [dif_pos hml]
            change hml ▸ (E.Hom (X i) (X i)).smul
              (if hij : i = i then if hm' : m = 0 then _ else R.zero else R.zero)
              (E.id (X i)) = _
            rw [dif_pos rfl, dif_neg hm, cc_zero_smul, cc_cast_zero]
          · rw [dif_neg hml]
      · -- i ≠ j: either i < j (so j > i, g evaluates to 0) or j < i (f evaluates to 0)
        have hzero_rhs : E.comp
            (if hlt : j.val < i.val then g.ltVal hlt
              else if heq : j = i then
                if hd : m = 0 then heq ▸ (hd ▸ (E.Hom (X j) (X j)).smul (g.eqVal heq hd) (E.id (X j)))
                else (E.Hom (X j) (X i)).zero m
              else (E.Hom (X j) (X i)).zero m)
            (if hlt : i.val < j.val then f.ltVal hlt
              else if heq : i = j then
                if hd : l = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul (f.eqVal heq hd) (E.id (X i)))
                else (E.Hom (X i) (X j)).zero l
              else (E.Hom (X i) (X j)).zero l) =
            (E.Hom (X i) (X i)).zero (m + l) := by
          by_cases hlt : i.val < j.val
          · rw [dif_neg (Nat.lt_asymm hlt), dif_neg (fun h => hij h.symm), dg_comp_zero_left]
          · rw [dif_neg hlt, dif_neg hij, dg_comp_zero_right]
        rw [hzero_rhs]
        by_cases hml : m + l = 0
        · rw [dif_pos hml]
          change hml ▸ (E.Hom (X i) (X i)).smul (if hij' : i = j then _ else R.zero) (E.id (X i)) = _
          rw [dif_neg hij, cc_zero_smul, cc_cast_zero]
        · rw [dif_neg hml]
    · -- k < i: either i < j (then k < j so g evals to 0), i = j (g evals to 0), or j < i (f evals to 0)
      rw [dif_neg heq]
      have hki : k.val < i.val := by
        cases Nat.lt_or_ge k.val i.val with
        | inl h => exact h
        | inr h =>
          cases Nat.eq_or_lt_of_le h with
          | inl he => exact absurd (Fin.ext he) heq
          | inr hl => exact absurd hl hik
      by_cases hij : i.val < j.val
      · have hkj : k.val < j.val := Nat.lt_trans hki hij
        rw [dif_neg (Nat.lt_asymm hkj), dif_neg (fun h => Nat.ne_of_lt hkj (congrArg Fin.val h).symm),
          dg_comp_zero_left]
      · by_cases heqj : i = j
        · subst heqj
          rw [dif_neg hik, dif_neg heq, dg_comp_zero_left]
        · rw [dif_neg hij, dif_neg heqj, dg_comp_zero_right]

private theorem directedHomCarrier_cast_ltVal {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) {i j : Fin n} {a b : Int} (hab : a = b)
    (u : DirectedHomCarrier E X i j a) (h : i.val < j.val) :
    (hab ▸ u : DirectedHomCarrier E X i j b).ltVal h = hab ▸ u.ltVal h := by
  subst hab; rfl

private theorem directedHomCarrier_cast_eqVal {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) {i j : Fin n} {a b : Int} (hab : a = b)
    (u : DirectedHomCarrier E X i j a) (hij : i = j) (hb : b = 0) :
    (hab ▸ u : DirectedHomCarrier E X i j b).eqVal hij hb = u.eqVal hij (hab.trans hb) := by
  subst hab; rfl

private abbrev directedSubcat {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) : DGCategory R where
  Ob := Fin n
  Hom := directedHom E X
  id := directedId E X
  comp := directedComp E X
  d_id i := directedHomCarrier_ext (fun h => absurd h (Nat.lt_irrefl i.val)) (fun _ _ => rfl)
  comp_assoc {w x y z k m l} h g f := by
    apply directedHomCarrier_ext
    · intro hwz
      rw [directedHomCarrier_cast_ltVal]
      change (Int.add_assoc k m l) ▸
        E.comp ((directedHomEval E X x z).fn (directedComp E X h g)) ((directedHomEval E X w x).fn f) =
        E.comp ((directedHomEval E X y z).fn h) ((directedHomEval E X w y).fn (directedComp E X g f))
      rw [directedHomEval_comp, directedHomEval_comp, E.comp_assoc]
    · intro hwz hkml
      cases hwz
      rw [directedHomCarrier_cast_eqVal]
      change (if hwx : w = x then if hkm : k + m = 0 then if hl : l = 0 then
          R.mul ((directedComp E X h g).eqVal hwx.symm hkm) (f.eqVal hwx hl) else R.zero else R.zero else R.zero) =
        (if hwy : w = y then if hk : k = 0 then if hml : m + l = 0 then
          R.mul (h.eqVal hwy.symm hk) ((directedComp E X g f).eqVal hwy hml) else R.zero else R.zero else R.zero)
      by_cases hwx : w = x
      · subst hwx
        by_cases hwy : w = y
        · subst hwy
          rw [dif_pos rfl, dif_pos rfl]
          by_cases hk : k = 0
          · by_cases hm : m = 0
            · by_cases hl : l = 0
              · subst hk; subst hm; subst hl
                rw [dif_pos (Int.add_zero 0), dif_pos rfl, dif_pos rfl, dif_pos (Int.add_zero 0)]
                change R.mul (if _ : w = w then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                    R.mul (h.eqVal rfl rfl) (g.eqVal rfl rfl) else R.zero else R.zero else R.zero)
                  (f.eqVal rfl rfl) =
                  R.mul (h.eqVal rfl rfl)
                    (if _ : w = w then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                      R.mul (g.eqVal rfl rfl) (f.eqVal rfl rfl) else R.zero else R.zero else R.zero)
                rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl]
                exact R.mul_assoc _ _ _
              · have hml : m + l ≠ 0 := by subst hm; rw [Int.zero_add]; exact hl
                rw [dif_pos (by subst hk; subst hm; exact Int.add_zero 0), dif_neg hl, dif_pos hk, dif_neg hml]
            · have hkm : k + m ≠ 0 := by subst hk; rw [Int.zero_add]; exact hm
              rw [dif_neg hkm, dif_pos hk]
              by_cases hml : m + l = 0
              · rw [dif_pos hml]
                change R.zero = R.mul (h.eqVal rfl hk)
                  (if _ : w = w then if _ : m = 0 then _ else R.zero else R.zero)
                rw [dif_pos rfl, dif_neg hm, ring_mul_zero]
              · rw [dif_neg hml]
          · rw [dif_neg hk]
            by_cases hkm : k + m = 0
            · rw [dif_pos hkm]
              by_cases hl : l = 0
              · rw [dif_pos hl]
                change R.mul (if _ : w = w then if _ : k = 0 then _ else R.zero else R.zero) _ = R.zero
                rw [dif_pos rfl, dif_neg hk, ring_zero_mul]
              · rw [dif_neg hl]
            · rw [dif_neg hkm]
        · rw [dif_pos rfl, dif_neg hwy]
          by_cases hkm : k + m = 0
          · by_cases hl : l = 0
            · rw [dif_pos hkm, dif_pos hl]
              change R.mul (if _ : w = y then _ else R.zero) _ = R.zero
              rw [dif_neg hwy, ring_zero_mul]
            · rw [dif_pos hkm, dif_neg hl]
          · rw [dif_neg hkm]
      · rw [dif_neg hwx]
        by_cases hwy : w = y
        · subst hwy
          rw [dif_pos rfl]
          by_cases hk : k = 0
          · by_cases hml : m + l = 0
            · rw [dif_pos hk, dif_pos hml]
              change R.zero = R.mul _ (if _ : w = x then _ else R.zero)
              rw [dif_neg hwx, ring_mul_zero]
            · rw [dif_pos hk, dif_neg hml]
          · rw [dif_neg hk]
        · rw [dif_neg hwy]
  id_comp {x y m} f := by
    apply directedHomCarrier_ext
    · intro hxy
      rw [directedHomCarrier_cast_ltVal]
      change (Int.zero_add m) ▸
        E.comp ((directedHomEval E X y y).fn (directedId E X y)) ((directedHomEval E X x y).fn f) = f.ltVal hxy
      rw [directedHomEval_id]
      have hfe : (directedHomEval E X x y).fn f = f.ltVal hxy := dif_pos hxy
      rw [hfe, E.id_comp]
    · intro hxy hm
      cases hxy
      rw [directedHomCarrier_cast_eqVal]
      change (if _ : x = x then if _ : (0 : Int) = 0 then if _ : m = 0 then
        R.mul R.one (f.eqVal rfl hm) else R.zero else R.zero else R.zero) = f.eqVal rfl hm
      rw [dif_pos rfl, dif_pos rfl, dif_pos hm, R.one_mul]
  comp_id {x y m} f := by
    apply directedHomCarrier_ext
    · intro hxy
      rw [directedHomCarrier_cast_ltVal]
      change (Int.add_zero m) ▸
        E.comp ((directedHomEval E X x y).fn f) ((directedHomEval E X x x).fn (directedId E X x)) = f.ltVal hxy
      rw [directedHomEval_id]
      have hfe : (directedHomEval E X x y).fn f = f.ltVal hxy := dif_pos hxy
      rw [hfe, E.comp_id]
    · intro hxy hm
      cases hxy
      rw [directedHomCarrier_cast_eqVal]
      change (if _ : x = x then if _ : m = 0 then if _ : (0 : Int) = 0 then
        R.mul (f.eqVal rfl hm) R.one else R.zero else R.zero else R.zero) = f.eqVal rfl hm
      rw [dif_pos rfl, dif_pos hm, dif_pos rfl, R.mul_one]
  comp_add_left {x y z m l} g₁ g₂ f := by
    apply directedHomCarrier_ext
    · intro _
      change E.comp ((directedHomEval E X y z).fn ((directedHom E X y z).add g₁ g₂)) _ = _
      rw [(directedHomEval E X y z).map_add, E.comp_add_left]; rfl
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then
                R.mul (R.add _ _) _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
                (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_pos hl]; exact R.right_distrib _ _ _
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
                (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_neg hl]; exact (R.zero_add _).symm
        · change (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero) =
            R.add (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
              (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [dif_pos hxy, dif_neg hm]; exact (R.zero_add _).symm
      · change (if _ : x = y then _ else R.zero) =
          R.add (if _ : x = y then _ else R.zero) (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (R.zero_add _).symm
  comp_add_right {x y z m l} g f₁ f₂ := by
    apply directedHomCarrier_ext
    · intro _
      change E.comp _ ((directedHomEval E X x y).fn ((directedHom E X x y).add f₁ f₂)) = _
      rw [(directedHomEval E X x y).map_add, E.comp_add_right]; rfl
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then
                R.mul _ (R.add _ _) else R.zero else R.zero else R.zero) =
              R.add (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
                (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_pos hl]; exact R.left_distrib _ _ _
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
                (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_neg hl]; exact (R.zero_add _).symm
        · change (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero) =
            R.add (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
              (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [dif_pos hxy, dif_neg hm]; exact (R.zero_add _).symm
      · change (if _ : x = y then _ else R.zero) =
          R.add (if _ : x = y then _ else R.zero) (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (R.zero_add _).symm
  comp_smul_left {x y z m l} r g f := by
    apply directedHomCarrier_ext
    · intro _
      change E.comp ((directedHomEval E X y z).fn ((directedHom E X y z).smul r g)) _ = _
      rw [(directedHomEval E X y z).map_smul, E.comp_smul_left]; rfl
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then
                R.mul (R.mul r _) _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_pos hl]; exact R.mul_assoc _ _ _
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_neg hl]; exact (ring_mul_zero R r).symm
        · change (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero) =
            R.mul r (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [dif_pos hxy, dif_neg hm]; exact (ring_mul_zero R r).symm
      · change (if _ : x = y then _ else R.zero) = R.mul r (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (ring_mul_zero R r).symm
  comp_smul_right {x y z m l} r g f := by
    apply directedHomCarrier_ext
    · intro _
      change E.comp _ ((directedHomEval E X x y).fn ((directedHom E X x y).smul r f)) = _
      rw [(directedHomEval E X x y).map_smul, E.comp_smul_right]; rfl
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then
                R.mul _ (R.mul r _) else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = y then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_pos hl]; rw [← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]
          · change (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = y then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [dif_pos hxy, dif_pos hm, dif_neg hl]; exact (ring_mul_zero R r).symm
        · change (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero) =
            R.mul r (if _ : x = y then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [dif_pos hxy, dif_neg hm]; exact (ring_mul_zero R r).symm
      · change (if _ : x = y then _ else R.zero) = R.mul r (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (ring_mul_zero R r).symm
  leibniz {x y z m l} g f := by
    apply directedHomCarrier_ext
    · intro hxz
      change (E.Hom (X x) (X z)).d (E.comp ((directedHomEval E X y z).fn g) ((directedHomEval E X x y).fn f)) =
        (E.Hom (X x) (X z)).add
          (((Int.add_right_comm m 1 l) ▸ directedComp E X ((directedHom E X y z).d g) f).ltVal hxz)
          (((Int.add_assoc m l 1).symm ▸
            (directedHom E X x z).smul (signUnit R m) (directedComp E X g ((directedHom E X x y).d f))).ltVal hxz)
      rw [directedHomCarrier_cast_ltVal, directedHomCarrier_cast_ltVal]
      change (E.Hom (X x) (X z)).d (E.comp ((directedHomEval E X y z).fn g) ((directedHomEval E X x y).fn f)) =
        (E.Hom (X x) (X z)).add
          ((Int.add_right_comm m 1 l) ▸
            E.comp ((directedHomEval E X y z).fn ((directedHom E X y z).d g)) ((directedHomEval E X x y).fn f))
          ((Int.add_assoc m l 1).symm ▸
            (E.Hom (X x) (X z)).smul (signUnit R m)
              (E.comp ((directedHomEval E X y z).fn g) ((directedHomEval E X x y).fn ((directedHom E X x y).d f))))
      rw [(directedHomEval E X y z).map_d, (directedHomEval E X x y).map_d, E.leibniz]
    · intro hxz hml
      cases hxz
      change R.zero = R.add
        (((Int.add_right_comm m 1 l) ▸ directedComp E X ((directedHom E X y x).d g) f).eqVal rfl hml)
        (((Int.add_assoc m l 1).symm ▸
          (directedHom E X x x).smul (signUnit R m) (directedComp E X g ((directedHom E X x y).d f))).eqVal rfl hml)
      rw [directedHomCarrier_cast_eqVal, directedHomCarrier_cast_eqVal]
      have h1 : (if hxy : x = y then if hm1 : m + 1 = 0 then if hl : l = 0 then
          R.mul R.zero (f.eqVal hxy hl) else R.zero else R.zero else R.zero) = R.zero := by
        split
        · split
          · split
            · exact ring_zero_mul R _
            · rfl
          · rfl
        · rfl
      have h2 : (if hxy : x = y then if hm : m = 0 then if hl1 : l + 1 = 0 then
          R.mul (g.eqVal hxy.symm hm) R.zero else R.zero else R.zero else R.zero) = R.zero := by
        split
        · split
          · split
            · exact ring_mul_zero R _
            · rfl
          · rfl
        · rfl
      change R.zero = R.add
        (if hxy : x = y then if hm1 : m + 1 = 0 then if hl : l = 0 then
          R.mul R.zero (f.eqVal hxy hl) else R.zero else R.zero else R.zero)
        (R.mul (signUnit R m)
          (if hxy : x = y then if hm : m = 0 then if hl1 : l + 1 = 0 then
            R.mul (g.eqVal hxy.symm hm) R.zero else R.zero else R.zero else R.zero))
      rw [h1, h2, ring_mul_zero, R.zero_add]

private abbrev directedIncl {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) : DGFunctor (directedSubcat E X) E where
  obj := X
  map := directedHomEval E X
  map_id := directedHomEval_id E X
  map_comp := directedHomEval_comp E X

private theorem directedSubcat_strictlyDirected {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob) :
    IsStrictlyDirected (directedSubcat E X) rfl := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij k f
    apply directedHomCarrier_ext
    · intro h; exact absurd h (Nat.lt_asymm hij)
    · intro h _; exact absurd (congrArg Fin.val h) (Nat.ne_of_lt hij).symm
  · intro i k hk f
    apply directedHomCarrier_ext
    · intro h; exact absurd h (Nat.lt_irrefl i.val)
    · intro _ hk0; exact absurd hk0 hk
  · intro i
    refine ⟨?_, ?_⟩
    · intro r s hrs
      have h := congrArg (fun a => a.eqVal rfl rfl) hrs
      change R.mul r R.one = R.mul s R.one at h
      rw [R.mul_one, R.mul_one] at h
      exact h
    · intro b
      refine ⟨b.eqVal rfl rfl, ?_⟩
      apply directedHomCarrier_ext
      · intro h; exact absurd h (Nat.lt_irrefl i.val)
      · intro _ _
        change R.mul (b.eqVal rfl rfl) R.one = b.eqVal rfl rfl
        exact R.mul_one _

private theorem directedIncl_qff {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob)
    (hExc : IsExceptionalCollection E X) :
    IsQuasiFullyFaithful (directedIncl E X) := by
  intro (i : Fin n) (j : Fin n) k
  by_cases hij : i.val < j.val
  · refine ⟨?_, ?_⟩
    · intro q₁ q₂
      induction q₁ using Quot.ind with | _ x₁ =>
      induction q₂ using Quot.ind with | _ x₂ =>
      intro hq'
      -- Since i < j, directedHomEval is literally .ltVal hij, with inverse ⟨fun _ => y, fun heq _ => absurd ...⟩
      have hrel : CohomRel (E.Hom (X i) (X j)) k
          ⟨(directedHomEval E X i j).fn x₁.val, by
            have hx₁ : (directedHom E X i j).d x₁.val = (directedHom E X i j).zero (k + 1) := x₁.property
            rw [← (directedHomEval E X i j).map_d, hx₁]; exact cc_map_zero _ _⟩
          ⟨(directedHomEval E X i j).fn x₂.val, by
            have hx₂ : (directedHom E X i j).d x₂.val = (directedHom E X i j).zero (k + 1) := x₂.property
            rw [← (directedHomEval E X i j).map_d, hx₂]; exact cc_map_zero _ _⟩ := by
        let P : Cohom (E.Hom (X i) (X j)) k → Prop :=
          Quot.lift (fun y : Cocycle (E.Hom (X i) (X j)) k =>
            CohomRel (E.Hom (X i) (X j)) k
              ⟨(directedHomEval E X i j).fn x₁.val, by
                have hx₁ : (directedHom E X i j).d x₁.val = (directedHom E X i j).zero (k + 1) := x₁.property
                rw [← (directedHomEval E X i j).map_d, hx₁]; exact cc_map_zero _ _⟩ y)
            (fun y₁ y₂ hy => propext ⟨fun h1 => by
              have hsum := isCoboundary_add (E.Hom (X i) (X j)) h1 hy
              have heq : (E.Hom (X i) (X j)).add
                  ((E.Hom (X i) (X j)).add ((directedHomEval E X i j).fn x₁.val) ((E.Hom (X i) (X j)).neg y₁.val))
                  ((E.Hom (X i) (X j)).add y₁.val ((E.Hom (X i) (X j)).neg y₂.val)) =
                  (E.Hom (X i) (X j)).add ((directedHomEval E X i j).fn x₁.val) ((E.Hom (X i) (X j)).neg y₂.val) := by
                rw [(E.Hom (X i) (X j)).add_assoc,
                  ← (E.Hom (X i) (X j)).add_assoc ((E.Hom (X i) (X j)).neg y₁.val) y₁.val _,
                  (E.Hom (X i) (X j)).add_left_neg, (E.Hom (X i) (X j)).zero_add]
              rw [heq] at hsum; exact hsum,
            fun h2 => by
              have hneg := isCoboundary_neg (E.Hom (X i) (X j)) hy
              rw [cc_neg_add, cc_neg_neg, (E.Hom (X i) (X j)).add_comm] at hneg
              have hsum := isCoboundary_add (E.Hom (X i) (X j)) h2 hneg
              have heq : (E.Hom (X i) (X j)).add
                  ((E.Hom (X i) (X j)).add ((directedHomEval E X i j).fn x₁.val) ((E.Hom (X i) (X j)).neg y₂.val))
                  ((E.Hom (X i) (X j)).add y₂.val ((E.Hom (X i) (X j)).neg y₁.val)) =
                  (E.Hom (X i) (X j)).add ((directedHomEval E X i j).fn x₁.val) ((E.Hom (X i) (X j)).neg y₁.val) := by
                rw [(E.Hom (X i) (X j)).add_assoc,
                  ← (E.Hom (X i) (X j)).add_assoc ((E.Hom (X i) (X j)).neg y₂.val) y₂.val _,
                  (E.Hom (X i) (X j)).add_left_neg, (E.Hom (X i) (X j)).zero_add]
              rw [heq] at hsum; exact hsum⟩)
        have hP1 : P (cochainMapCohom ((directedIncl E X).map i j) k (Quot.mk _ x₁)) := by
          show CohomRel (E.Hom (X i) (X j)) k _ _
          unfold CohomRel
          rw [cc_add_right_neg]
          refine ⟨k - 1, Int.sub_add_cancel k 1, (E.Hom (X i) (X j)).zero (k - 1), ?_⟩
          rw [cc_d_zero, cc_cast_zero]
        rw [hq'] at hP1
        exact hP1
      apply Quot.sound
      rcases hrel with ⟨m, hm, w, hw⟩
      refine ⟨m, hm, ⟨fun _ => w, fun heq _ => absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij)⟩, ?_⟩
      subst hm
      apply directedHomCarrier_ext
      · intro hlt
        have hw' : (E.Hom (X i) (X j)).d w =
            (E.Hom (X i) (X j)).add ((directedHomEval E X i j).fn x₁.val)
              ((E.Hom (X i) (X j)).neg ((directedHomEval E X i j).fn x₂.val)) := hw
        have h1 : (directedHomEval E X i j).fn x₁.val = x₁.val.ltVal hlt := dif_pos hlt
        have h2 : (directedHomEval E X i j).fn x₂.val = x₂.val.ltVal hlt := dif_pos hlt
        rw [h1, h2] at hw'
        exact hw'
      · intro heq _; exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij)
    · intro b
      induction b using Quot.ind with | _ y =>
      let c : Cocycle ((directedSubcat E X).Hom i j) k :=
        ⟨⟨fun _ => y.val, fun heq _ => absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij)⟩,
         directedHomCarrier_ext (fun _ => y.property) (fun heq _ => absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij))⟩
      refine ⟨Quot.mk _ c, ?_⟩
      apply congrArg (Quot.mk _)
      apply Subtype.ext
      exact dif_pos hij
  · by_cases heq : i = j
    · subst heq
      by_cases hk : k = 0
      · subst hk
        have hbij := hExc.2.1 i
        refine ⟨?_, ?_⟩
        · intro q₁ q₂
          induction q₁ using Quot.ind with | _ x₁ =>
          induction q₂ using Quot.ind with | _ x₂ =>
          intro hq'
          have h1 : cochainMapCohom ((directedIncl E X).map i i) 0 (Quot.mk _ x₁) =
              scalarToCohom E (X i) (x₁.val.eqVal rfl rfl) := by
            apply congrArg (Quot.mk _)
            apply Subtype.ext
            change (if hlt : i.val < i.val then _ else if heq : i = i then
              if hd : (0 : Int) = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul (x₁.val.eqVal heq hd) (E.id (X i)))
              else _ else _) = (E.Hom (X i) (X i)).smul (x₁.val.eqVal rfl rfl) (E.id (X i))
            rw [dif_neg (Nat.lt_irrefl i.val), dif_pos rfl, dif_pos rfl]
          have h2 : cochainMapCohom ((directedIncl E X).map i i) 0 (Quot.mk _ x₂) =
              scalarToCohom E (X i) (x₂.val.eqVal rfl rfl) := by
            apply congrArg (Quot.mk _)
            apply Subtype.ext
            change (if hlt : i.val < i.val then _ else if heq : i = i then
              if hd : (0 : Int) = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul (x₂.val.eqVal heq hd) (E.id (X i)))
              else _ else _) = (E.Hom (X i) (X i)).smul (x₂.val.eqVal rfl rfl) (E.id (X i))
            rw [dif_neg (Nat.lt_irrefl i.val), dif_pos rfl, dif_pos rfl]
          rw [h1, h2] at hq'
          have hval := hbij.1 _ _ hq'
          have hxe : x₁ = x₂ := by
            apply Subtype.ext
            exact directedHomCarrier_ext (fun h => absurd h (Nat.lt_irrefl i.val)) (fun _ _ => hval)
          rw [hxe]
        · intro b
          rcases hbij.2 b with ⟨r, hr⟩
          let c : Cocycle ((directedSubcat E X).Hom i i) 0 :=
            ⟨⟨fun h => absurd h (Nat.lt_irrefl i.val), fun _ _ => r⟩,
             directedHomCarrier_ext (fun h => absurd h (Nat.lt_irrefl i.val)) (fun _ _ => rfl)⟩
          refine ⟨Quot.mk _ c, ?_⟩
          have h1 : cochainMapCohom ((directedIncl E X).map i i) 0 (Quot.mk _ c) =
              scalarToCohom E (X i) r := by
            apply congrArg (Quot.mk _)
            apply Subtype.ext
            change (if hlt : i.val < i.val then _ else if heq : i = i then
              if hd : (0 : Int) = 0 then heq ▸ (hd ▸ (E.Hom (X i) (X i)).smul r (E.id (X i)))
              else (E.Hom (X i) (X i)).zero 0 else (E.Hom (X i) (X i)).zero 0) =
              (E.Hom (X i) (X i)).smul r (E.id (X i))
            rw [dif_neg (Nat.lt_irrefl i.val), dif_pos rfl, dif_pos rfl]
          rw [h1, hr]
      · refine ⟨?_, ?_⟩
        · intro q₁ q₂ _
          induction q₁ using Quot.ind with | _ x₁ =>
          induction q₂ using Quot.ind with | _ x₂ =>
          have hxe : x₁ = x₂ := by
            apply Subtype.ext
            exact directedHomCarrier_ext (fun h => absurd h (Nat.lt_irrefl i.val))
              (fun _ hk0 => absurd hk0 hk)
          rw [hxe]
        · intro b
          induction b using Quot.ind with | _ y =>
          let c0 : Cocycle ((directedSubcat E X).Hom i i) k :=
            ⟨(directedSubcat E X).Hom i i |>.zero k, cc_d_zero _ k⟩
          refine ⟨Quot.mk _ c0, ?_⟩
          apply Quot.sound
          have hcob : IsCoboundary (E.Hom (X i) (X i)) y.val := hExc.2.2 i k hk y.val y.property
          have h0 : ((directedIncl E X).map i i).fn c0.val = (E.Hom (X i) (X i)).zero k :=
            cc_map_zero _ k
          unfold CohomRel
          dsimp only
          rw [h0, (E.Hom (X i) (X i)).zero_add]
          exact isCoboundary_neg _ hcob
    · have hji : j.val < i.val := by
        cases Nat.lt_or_ge j.val i.val with
        | inl h => exact h
        | inr h =>
          cases Nat.eq_or_lt_of_le h with
          | inl he => exact absurd (Fin.ext he) heq
          | inr hl => exact absurd hl hij
      refine ⟨?_, ?_⟩
      · intro q₁ q₂ _
        induction q₁ using Quot.ind with | _ x₁ =>
        induction q₂ using Quot.ind with | _ x₂ =>
        have hxe : x₁ = x₂ := by
          apply Subtype.ext
          exact directedHomCarrier_ext (fun h => absurd h hij) (fun h _ => absurd h heq)
        rw [hxe]
      · intro b
        induction b using Quot.ind with | _ y =>
        let c0 : Cocycle ((directedSubcat E X).Hom i j) k :=
          ⟨(directedSubcat E X).Hom i j |>.zero k, cc_d_zero _ k⟩
        refine ⟨Quot.mk _ c0, ?_⟩
        apply Quot.sound
        have hcob : IsCoboundary (E.Hom (X i) (X j)) y.val := hExc.1 i j hji k y.val y.property
        have h0 : ((directedIncl E X).map i j).fn c0.val = (E.Hom (X i) (X j)).zero k :=
          cc_map_zero _ k
        unfold CohomRel
        dsimp only
        rw [h0, (E.Hom (X i) (X j)).zero_add]
        exact isCoboundary_neg _ hcob

private theorem acyclic_of_shift {R : CommRingData} {E : DGCategory R}
    (M : DGModule E) {Y Z : E.Ob} {k : Int} (sd : ShiftData E Y Z k)
    (hY : IsAcyclic (M.val Y)) : IsAcyclic (M.val Z) := by
  intro n z hz
  have hdzf : (M.val Y).d (M.act z sd.fwd) = (M.val Y).zero (n + -k + 1) := by
    rw [M.act_leibniz, hz, sd.d_fwd, mod_act_zero_left, mod_act_zero_right,
      cc_smul_zero, cc_cast_zero, cc_cast_zero, (M.val Y).zero_add]
  rcases hY (n + -k) (M.act z sd.fwd) hdzf with ⟨m, hm, w, hw⟩
  have hdeg : m + k + 1 = n := by
    have h1 : m + 1 + k = n + -k + k := congrArg (· + k) hm
    rw [Int.add_assoc n (-k) k, Int.add_left_neg, Int.add_zero] at h1
    rw [Int.add_right_comm, h1]
  refine ⟨m + k, hdeg, M.act w sd.bwd, ?_⟩
  rw [M.act_leibniz, sd.d_bwd, mod_act_zero_right, cc_smul_zero, cc_cast_zero, (M.val Z).add_zero,
    cc_cast_trans]
  have hpath : (Int.add_right_comm m 1 k).trans hdeg =
      (congrArg (· + k) hm).trans ((Int.add_assoc n (-k) k).trans
        ((congrArg (n + ·) (Int.add_left_neg k)).trans (Int.add_zero n))) := rfl
  rw [hpath]
  rw [← cc_cast_trans (M.val Z) (congrArg (· + k) hm)
    ((Int.add_assoc n (-k) k).trans ((congrArg (n + ·) (Int.add_left_neg k)).trans (Int.add_zero n)))]
  rw [← mod_act_cast_left M hm, hw]
  rw [← cc_cast_trans (M.val Z) (Int.add_assoc n (-k) k)
    ((congrArg (n + ·) (Int.add_left_neg k)).trans (Int.add_zero n)), M.act_comp]
  rw [← cc_cast_trans (M.val Z) (congrArg (n + ·) (Int.add_left_neg k)) (Int.add_zero n),
    ← mod_act_cast_right M (Int.add_left_neg k), sd.fwd_bwd, M.act_id]

private theorem acyclic_of_retract {R : CommRingData} {E : DGCategory R}
    (M : DGModule E) {Y Z : E.Ob} (rd : RetractData E Y Z)
    (hY : IsAcyclic (M.val Y)) : IsAcyclic (M.val Z) := by
  intro n z hz
  have hdzr : (M.val Y).d (M.act z rd.r) = (M.val Y).zero (n + 0 + 1) := by
    rw [M.act_leibniz, hz, rd.d_r, mod_act_zero_left, mod_act_zero_right,
      cc_smul_zero, cc_cast_zero, cc_cast_zero, (M.val Y).zero_add]
  rcases hY (n + 0) (M.act z rd.r) hdzr with ⟨m, hm, w, hw⟩
  have hdeg : m + 0 + 1 = n := by
    rw [Int.add_zero, hm, Int.add_zero]
  refine ⟨m + 0, hdeg, M.act w rd.s, ?_⟩
  rw [M.act_leibniz, rd.d_s, mod_act_zero_right, cc_smul_zero, cc_cast_zero, (M.val Z).add_zero,
    cc_cast_trans]
  have hpath : (Int.add_right_comm m 1 0).trans hdeg =
      (congrArg (· + 0) hm).trans ((Int.add_assoc n 0 0).trans
        ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n))) := rfl
  rw [hpath]
  rw [← cc_cast_trans (M.val Z) (congrArg (· + 0) hm)
    ((Int.add_assoc n 0 0).trans ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n)))]
  rw [← mod_act_cast_left M hm, hw]
  rw [← cc_cast_trans (M.val Z) (Int.add_assoc n 0 0)
    ((congrArg (n + ·) (Int.add_zero 0)).trans (Int.add_zero n)), M.act_comp]
  have hrs : M.act z (E.comp rd.r rd.s) = M.act z (E.id Z) := congrArg (M.act z) rd.r_s
  rw [hrs, M.act_id]

private theorem acyclic_of_cone {R : CommRingData} {E : DGCategory R}
    (M : DGModule E) {Y Z W : E.Ob} {f : (E.Hom Y Z).Carrier 0}
    (cd : ConeData E Y Z W f)
    (hY : IsAcyclic (M.val Y)) (hZ : IsAcyclic (M.val Z)) :
    IsAcyclic (M.val W) := by
  intro n z hz
  have hzi_d : (M.val Z).d (M.act z cd.i) = (M.val Z).zero (n + 0 + 1) := by
    rw [M.act_leibniz, hz, cd.d_i, mod_act_zero_left, mod_act_zero_right,
      cc_smul_zero, cc_cast_zero, cc_cast_zero, (M.val Z).zero_add]
  rcases hZ (n + 0) (M.act z cd.i) hzi_d with ⟨m₁, hm₁, y, hy⟩
  have hdeg1 : m₁ + 0 + 1 = n := by rw [Int.add_zero, hm₁, Int.add_zero]
  let dyj : (M.val W).Carrier n := hdeg1 ▸ (M.val W).d (M.act y cd.j)
  let z' : (M.val W).Carrier n := (M.val W).add z ((M.val W).neg dyj)
  have hz'_d : (M.val W).d z' = (M.val W).zero (n + 1) := by
    show (M.val W).d ((M.val W).add z ((M.val W).neg (hdeg1 ▸ (M.val W).d (M.act y cd.j)))) = _
    rw [(M.val W).d_add, hz, cc_d_neg, cc_cast_d, (M.val W).d_d,
      cc_cast_zero, cc_neg_zero, (M.val W).zero_add]
  have hz'i : M.act z' cd.i = (M.val Z).zero (n + 0) := by
    have hdyji : M.act dyj cd.i = M.act z cd.i := by
      show M.act (hdeg1 ▸ (M.val W).d (M.act y cd.j)) cd.i = M.act z cd.i
      rw [mod_act_cast_left M hdeg1, M.act_leibniz, M.act_add_left, cc_cast_add]
      have hterm2 : (congrArg (· + 0) hdeg1) ▸
          M.act ((Int.add_assoc m₁ 0 1).symm ▸
            (M.val W).smul (signUnit R m₁) (M.act y ((E.Hom W Z).d cd.j))) cd.i =
          (M.val Z).zero (n + 0) := by
        rw [mod_act_cast_left M (Int.add_assoc m₁ 0 1).symm, cc_cast_trans,
          M.act_smul_left, cc_cast_smul, cd.d_j, mod_act_neg_right]
        have hneg_act : M.act ((M.val W).neg (M.act y (E.comp f cd.p))) cd.i =
            (M.val Z).neg (M.act (M.act y (E.comp f cd.p)) cd.i) := by
          apply cc_add_left_cancel (M.val Z) (x := M.act (M.act y (E.comp f cd.p)) cd.i)
          rw [← M.act_add_left, cc_add_right_neg, mod_act_zero_left, cc_add_right_neg]
        rw [hneg_act, cc_cast_neg, cc_smul_neg]
        have hzero : M.act (M.act y (E.comp f cd.p)) cd.i = (M.val Z).zero (m₁ + (0 + 1) + 0) := by
          have h1 := M.act_comp y (E.comp f cd.p) cd.i
          have h2 := E.comp_assoc f cd.p cd.i
          rw [cd.p_i, dg_comp_zero_right] at h2
          have h3 : E.comp (E.comp f cd.p) cd.i = (E.Hom Z Z).zero (0 + 1 + 0) := h2
          rw [h3, mod_act_zero_right] at h1
          have hcancel : ∀ {a b : Int} (hp : a = b) (x : (M.val Z).Carrier a),
              hp.symm ▸ (hp ▸ x) = x := fun hp x => by subst hp; rfl
          have h4 := congrArg (fun u => (Int.add_assoc m₁ (0 + 1) 0).symm ▸ u) h1
          rw [hcancel, cc_cast_zero] at h4
          exact h4
        rw [hzero, cc_cast_zero, cc_smul_zero, cc_neg_zero]
      rw [hterm2, (M.val Z).add_zero]
      rw [mod_act_cast_left M (Int.add_right_comm m₁ 1 0), cc_cast_trans]
      have hpath : (congrArg (· + 0) (Int.add_right_comm m₁ 1 0)).trans (congrArg (· + 0) hdeg1) =
          (Int.add_assoc (m₁ + 1) 0 0).trans
            ((congrArg (m₁ + 1 + ·) (Int.add_zero 0)).trans
              ((Int.add_zero (m₁ + 1)).trans hm₁)) := rfl
      rw [hpath]
      rw [← cc_cast_trans (M.val Z) (Int.add_assoc (m₁ + 1) 0 0)
        ((congrArg (m₁ + 1 + ·) (Int.add_zero 0)).trans ((Int.add_zero (m₁ + 1)).trans hm₁)), M.act_comp]
      have hji : M.act ((M.val Z).d y) (E.comp cd.j cd.i) = M.act ((M.val Z).d y) (E.id Z) :=
        congrArg (M.act ((M.val Z).d y)) cd.j_i
      rw [hji]
      rw [← cc_cast_trans (M.val Z) (Int.add_zero (m₁ + 1)) hm₁, M.act_id, hy]
    show M.act ((M.val W).add z ((M.val W).neg dyj)) cd.i = (M.val Z).zero (n + 0)
    rw [M.act_add_left]
    have hneg_l : M.act ((M.val W).neg dyj) cd.i = (M.val Z).neg (M.act dyj cd.i) := by
      apply cc_add_left_cancel (M.val Z) (x := M.act dyj cd.i)
      rw [← M.act_add_left, cc_add_right_neg, mod_act_zero_left, cc_add_right_neg]
    rw [hneg_l, hdyji, cc_add_right_neg]
  have hxs_d : (M.val Y).d (M.act z' cd.s) = (M.val Y).zero (n + -1 + 1) := by
    rw [M.act_leibniz, hz'_d, mod_act_zero_left, cc_cast_zero, (M.val Y).zero_add]
    rw [cd.d_s, mod_act_cast_right M (by decide : (0 : Int) + 0 = -1 + 1)]
    have hcomp : M.act z' (E.comp cd.i f) = (M.val Y).zero (n + (0 + 0)) := by
      rw [← M.act_comp, hz'i, mod_act_zero_left, cc_cast_zero]
    rw [hcomp]
    rw [cc_cast_zero (M.val Y) (congrArg (n + ·) (by decide : (0 : Int) + 0 = -1 + 1)),
      cc_smul_zero, cc_cast_zero]
  rcases hY (n + -1) (M.act z' cd.s) hxs_d with ⟨m₂, hm₂, w, hw⟩
  have hdeg2 : m₂ + 1 + 1 = n := by
    have h := congrArg (· + 1) hm₂
    rw [Int.add_assoc n (-1) 1] at h
    have hneg1 : (-1 : Int) + 1 = 0 := by decide
    rw [hneg1, Int.add_zero] at h
    exact h
  have hdwp : hdeg2 ▸ (M.val W).d (M.act w cd.p) = z' := by
    rw [M.act_leibniz, cd.d_p, mod_act_zero_right, cc_smul_zero, cc_cast_zero,
      (M.val W).add_zero]
    rw [cc_cast_trans (M.val W) (Int.add_right_comm m₂ 1 1) hdeg2]
    have hpath : (Int.add_right_comm m₂ 1 1).trans hdeg2 =
        (congrArg (· + 1) hm₂).trans ((Int.add_assoc n (-1) 1).trans
          ((congrArg (n + ·) (Int.add_left_neg 1)).trans (Int.add_zero n))) := rfl
    rw [hpath]
    rw [← cc_cast_trans (M.val W) (congrArg (· + 1) hm₂)
      ((Int.add_assoc n (-1) 1).trans ((congrArg (n + ·) (Int.add_left_neg 1)).trans (Int.add_zero n)))]
    rw [← mod_act_cast_left M hm₂, hw]
    rw [← cc_cast_trans (M.val W) (Int.add_assoc n (-1) 1)
      ((congrArg (n + ·) (Int.add_left_neg 1)).trans (Int.add_zero n)), M.act_comp]
    -- (-1) + 1 = 0 is definitional
    have hdecomp := congrArg (fun u => (Int.add_zero n) ▸ M.act z' u) cd.decomp
    rw [M.act_id, M.act_add_right, cc_cast_add] at hdecomp
    have hij_zero : (Int.add_zero n) ▸ M.act z' ((Int.add_zero 0) ▸ E.comp cd.i cd.j) =
        (M.val W).zero n := by
      have hcomp : M.act z' (E.comp cd.i cd.j) = (Int.add_assoc n 0 0) ▸ M.act (M.act z' cd.i) cd.j :=
        (M.act_comp z' cd.i cd.j).symm
      rw [hcomp, cc_cast_trans, hz'i, mod_act_zero_left, cc_cast_zero]
    rw [hij_zero, (M.val W).zero_add] at hdecomp
    exact hdecomp
  have hcob_dyj : IsCoboundary (M.val W) dyj := ⟨m₁ + 0, hdeg1, M.act y cd.j, rfl⟩
  have hcob_z' : IsCoboundary (M.val W) z' := ⟨m₂ + 1, hdeg2, M.act w cd.p, hdwp⟩
  have hsum := isCoboundary_add (M.val W) hcob_z' hcob_dyj
  have hz_eq : (M.val W).add z' dyj = z := by
    show (M.val W).add ((M.val W).add z ((M.val W).neg dyj)) dyj = z
    rw [(M.val W).add_assoc, (M.val W).add_left_neg, (M.val W).add_zero]
  rw [hz_eq] at hsum
  exact hsum

private theorem directedIncl_morita {R : CommRingData} {n : Nat}
    (E : DGCategory R) (X : Fin n → E.Ob)
    (hExc : IsExceptionalCollection E X) (hFull : IsFullCollection E X) :
    IsMoritaEquiv (directedIncl E X) := by
  refine ⟨directedIncl_qff E X hExc, ?_⟩
  intro M hM Y
  have hHull := hFull Y
  induction hHull with
  | base i => exact hM i
  | shift _ _ _ sd _ ih => exact acyclic_of_shift M sd ih
  | cone _ _ _ _ _ cd _ _ ihY ihZ => exact acyclic_of_cone M cd ihY ihZ
  | retract _ _ rd _ ih => exact acyclic_of_retract M rd ih

private theorem part1_theorem (R : CommRingData) (n : Nat) (E : DGCategory R)
    (X : Fin n → E.Ob) (hExc : IsExceptionalCollection E X) (hFull : IsFullCollection E X) :
    ∃ (E' : DGCategory R) (hOb : E'.Ob = Fin n) (ι : DGFunctor E' E),
      IsStrictlyDirected E' hOb ∧ IsMoritaEquiv ι :=
  ⟨directedSubcat E X, rfl, directedIncl E X,
    directedSubcat_strictlyDirected E X, directedIncl_morita E X hExc hFull⟩

/-! ## Section 4: Finite Sums and Index Enumeration Helpers -/

private theorem sumList_zero {α : Type} (R : CommRingData) (l : List α) :
    sumList R l (fun _ => R.zero) = R.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold sumList
    rw [ih, R.zero_add]

private theorem sumList_add {α : Type} (R : CommRingData) (l : List α) (f g : α → R.Carrier) :
    sumList R l (fun a => R.add (f a) (g a)) = R.add (sumList R l f) (sumList R l g) := by
  induction l with
  | nil => exact (R.zero_add R.zero).symm
  | cons a t ih =>
    unfold sumList
    rw [ih]
    rw [R.add_assoc (f a) (g a) _, ← R.add_assoc (g a) (sumList R t f) _,
      R.add_comm (g a) (sumList R t f), R.add_assoc (sumList R t f) (g a) _,
      ← R.add_assoc (f a) (sumList R t f) _]

private theorem sumList_neg {α : Type} (R : CommRingData) (l : List α) (f : α → R.Carrier) :
    sumList R l (fun a => R.neg (f a)) = R.neg (sumList R l f) := by
  induction l with
  | nil => exact (ring_neg_zero R).symm
  | cons a t ih =>
    unfold sumList
    rw [ih, ring_neg_add]

private theorem sumList_mul_left {α : Type} (R : CommRingData) (l : List α) (r : R.Carrier)
    (f : α → R.Carrier) :
    sumList R l (fun a => R.mul r (f a)) = R.mul r (sumList R l f) := by
  induction l with
  | nil => exact (ring_mul_zero R r).symm
  | cons a t ih =>
    unfold sumList
    rw [ih, R.left_distrib]

private theorem sumList_mul_right {α : Type} (R : CommRingData) (l : List α)
    (f : α → R.Carrier) (r : R.Carrier) :
    sumList R l (fun a => R.mul (f a) r) = R.mul (sumList R l f) r := by
  induction l with
  | nil => exact (ring_zero_mul R r).symm
  | cons a t ih =>
    unfold sumList
    rw [ih, R.right_distrib]

private theorem sumList_congr {α : Type} (R : CommRingData) (l : List α) (f g : α → R.Carrier)
    (h : ∀ a, a ∈ l → f a = g a) :
    sumList R l f = sumList R l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold sumList
    rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

private theorem sumList_eq_zero_of_all {α : Type} (R : CommRingData) (l : List α)
    (f : α → R.Carrier) (h : ∀ a, a ∈ l → f a = R.zero) :
    sumList R l f = R.zero := by
  rw [sumList_congr R l f (fun _ => R.zero) h, sumList_zero]

private theorem sumList_swap {α β : Type} (R : CommRingData) (l₁ : List α) (l₂ : List β)
    (f : α → β → R.Carrier) :
    sumList R l₁ (fun a => sumList R l₂ (fun b => f a b)) =
    sumList R l₂ (fun b => sumList R l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => exact (sumList_zero R l₂).symm
  | cons a t ih =>
    change R.add (sumList R l₂ (fun b => f a b)) (sumList R t (fun a' => sumList R l₂ (fun b => f a' b))) =
      sumList R l₂ (fun b => R.add (f a b) (sumList R t (fun a' => f a' b)))
    rw [ih, sumList_add]

private theorem sumList_eq_of_mem_nodup {α : Type} (R : CommRingData) {l : List α}
    (hnd : l.Nodup) {x : α} (hx : x ∈ l) (f : α → R.Carrier)
    (h0 : ∀ y, y ∈ l → y ≠ x → f y = R.zero) :
    sumList R l f = f x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    cases hnd with
    | cons hnot hndt =>
      cases hx with
      | head =>
        change R.add (f x) (sumList R t f) = f x
        have ht0 : sumList R t f = R.zero :=
          sumList_eq_zero_of_all R t f (fun y hy => h0 y (List.Mem.tail _ hy) (fun heq => by subst heq; exact hnot y hy rfl))
        rw [ht0, R.add_zero]
      | tail _ hxt =>
        change R.add (f a) (sumList R t f) = f x
        have hax : a ≠ x := fun heq => by subst heq; exact hnot a hxt rfl
        rw [h0 a (List.Mem.head _) hax, R.zero_add]
        exact ih hndt hxt (fun y hy hne => h0 y (List.Mem.tail _ hy) hne)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases hnd with
    | cons hnot hndt =>
      apply List.Pairwise.cons
      · intro y hy heq
        rcases List.mem_map.mp hy with ⟨z, hz, hfz⟩
        have haz : a = z := hinj a z (heq.trans hfz.symm)
        subst haz
        exact hnot a hz rfl
      · exact ih hndt

private theorem nodup_append_disj {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ a, a ∈ l₁ → a ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a t ih =>
    cases h1 with
    | cons hnot hndt =>
      apply List.Pairwise.cons
      · intro y hy heq
        subst heq
        cases List.mem_append.mp hy with
        | inl hyt => exact hnot a hyt rfl
        | inr hy2 => exact hdisj a (List.Mem.head _) hy2
      · exact ih hndt (fun b hb => hdisj b (List.Mem.tail _ hb))

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {g : α → List β}
    (hl : l.Nodup) (hg : ∀ a, a ∈ l → (g a).Nodup)
    (hdisj : ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ y, y ∈ g a → y ∉ g b) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases hl with
    | cons hnot hndt =>
      change (g a ++ t.flatMap g).Nodup
      apply nodup_append_disj
      · exact hg a (List.Mem.head _)
      · exact ih hndt (fun b hb => hg b (List.Mem.tail _ hb))
          (fun b c hb hc hne => hdisj b c (List.Mem.tail _ hb) (List.Mem.tail _ hc) hne)
      · intro y hya hyt
        rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hyb⟩
        have hab : a ≠ b := fun heq => by subst heq; exact hnot a hbt rfl
        exact hdisj a b (List.Mem.head _) (List.Mem.tail _ hbt) hab y hya hyb

private def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

private theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ m ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact List.Mem.head _
      | succ k =>
        apply List.Mem.tail
        exact List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hv⟩, ih ⟨k, Nat.lt_of_succ_lt_succ hv⟩, rfl⟩

private theorem nodup_allFin (n : Nat) : (allFin n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    apply List.Pairwise.cons
    · intro y hy heq
      rcases List.mem_map.mp hy with ⟨z, _, hfz⟩
      have h0 : (0 : Nat) = z.val + 1 := congrArg Fin.val (heq.trans hfz.symm)
      exact Nat.noConfusion h0
    · exact nodup_map_inj (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) ih

/-! ## Section 5: Minimal DG Category Realization `minCatDG` -/

private theorem minCatHom_ext {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {d : Int} {f g : MinCatHom M i j d}
    (hs : ∀ (hij : i = j) (hd : d = 0), f.scalar hij hd = g.scalar hij hd)
    (hc : ∀ (hij : i.val < j.val) (u : M.Gen i j), f.coeff hij u = g.coeff hij u) :
    f = g := by
  cases f; cases g
  have h1 : (fun hij hd => _) = (fun hij hd => _) := funext fun hij => funext fun hd => hs hij hd
  have h2 : (fun hij u => _) = (fun hij u => _) := funext fun hij => funext fun u => hc hij u
  congr

private abbrev minCatHomCC {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : CochainComplex R where
  Carrier d := MinCatHom M i j d
  zero d :=
    { scalar := fun _ _ => R.zero
      coeff := fun _ _ => R.zero
      deg_ok := fun _ _ _ => rfl }
  add f g :=
    { scalar := fun hij hd => R.add (f.scalar hij hd) (g.scalar hij hd)
      coeff := fun hij u => R.add (f.coeff hij u) (g.coeff hij u)
      deg_ok := fun hij u hu => by rw [f.deg_ok hij u hu, g.deg_ok hij u hu, R.zero_add] }
  neg f :=
    { scalar := fun hij hd => R.neg (f.scalar hij hd)
      coeff := fun hij u => R.neg (f.coeff hij u)
      deg_ok := fun hij u hu => by rw [f.deg_ok hij u hu, ring_neg_zero] }
  smul r f :=
    { scalar := fun hij hd => R.mul r (f.scalar hij hd)
      coeff := fun hij u => R.mul r (f.coeff hij u)
      deg_ok := fun hij u hu => by rw [f.deg_ok hij u hu, ring_mul_zero] }
  d _ :=
    { scalar := fun _ _ => R.zero
      coeff := fun _ _ => R.zero
      deg_ok := fun _ _ _ => rfl }
  add_assoc _ _ _ := minCatHom_ext (fun _ _ => R.add_assoc _ _ _) (fun _ _ => R.add_assoc _ _ _)
  add_comm _ _ := minCatHom_ext (fun _ _ => R.add_comm _ _) (fun _ _ => R.add_comm _ _)
  zero_add _ := minCatHom_ext (fun _ _ => R.zero_add _) (fun _ _ => R.zero_add _)
  add_zero _ := minCatHom_ext (fun _ _ => R.add_zero _) (fun _ _ => R.add_zero _)
  add_left_neg _ := minCatHom_ext (fun _ _ => R.add_left_neg _) (fun _ _ => R.add_left_neg _)
  one_smul _ := minCatHom_ext (fun _ _ => R.one_mul _) (fun _ _ => R.one_mul _)
  mul_smul _ _ _ := minCatHom_ext (fun _ _ => R.mul_assoc _ _ _) (fun _ _ => R.mul_assoc _ _ _)
  smul_add _ _ _ := minCatHom_ext (fun _ _ => R.left_distrib _ _ _) (fun _ _ => R.left_distrib _ _ _)
  add_smul _ _ _ := minCatHom_ext (fun _ _ => R.right_distrib _ _ _) (fun _ _ => R.right_distrib _ _ _)
  d_add _ _ := minCatHom_ext (fun _ _ => (R.zero_add _).symm) (fun _ _ => (R.zero_add _).symm)
  d_smul r _ := minCatHom_ext (fun _ _ => (ring_mul_zero R r).symm) (fun _ _ => (ring_mul_zero R r).symm)
  d_d _ := rfl

private def minCatId {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i : Fin n) : MinCatHom M i i 0 where
  scalar _ _ := R.one
  coeff h _ := absurd h (Nat.lt_irrefl i.val)
  deg_ok h _ _ := absurd h (Nat.lt_irrefl i.val)

private def minCatComp {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} {m l : Int}
    (g : MinCatHom M k j m) (f : MinCatHom M i k l) : MinCatHom M i j (m + l) where
  scalar hij _ :=
    if hik : i = k then
      if hm : m = 0 then
        if hl : l = 0 then
          R.mul (g.scalar (hik.symm.trans hij) hm) (f.scalar hik hl)
        else R.zero
      else R.zero
    else R.zero
  coeff hij h :=
    if hik : i = k then
      if hl : l = 0 then R.mul (g.coeff (hik ▸ hij) (hik ▸ h)) (f.scalar hik hl) else R.zero
    else if hkj : k = j then
      if hm : m = 0 then R.mul (g.scalar hkj hm) (f.coeff (hkj.symm ▸ hij) (hkj.symm ▸ h)) else R.zero
    else if hlt : i.val < k.val ∧ k.val < j.val then
      sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (f.coeff hlt.1 g₁) (g.coeff hlt.2 g₂)) (M.compCoeff g₁ g₂ h)))
    else R.zero
  deg_ok hij h hdeg := by
    by_cases hik : i = k
    · subst hik
      rw [dif_pos rfl]
      by_cases hl : l = 0
      · subst hl
        rw [dif_pos rfl]
        have hm : M.genDeg h ≠ m := by rw [Int.add_zero] at hdeg; exact hdeg
        rw [g.deg_ok hij h hm, ring_zero_mul]
      · rw [dif_neg hl]
    · rw [dif_neg hik]
      by_cases hkj : k = j
      · subst hkj
        rw [dif_pos rfl]
        by_cases hm : m = 0
        · subst hm
          rw [dif_pos rfl]
          have hl : M.genDeg h ≠ l := by rw [Int.zero_add] at hdeg; exact hdeg
          rw [f.deg_ok hij h hl, ring_mul_zero]
        · rw [dif_neg hm]
      · rw [dif_neg hkj]
        by_cases hlt : i.val < k.val ∧ k.val < j.val
        · rw [dif_pos hlt]
          apply sumList_eq_zero_of_all
          intro g₁ _
          apply sumList_eq_zero_of_all
          intro g₂ _
          by_cases hg1 : M.genDeg g₁ = l
          · by_cases hg2 : M.genDeg g₂ = m
            · have hne : M.genDeg h ≠ M.genDeg g₁ + M.genDeg g₂ := by
                rw [hg1, hg2, Int.add_comm]; exact hdeg
              rw [M.compCoeff_deg g₁ g₂ h hne, ring_mul_zero]
            · rw [g.deg_ok hlt.2 g₂ hg2, ring_mul_zero, ring_zero_mul]
          · rw [f.deg_ok hlt.1 g₁ hg1, ring_zero_mul, ring_zero_mul]
        · rw [dif_neg hlt]

private theorem minCatHom_cast_scalar {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {a b : Int} (hab : a = b) (u : MinCatHom M i j a) (hij : i = j) (hb : b = 0) :
    (hab ▸ u : MinCatHom M i j b).scalar hij hb = u.scalar hij (hab.trans hb) := by
  subst hab; rfl

private theorem minCatHom_cast_coeff {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {a b : Int} (hab : a = b) (u : MinCatHom M i j a) (hij : i.val < j.val)
    (h : M.Gen i j) :
    (hab ▸ u : MinCatHom M i j b).coeff hij h = u.coeff hij h := by
  subst hab; rfl

private theorem minCatComp_coeff_eq_left {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {m l : Int} (g : MinCatHom M i j m) (f : MinCatHom M i i l)
    (hij : i.val < j.val) (h : M.Gen i j) :
    (minCatComp M g f).coeff hij h =
      if hl : l = 0 then R.mul (g.coeff hij h) (f.scalar rfl hl) else R.zero := by
  unfold minCatComp; exact dif_pos rfl

private theorem minCatComp_coeff_eq_right {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {m l : Int} (g : MinCatHom M j j m) (f : MinCatHom M i j l)
    (hij : i.val < j.val) (h : M.Gen i j) :
    (minCatComp M g f).coeff hij h =
      if hm : m = 0 then R.mul (g.scalar rfl hm) (f.coeff hij h) else R.zero := by
  unfold minCatComp; dsimp only
  have hne : i ≠ j := fun heq => Nat.ne_of_lt hij (congrArg Fin.val heq)
  rw [dif_neg hne, dif_pos rfl]

private theorem minCatComp_coeff_lt {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i k j : Fin n} {m l : Int} (g : MinCatHom M k j m) (f : MinCatHom M i k l)
    (hik : i.val < k.val) (hkj : k.val < j.val) (h : M.Gen i j) :
    (minCatComp M g f).coeff (Nat.lt_trans hik hkj) h =
      sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (f.coeff hik g₁) (g.coeff hkj g₂)) (M.compCoeff g₁ g₂ h))) := by
  unfold minCatComp; dsimp only
  have hne1 : i ≠ k := fun heq => Nat.ne_of_lt hik (congrArg Fin.val heq)
  have hne2 : k ≠ j := fun heq => Nat.ne_of_lt hkj (congrArg Fin.val heq)
  rw [dif_neg hne1, dif_neg hne2, dif_pos (And.intro hik hkj)]

private theorem minCatComp_coeff_zero_of_not_between {R : CommRingData} {n : Nat}
    {M : DirectedMinCat R n} {i k j : Fin n} {m l : Int}
    (g : MinCatHom M k j m) (f : MinCatHom M i k l)
    (hij : i.val < j.val) (hik : i ≠ k) (hkj : k ≠ j)
    (hnot : ¬ (i.val < k.val ∧ k.val < j.val)) (h : M.Gen i j) :
    (minCatComp M g f).coeff hij h = R.zero := by
  unfold minCatComp; dsimp only
  rw [dif_neg hik, dif_neg hkj, dif_neg hnot]

private abbrev minCatDG {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) : DGCategory R where
  Ob := Fin n
  Hom := minCatHomCC M
  id := minCatId M
  comp := minCatComp M
  d_id _ := rfl
  comp_assoc {w x y z k m l} h g f := by
    apply minCatHom_ext
    · intro hwz hkml
      cases hwz
      rw [minCatHom_cast_scalar]
      change (if hwx : w = x then if hkm : k + m = 0 then if hl : l = 0 then
          R.mul ((minCatComp M h g).scalar hwx.symm hkm) (f.scalar hwx hl) else R.zero else R.zero else R.zero) =
        (if hwy : w = y then if hk : k = 0 then if hml : m + l = 0 then
          R.mul (h.scalar hwy.symm hk) ((minCatComp M g f).scalar hwy hml) else R.zero else R.zero else R.zero)
      by_cases hwx : w = x
      · subst hwx
        by_cases hwy : w = y
        · subst hwy
          rw [dif_pos rfl, dif_pos rfl]
          by_cases hk : k = 0
          · by_cases hm : m = 0
            · by_cases hl : l = 0
              · subst hk; subst hm; subst hl
                rw [dif_pos (Int.add_zero 0), dif_pos rfl, dif_pos rfl, dif_pos (Int.add_zero 0)]
                change R.mul (if _ : w = w then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                    R.mul (h.scalar rfl rfl) (g.scalar rfl rfl) else R.zero else R.zero else R.zero) (f.scalar rfl rfl) =
                  R.mul (h.scalar rfl rfl) (if _ : w = w then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                    R.mul (g.scalar rfl rfl) (f.scalar rfl rfl) else R.zero else R.zero else R.zero)
                rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl, dif_pos rfl]
                exact R.mul_assoc _ _ _
              · have hml : m + l ≠ 0 := by subst hm; rw [Int.zero_add]; exact hl
                rw [dif_pos (by subst hk; subst hm; rfl), dif_neg hl, dif_pos hk, dif_neg hml]
            · have hkm : k + m ≠ 0 := by subst hk; rw [Int.zero_add]; exact hm
              rw [dif_neg hkm, dif_pos hk]
              by_cases hml : m + l = 0
              · rw [dif_pos hml]
                change R.zero = R.mul _ (if _ : w = w then if _ : m = 0 then _ else R.zero else R.zero)
                rw [dif_pos rfl, dif_neg hm, ring_mul_zero]
              · rw [dif_neg hml]
          · rw [dif_neg hk]
            by_cases hkm : k + m = 0
            · by_cases hl : l = 0
              · rw [dif_pos hkm, dif_pos hl]
                change R.mul (if _ : w = w then if _ : k = 0 then _ else R.zero else R.zero) _ = R.zero
                rw [dif_pos rfl, dif_neg hk, ring_zero_mul]
              · rw [dif_pos hkm, dif_neg hl]
            · rw [dif_neg hkm]
        · rw [dif_pos rfl, dif_neg hwy]
          by_cases hkm : k + m = 0
          · by_cases hl : l = 0
            · rw [dif_pos hkm, dif_pos hl]
              change R.mul (if _ : w = y then _ else R.zero) _ = R.zero
              rw [dif_neg hwy, ring_zero_mul]
            · rw [dif_pos hkm, dif_neg hl]
          · rw [dif_neg hkm]
      · rw [dif_neg hwx]
        by_cases hwy : w = y
        · subst hwy
          rw [dif_pos rfl]
          by_cases hk : k = 0
          · by_cases hml : m + l = 0
            · rw [dif_pos hk, dif_pos hml]
              change R.zero = R.mul _ (if _ : w = x then _ else R.zero)
              rw [dif_neg hwx, ring_mul_zero]
            · rw [dif_pos hk, dif_neg hml]
          · rw [dif_neg hk]
        · rw [dif_neg hwy]
    · intro hwz u
      rw [minCatHom_cast_coeff]
      by_cases hwx : w = x
      · subst hwx
        rw [minCatComp_coeff_eq_left]
        by_cases hl : l = 0
        · subst hl
          rw [dif_pos rfl]
          by_cases hwy : w = y
          · subst hwy
            rw [minCatComp_coeff_eq_left, minCatComp_coeff_eq_left]
            by_cases hm : m = 0
            · subst hm
              rw [dif_pos rfl, dif_pos (Int.add_zero 0)]
              change R.mul (R.mul (h.coeff hwz u) (g.scalar rfl rfl)) (f.scalar rfl rfl) =
                R.mul (h.coeff hwz u) (if _ : w = w then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                  R.mul (g.scalar rfl rfl) (f.scalar rfl rfl) else R.zero else R.zero else R.zero)
              rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
              exact R.mul_assoc _ _ _
            · have hm0 : m + 0 ≠ 0 := by rw [Int.add_zero]; exact hm
              rw [dif_neg hm, dif_neg hm0, ring_zero_mul]
          · by_cases hyz : y = z
            · subst hyz
              rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
              by_cases hk : k = 0
              · subst hk
                rw [dif_pos rfl, dif_pos rfl, minCatComp_coeff_eq_left, dif_pos rfl]
                exact R.mul_assoc _ _ _
              · rw [dif_neg hk, dif_neg hk, ring_zero_mul]
            · by_cases hlt : w.val < y.val ∧ y.val < z.val
              · rw [minCatComp_coeff_lt h g hlt.1 hlt.2 u, minCatComp_coeff_lt h (minCatComp M g f) hlt.1 hlt.2 u]
                rw [← sumList_mul_right]
                apply sumList_congr; intro g₁ _
                rw [← sumList_mul_right]
                apply sumList_congr; intro g₂ _
                rw [minCatComp_coeff_eq_left, dif_pos rfl]
                rw [R.mul_comm _ (f.scalar rfl rfl), ← R.mul_assoc, ← R.mul_assoc,
                  R.mul_comm (f.scalar rfl rfl) (g.coeff hlt.1 g₁),
                  R.mul_assoc (R.mul (g.coeff hlt.1 g₁) (f.scalar rfl rfl))]
              · rw [minCatComp_coeff_zero_of_not_between h g hwz hwy hyz hlt u,
                  minCatComp_coeff_zero_of_not_between h (minCatComp M g f) hwz hwy hyz hlt u,
                  ring_zero_mul]
        · rw [dif_neg hl]
          by_cases hwy : w = y
          · subst hwy
            rw [minCatComp_coeff_eq_left]
            by_cases hml : m + l = 0
            · rw [dif_pos hml]
              change R.zero = R.mul _ (if _ : w = w then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
              by_cases hm : m = 0
              · rw [dif_pos rfl, dif_pos hm, dif_neg hl, ring_mul_zero]
              · rw [dif_pos rfl, dif_neg hm, ring_mul_zero]
            · rw [dif_neg hml]
          · by_cases hyz : y = z
            · subst hyz
              rw [minCatComp_coeff_eq_right]
              by_cases hk : k = 0
              · rw [dif_pos hk, minCatComp_coeff_eq_left, dif_neg hl, ring_mul_zero]
              · rw [dif_neg hk]
            · by_cases hlt : w.val < y.val ∧ y.val < z.val
              · rw [minCatComp_coeff_lt h (minCatComp M g f) hlt.1 hlt.2 u]
                symm
                apply sumList_eq_zero_of_all; intro g₁ _
                apply sumList_eq_zero_of_all; intro g₂ _
                rw [minCatComp_coeff_eq_left, dif_neg hl, ring_zero_mul, ring_zero_mul]
              · rw [minCatComp_coeff_zero_of_not_between h (minCatComp M g f) hwz hwy hyz hlt u]
      · by_cases hxy : x = y
        · subst hxy
          by_cases hm : m = 0
          · subst hm
            by_cases hxz : x = z
            · subst hxz
              rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
              by_cases hk : k = 0
              · subst hk
                rw [dif_pos (Int.add_zero 0), dif_pos rfl, minCatComp_coeff_eq_right, dif_pos rfl]
                change R.mul (if _ : x = x then if _ : (0 : Int) = 0 then if _ : (0 : Int) = 0 then
                    R.mul (h.scalar rfl rfl) (g.scalar rfl rfl) else R.zero else R.zero else R.zero) (f.coeff hwz u) =
                  R.mul (h.scalar rfl rfl) (R.mul (g.scalar rfl rfl) (f.coeff hwz u))
                rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
                exact R.mul_assoc _ _ _
              · have hk0 : k + 0 ≠ 0 := by rw [Int.add_zero]; exact hk
                rw [dif_neg hk0, dif_neg hk]
            · by_cases hlt : w.val < x.val ∧ x.val < z.val
              · rw [minCatComp_coeff_lt (minCatComp M h g) f hlt.1 hlt.2 u,
                  minCatComp_coeff_lt h (minCatComp M g f) hlt.1 hlt.2 u]
                apply sumList_congr; intro g₁ _
                apply sumList_congr; intro g₂ _
                rw [minCatComp_coeff_eq_left, dif_pos rfl, minCatComp_coeff_eq_right, dif_pos rfl]
                rw [R.mul_comm (h.coeff hlt.2 g₂) (g.scalar rfl rfl),
                  ← R.mul_assoc (f.coeff hlt.1 g₁),
                  R.mul_comm (f.coeff hlt.1 g₁) (g.scalar rfl rfl)]
              · rw [minCatComp_coeff_zero_of_not_between (minCatComp M h g) f hwz hwx hxz hlt u,
                  minCatComp_coeff_zero_of_not_between h (minCatComp M g f) hwz hwx hxz hlt u]
          · by_cases hxz : x = z
            · subst hxz
              rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
              have hL0 : (if hkm : k + m = 0 then R.mul ((minCatComp M h g).scalar rfl hkm) (f.coeff hwz u) else R.zero) = R.zero := by
                by_cases hkm : k + m = 0
                · rw [dif_pos hkm]
                  change R.mul (if _ : x = x then if _ : k = 0 then if _ : m = 0 then _ else R.zero else R.zero else R.zero) _ = R.zero
                  by_cases hk : k = 0
                  · rw [dif_pos rfl, dif_pos hk, dif_neg hm, ring_zero_mul]
                  · rw [dif_pos rfl, dif_neg hk, ring_zero_mul]
                · rw [dif_neg hkm]
              have hR0 : (if hk : k = 0 then R.mul (h.scalar rfl hk) ((minCatComp M g f).coeff hwz u) else R.zero) = R.zero := by
                by_cases hk : k = 0
                · rw [dif_pos hk, minCatComp_coeff_eq_right, dif_neg hm, ring_mul_zero]
                · rw [dif_neg hk]
              rw [hL0, hR0]
            · by_cases hlt : w.val < x.val ∧ x.val < z.val
              · rw [minCatComp_coeff_lt (minCatComp M h g) f hlt.1 hlt.2 u,
                  minCatComp_coeff_lt h (minCatComp M g f) hlt.1 hlt.2 u]
                apply sumList_congr; intro g₁ _
                apply sumList_congr; intro g₂ _
                rw [minCatComp_coeff_eq_left, dif_neg hm, minCatComp_coeff_eq_right, dif_neg hm,
                  ring_mul_zero, ring_zero_mul, ring_zero_mul, ring_zero_mul]
              · rw [minCatComp_coeff_zero_of_not_between (minCatComp M h g) f hwz hwx hxz hlt u,
                  minCatComp_coeff_zero_of_not_between h (minCatComp M g f) hwz hwx hxz hlt u]
        · by_cases hyz : y = z
          · subst hyz
            rw [minCatComp_coeff_eq_right]
            by_cases hk : k = 0
            · subst hk
              rw [dif_pos rfl]
              by_cases hlt : w.val < x.val ∧ x.val < y.val
              · rw [minCatComp_coeff_lt (minCatComp M h g) f hlt.1 hlt.2 u,
                  minCatComp_coeff_lt g f hlt.1 hlt.2 u, ← sumList_mul_left]
                apply sumList_congr; intro g₁ _
                rw [← sumList_mul_left]
                apply sumList_congr; intro g₂ _
                rw [minCatComp_coeff_eq_right, dif_pos rfl]
                rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (f.coeff hlt.1 g₁) (h.scalar rfl rfl),
                  R.mul_assoc (h.scalar rfl rfl) (f.coeff hlt.1 g₁)]
              · rw [minCatComp_coeff_zero_of_not_between (minCatComp M h g) f hwz hwx hxy hlt u,
                  minCatComp_coeff_zero_of_not_between g f hwz hwx hxy hlt u, ring_mul_zero]
            · rw [dif_neg hk]
              by_cases hlt : w.val < x.val ∧ x.val < y.val
              · rw [minCatComp_coeff_lt (minCatComp M h g) f hlt.1 hlt.2 u]
                apply sumList_eq_zero_of_all; intro g₁ _
                apply sumList_eq_zero_of_all; intro g₂ _
                rw [minCatComp_coeff_eq_right, dif_neg hk, ring_mul_zero, ring_zero_mul]
              · rw [minCatComp_coeff_zero_of_not_between (minCatComp M h g) f hwz hwx hxy hlt u]
          · by_cases h3 : w.val < x.val ∧ x.val < y.val ∧ y.val < z.val
            · have hwx_lt : w.val < x.val := h3.1
              have hxy_lt : x.val < y.val := h3.2.1
              have hyz_lt : y.val < z.val := h3.2.2
              have hxz_lt : x.val < z.val := Nat.lt_trans hxy_lt hyz_lt
              have hwy_lt : w.val < y.val := Nat.lt_trans hwx_lt hxy_lt
              rw [minCatComp_coeff_lt (minCatComp M h g) f hwx_lt hxz_lt u,
                minCatComp_coeff_lt h (minCatComp M g f) hwy_lt hyz_lt u]
              have hL : sumList R (M.genList w x) (fun g₁ =>
                  sumList R (M.genList x z) (fun v =>
                    R.mul (R.mul (f.coeff hwx_lt g₁) ((minCatComp M h g).coeff hxz_lt v))
                      (M.compCoeff g₁ v u))) =
                  sumList R (M.genList w x) (fun g₁ =>
                    sumList R (M.genList x y) (fun g₂ =>
                      sumList R (M.genList y z) (fun g₃ =>
                        R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                          (sumList R (M.genList x z) (fun v =>
                            R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v u)))))) := by
                apply sumList_congr; intro g₁ _
                have step1 : sumList R (M.genList x z) (fun v =>
                    R.mul (R.mul (f.coeff hwx_lt g₁) ((minCatComp M h g).coeff hxz_lt v))
                      (M.compCoeff g₁ v u)) =
                    sumList R (M.genList x z) (fun v =>
                      sumList R (M.genList x y) (fun g₂ =>
                        sumList R (M.genList y z) (fun g₃ =>
                          R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                            (R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v u))))) := by
                  apply sumList_congr; intro v _
                  rw [minCatComp_coeff_lt h g hxy_lt hyz_lt v, ← sumList_mul_left, ← sumList_mul_right]
                  apply sumList_congr; intro g₂ _
                  rw [← sumList_mul_left, ← sumList_mul_right]
                  apply sumList_congr; intro g₃ _
                  rw [R.mul_assoc (f.coeff hwx_lt g₁), R.mul_assoc, ← R.mul_assoc (f.coeff hwx_lt g₁)]
                rw [step1, sumList_swap]
                apply sumList_congr; intro g₂ _
                rw [sumList_swap]
                apply sumList_congr; intro g₃ _
                rw [sumList_mul_left]
              have hR : sumList R (M.genList w y) (fun v =>
                  sumList R (M.genList y z) (fun g₃ =>
                    R.mul (R.mul ((minCatComp M g f).coeff hwy_lt v) (h.coeff hyz_lt g₃))
                      (M.compCoeff v g₃ u))) =
                  sumList R (M.genList w x) (fun g₁ =>
                    sumList R (M.genList x y) (fun g₂ =>
                      sumList R (M.genList y z) (fun g₃ =>
                        R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                          (sumList R (M.genList w y) (fun v =>
                            R.mul (M.compCoeff g₁ g₂ v) (M.compCoeff v g₃ u)))))) := by
                have step1 : sumList R (M.genList w y) (fun v =>
                    sumList R (M.genList y z) (fun g₃ =>
                      R.mul (R.mul ((minCatComp M g f).coeff hwy_lt v) (h.coeff hyz_lt g₃))
                        (M.compCoeff v g₃ u))) =
                    sumList R (M.genList w y) (fun v =>
                      sumList R (M.genList y z) (fun g₃ =>
                        sumList R (M.genList w x) (fun g₁ =>
                          sumList R (M.genList x y) (fun g₂ =>
                            R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                              (R.mul (M.compCoeff g₁ g₂ v) (M.compCoeff v g₃ u)))))) := by
                  apply sumList_congr; intro v _
                  apply sumList_congr; intro g₃ _
                  rw [minCatComp_coeff_lt g f hwx_lt hxy_lt v, ← sumList_mul_right, ← sumList_mul_right]
                  apply sumList_congr; intro g₁ _
                  rw [← sumList_mul_right, ← sumList_mul_right]
                  apply sumList_congr; intro g₂ _
                  rw [R.mul_assoc (R.mul (f.coeff hwx_lt g₁) (g.coeff hxy_lt g₂)),
                    R.mul_comm (M.compCoeff g₁ g₂ v) (h.coeff hyz_lt g₃),
                    ← R.mul_assoc (R.mul (f.coeff hwx_lt g₁) (g.coeff hxy_lt g₂)),
                    R.mul_assoc (R.mul (R.mul (f.coeff hwx_lt g₁) (g.coeff hxy_lt g₂)) (h.coeff hyz_lt g₃)),
                    R.mul_assoc (f.coeff hwx_lt g₁) (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)]
                rw [step1, sumList_swap]
                rw [show sumList R (M.genList y z) (fun g₃ =>
                    sumList R (M.genList w y) (fun v =>
                      sumList R (M.genList w x) (fun g₁ =>
                        sumList R (M.genList x y) (fun g₂ =>
                          R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                            (R.mul (M.compCoeff g₁ g₂ v) (M.compCoeff v g₃ u)))))) =
                  sumList R (M.genList y z) (fun g₃ =>
                    sumList R (M.genList w x) (fun g₁ =>
                      sumList R (M.genList x y) (fun g₂ =>
                        sumList R (M.genList w y) (fun v =>
                          R.mul (R.mul (f.coeff hwx_lt g₁) (R.mul (g.coeff hxy_lt g₂) (h.coeff hyz_lt g₃)))
                            (R.mul (M.compCoeff g₁ g₂ v) (M.compCoeff v g₃ u)))))) by
                  apply sumList_congr; intro g₃ _
                  rw [sumList_swap]
                  apply sumList_congr; intro g₁ _
                  rw [sumList_swap]]
                rw [sumList_swap]
                apply sumList_congr; intro g₁ _
                rw [sumList_swap]
                apply sumList_congr; intro g₂ _
                apply sumList_congr; intro g₃ _
                rw [sumList_mul_left]
              rw [hL, hR]
              apply sumList_congr; intro g₁ _
              apply sumList_congr; intro g₂ _
              apply sumList_congr; intro g₃ _
              rw [M.compCoeff_assoc g₁ g₂ g₃ u]
            · have hLHS0 : (minCatComp M (minCatComp M h g) f).coeff hwz u = R.zero := by
                by_cases hxz : x = z
                · subst hxz
                  rw [minCatComp_coeff_eq_right]
                  by_cases hkm : k + m = 0
                  · rw [dif_pos hkm]
                    change R.mul (if _ : x = y then _ else R.zero) _ = R.zero
                    rw [dif_neg hxy, ring_zero_mul]
                  · rw [dif_neg hkm]
                · by_cases hlt1 : w.val < x.val ∧ x.val < z.val
                  · rw [minCatComp_coeff_lt (minCatComp M h g) f hlt1.1 hlt1.2 u]
                    have hnot2 : ¬ (x.val < y.val ∧ y.val < z.val) :=
                      fun h2 => h3 ⟨hlt1.1, h2.1, h2.2⟩
                    apply sumList_eq_zero_of_all; intro g₁ _
                    apply sumList_eq_zero_of_all; intro g₂ _
                    rw [minCatComp_coeff_zero_of_not_between h g hlt1.2 hxy hyz hnot2 g₂,
                      ring_mul_zero, ring_zero_mul]
                  · exact minCatComp_coeff_zero_of_not_between (minCatComp M h g) f hwz hwx hxz hlt1 u
              have hRHS0 : (minCatComp M h (minCatComp M g f)).coeff hwz u = R.zero := by
                by_cases hwy : w = y
                · subst hwy
                  rw [minCatComp_coeff_eq_left]
                  by_cases hml : m + l = 0
                  · rw [dif_pos hml]
                    change R.mul _ (if _ : w = x then _ else R.zero) = R.zero
                    rw [dif_neg hwx, ring_mul_zero]
                  · rw [dif_neg hml]
                · by_cases hlt1 : w.val < y.val ∧ y.val < z.val
                  · rw [minCatComp_coeff_lt h (minCatComp M g f) hlt1.1 hlt1.2 u]
                    have hnot2 : ¬ (w.val < x.val ∧ x.val < y.val) :=
                      fun h2 => h3 ⟨h2.1, h2.2, hlt1.2⟩
                    apply sumList_eq_zero_of_all; intro g₁ _
                    apply sumList_eq_zero_of_all; intro g₂ _
                    rw [minCatComp_coeff_zero_of_not_between g f hlt1.1 hwx hxy hnot2 g₁,
                      ring_zero_mul, ring_zero_mul]
                  · exact minCatComp_coeff_zero_of_not_between h (minCatComp M g f) hwz hwy hyz hlt1 u
              rw [hLHS0, hRHS0]
  id_comp {x y m} f := by
    apply minCatHom_ext
    · intro hxy hm
      cases hxy
      rw [minCatHom_cast_scalar]
      change (if _ : x = x then if _ : (0 : Int) = 0 then if _ : m = 0 then
        R.mul R.one (f.scalar rfl hm) else R.zero else R.zero else R.zero) = f.scalar rfl hm
      rw [dif_pos rfl, dif_pos rfl, dif_pos hm, R.one_mul]
    · intro hxy u
      rw [minCatHom_cast_coeff, minCatComp_coeff_eq_right, dif_pos rfl]
      exact R.one_mul _
  comp_id {x y m} f := by
    apply minCatHom_ext
    · intro hxy hm
      cases hxy
      rw [minCatHom_cast_scalar]
      change (if _ : x = x then if _ : m = 0 then if _ : (0 : Int) = 0 then
        R.mul (f.scalar rfl hm) R.one else R.zero else R.zero else R.zero) = f.scalar rfl hm
      rw [dif_pos rfl, dif_pos hm, dif_pos rfl, R.mul_one]
    · intro hxy u
      rw [minCatHom_cast_coeff, minCatComp_coeff_eq_left, dif_pos rfl]
      exact R.mul_one _
  comp_add_left {x y z m l} g₁ g₂ f := by
    apply minCatHom_ext
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · subst hxy
        by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul (R.add _ _) _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
                (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_pos hl]; exact R.right_distrib _ _ _
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
                (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_neg hl]; exact (R.zero_add _).symm
        · change (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero) =
            R.add (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
              (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [↓reduceDIte, dif_neg hm]; exact (R.zero_add _).symm
      · change (if _ : x = y then _ else R.zero) = R.add (if _ : x = y then _ else R.zero) (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (R.zero_add _).symm
    · intro hxz u
      by_cases hxy : x = y
      · subst hxy
        change (minCatComp M ((minCatHomCC M x z).add g₁ g₂) f).coeff hxz u =
          R.add ((minCatComp M g₁ f).coeff hxz u) ((minCatComp M g₂ f).coeff hxz u)
        rw [minCatComp_coeff_eq_left, minCatComp_coeff_eq_left, minCatComp_coeff_eq_left]
        by_cases hl : l = 0
        · rw [dif_pos hl, dif_pos hl, dif_pos hl]; exact R.right_distrib _ _ _
        · rw [dif_neg hl, dif_neg hl, dif_neg hl, R.zero_add]
      · by_cases hyz : y = z
        · subst hyz
          change (minCatComp M ((minCatHomCC M y y).add g₁ g₂) f).coeff hxz u =
            R.add ((minCatComp M g₁ f).coeff hxz u) ((minCatComp M g₂ f).coeff hxz u)
          rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
          by_cases hm : m = 0
          · rw [dif_pos hm, dif_pos hm, dif_pos hm]; exact R.right_distrib _ _ _
          · rw [dif_neg hm, dif_neg hm, dif_neg hm, R.zero_add]
        · by_cases hlt : x.val < y.val ∧ y.val < z.val
          · change (minCatComp M ((minCatHomCC M y z).add g₁ g₂) f).coeff hxz u =
              R.add ((minCatComp M g₁ f).coeff hxz u) ((minCatComp M g₂ f).coeff hxz u)
            rw [minCatComp_coeff_lt _ f hlt.1 hlt.2 u, minCatComp_coeff_lt g₁ f hlt.1 hlt.2 u,
              minCatComp_coeff_lt g₂ f hlt.1 hlt.2 u, ← sumList_add]
            apply sumList_congr; intro a _
            rw [← sumList_add]
            apply sumList_congr; intro b _
            change R.mul (R.mul (f.coeff hlt.1 a) (R.add (g₁.coeff hlt.2 b) (g₂.coeff hlt.2 b))) _ = _
            rw [R.left_distrib, R.right_distrib]
          · change (minCatComp M ((minCatHomCC M y z).add g₁ g₂) f).coeff hxz u =
              R.add ((minCatComp M g₁ f).coeff hxz u) ((minCatComp M g₂ f).coeff hxz u)
            rw [minCatComp_coeff_zero_of_not_between _ f hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g₁ f hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g₂ f hxz hxy hyz hlt u, R.zero_add]
  comp_add_right {x y z m l} g f₁ f₂ := by
    apply minCatHom_ext
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · subst hxy
        by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ (R.add _ _) else R.zero else R.zero else R.zero) =
              R.add (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
                (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_pos hl]; exact R.left_distrib _ _ _
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.add (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
                (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_neg hl]; exact (R.zero_add _).symm
        · change (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero) =
            R.add (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
              (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [↓reduceDIte, dif_neg hm]; exact (R.zero_add _).symm
      · change (if _ : x = y then _ else R.zero) = R.add (if _ : x = y then _ else R.zero) (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (R.zero_add _).symm
    · intro hxz u
      by_cases hxy : x = y
      · subst hxy
        change (minCatComp M g ((minCatHomCC M x x).add f₁ f₂)).coeff hxz u =
          R.add ((minCatComp M g f₁).coeff hxz u) ((minCatComp M g f₂).coeff hxz u)
        rw [minCatComp_coeff_eq_left, minCatComp_coeff_eq_left, minCatComp_coeff_eq_left]
        by_cases hl : l = 0
        · rw [dif_pos hl, dif_pos hl, dif_pos hl]; exact R.left_distrib _ _ _
        · rw [dif_neg hl, dif_neg hl, dif_neg hl, R.zero_add]
      · by_cases hyz : y = z
        · subst hyz
          change (minCatComp M g ((minCatHomCC M x y).add f₁ f₂)).coeff hxz u =
            R.add ((minCatComp M g f₁).coeff hxz u) ((minCatComp M g f₂).coeff hxz u)
          rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
          by_cases hm : m = 0
          · rw [dif_pos hm, dif_pos hm, dif_pos hm]; exact R.left_distrib _ _ _
          · rw [dif_neg hm, dif_neg hm, dif_neg hm, R.zero_add]
        · by_cases hlt : x.val < y.val ∧ y.val < z.val
          · change (minCatComp M g ((minCatHomCC M x y).add f₁ f₂)).coeff hxz u =
              R.add ((minCatComp M g f₁).coeff hxz u) ((minCatComp M g f₂).coeff hxz u)
            rw [minCatComp_coeff_lt g _ hlt.1 hlt.2 u, minCatComp_coeff_lt g f₁ hlt.1 hlt.2 u,
              minCatComp_coeff_lt g f₂ hlt.1 hlt.2 u, ← sumList_add]
            apply sumList_congr; intro a _
            rw [← sumList_add]
            apply sumList_congr; intro b _
            change R.mul (R.mul (R.add (f₁.coeff hlt.1 a) (f₂.coeff hlt.1 a)) (g.coeff hlt.2 b)) _ = _
            rw [R.right_distrib, R.right_distrib]
          · change (minCatComp M g ((minCatHomCC M x y).add f₁ f₂)).coeff hxz u =
              R.add ((minCatComp M g f₁).coeff hxz u) ((minCatComp M g f₂).coeff hxz u)
            rw [minCatComp_coeff_zero_of_not_between g _ hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g f₁ hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g f₂ hxz hxy hyz hlt u, R.zero_add]
  comp_smul_left {x y z m l} r g f := by
    apply minCatHom_ext
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · subst hxy
        by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul (R.mul r _) _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_pos hl]; exact R.mul_assoc _ _ _
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_neg hl]; exact (ring_mul_zero R r).symm
        · change (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero) =
            R.mul r (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [↓reduceDIte, dif_neg hm]; exact (ring_mul_zero R r).symm
      · change (if _ : x = y then _ else R.zero) = R.mul r (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (ring_mul_zero R r).symm
    · intro hxz u
      by_cases hxy : x = y
      · subst hxy
        change (minCatComp M ((minCatHomCC M x z).smul r g) f).coeff hxz u =
          R.mul r ((minCatComp M g f).coeff hxz u)
        rw [minCatComp_coeff_eq_left, minCatComp_coeff_eq_left]
        by_cases hl : l = 0
        · rw [dif_pos hl, dif_pos hl]; exact R.mul_assoc _ _ _
        · rw [dif_neg hl, dif_neg hl, ring_mul_zero]
      · by_cases hyz : y = z
        · subst hyz
          change (minCatComp M ((minCatHomCC M y y).smul r g) f).coeff hxz u =
            R.mul r ((minCatComp M g f).coeff hxz u)
          rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
          by_cases hm : m = 0
          · rw [dif_pos hm, dif_pos hm]; exact R.mul_assoc _ _ _
          · rw [dif_neg hm, dif_neg hm, ring_mul_zero]
        · by_cases hlt : x.val < y.val ∧ y.val < z.val
          · change (minCatComp M ((minCatHomCC M y z).smul r g) f).coeff hxz u =
              R.mul r ((minCatComp M g f).coeff hxz u)
            rw [minCatComp_coeff_lt _ f hlt.1 hlt.2 u, minCatComp_coeff_lt g f hlt.1 hlt.2 u, ← sumList_mul_left]
            apply sumList_congr; intro a _
            rw [← sumList_mul_left]
            apply sumList_congr; intro b _
            change R.mul (R.mul (f.coeff hlt.1 a) (R.mul r (g.coeff hlt.2 b))) _ = _
            rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (f.coeff hlt.1 a) r, R.mul_assoc r (f.coeff hlt.1 a)]
          · change (minCatComp M ((minCatHomCC M y z).smul r g) f).coeff hxz u =
              R.mul r ((minCatComp M g f).coeff hxz u)
            rw [minCatComp_coeff_zero_of_not_between _ f hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g f hxz hxy hyz hlt u, ring_mul_zero]
  comp_smul_right {x y z m l} r g f := by
    apply minCatHom_ext
    · intro hxz _
      cases hxz
      by_cases hxy : x = y
      · subst hxy
        by_cases hm : m = 0
        · by_cases hl : l = 0
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ (R.mul r _) else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = x then if _ : m = 0 then if _ : l = 0 then R.mul _ _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_pos hl]
            rw [← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]
          · change (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero) =
              R.mul r (if _ : x = x then if _ : m = 0 then if _ : l = 0 then _ else R.zero else R.zero else R.zero)
            simp only [↓reduceDIte, dif_pos hm, dif_neg hl]; exact (ring_mul_zero R r).symm
        · change (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero) =
            R.mul r (if _ : x = x then if _ : m = 0 then _ else R.zero else R.zero)
          simp only [↓reduceDIte, dif_neg hm]; exact (ring_mul_zero R r).symm
      · change (if _ : x = y then _ else R.zero) = R.mul r (if _ : x = y then _ else R.zero)
        simp only [dif_neg hxy]; exact (ring_mul_zero R r).symm
    · intro hxz u
      by_cases hxy : x = y
      · subst hxy
        change (minCatComp M g ((minCatHomCC M x x).smul r f)).coeff hxz u =
          R.mul r ((minCatComp M g f).coeff hxz u)
        rw [minCatComp_coeff_eq_left, minCatComp_coeff_eq_left]
        by_cases hl : l = 0
        · rw [dif_pos hl, dif_pos hl, ← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]
        · rw [dif_neg hl, dif_neg hl, ring_mul_zero]
      · by_cases hyz : y = z
        · subst hyz
          change (minCatComp M g ((minCatHomCC M x y).smul r f)).coeff hxz u =
            R.mul r ((minCatComp M g f).coeff hxz u)
          rw [minCatComp_coeff_eq_right, minCatComp_coeff_eq_right]
          by_cases hm : m = 0
          · rw [dif_pos hm, dif_pos hm, ← R.mul_assoc, R.mul_comm _ r, R.mul_assoc]
          · rw [dif_neg hm, dif_neg hm, ring_mul_zero]
        · by_cases hlt : x.val < y.val ∧ y.val < z.val
          · change (minCatComp M g ((minCatHomCC M x y).smul r f)).coeff hxz u =
              R.mul r ((minCatComp M g f).coeff hxz u)
            rw [minCatComp_coeff_lt g _ hlt.1 hlt.2 u, minCatComp_coeff_lt g f hlt.1 hlt.2 u, ← sumList_mul_left]
            apply sumList_congr; intro a _
            rw [← sumList_mul_left]
            apply sumList_congr; intro b _
            change R.mul (R.mul (R.mul r (f.coeff hlt.1 a)) (g.coeff hlt.2 b)) _ = _
            rw [R.mul_assoc r (f.coeff hlt.1 a), R.mul_assoc r]
          · change (minCatComp M g ((minCatHomCC M x y).smul r f)).coeff hxz u =
              R.mul r ((minCatComp M g f).coeff hxz u)
            rw [minCatComp_coeff_zero_of_not_between g _ hxz hxy hyz hlt u,
              minCatComp_coeff_zero_of_not_between g f hxz hxy hyz hlt u, ring_mul_zero]
  leibniz {x y z m l} g f := by
    apply minCatHom_ext
    · intro hxz hml
      dsimp only [minCatHomCC]
      rw [minCatHom_cast_scalar, minCatHom_cast_scalar]
      have h1 : (minCatComp M ((minCatHomCC M y z).zero (m + 1)) f).scalar hxz (by rw [Int.add_right_comm]; exact hml) = R.zero := by
        unfold minCatComp; dsimp only
        split
        · split
          · split
            · exact ring_zero_mul R _
            · rfl
          · rfl
        · rfl
      have h2 : (minCatComp M g ((minCatHomCC M x y).zero (l + 1))).scalar hxz (by rw [← Int.add_assoc]; exact hml) = R.zero := by
        unfold minCatComp; dsimp only
        split
        · split
          · split
            · exact ring_mul_zero R _
            · rfl
          · rfl
        · rfl
      change R.zero = R.add _ (R.mul (signUnit R m) _)
      rw [h1, h2, ring_mul_zero, R.zero_add]
    · intro hxz u
      dsimp only [minCatHomCC]
      rw [minCatHom_cast_coeff, minCatHom_cast_coeff]
      have h1 : (minCatComp M ((minCatHomCC M y z).zero (m + 1)) f).coeff hxz u = R.zero := by
        unfold minCatComp; dsimp only
        split
        · split
          · exact ring_zero_mul R _
          · rfl
        · split
          · split
            · exact ring_zero_mul R _
            · rfl
          · split
            · apply sumList_eq_zero_of_all; intro a _
              apply sumList_eq_zero_of_all; intro b _
              rw [ring_mul_zero, ring_zero_mul]
            · rfl
      have h2 : (minCatComp M g ((minCatHomCC M x y).zero (l + 1))).coeff hxz u = R.zero := by
        unfold minCatComp; dsimp only
        split
        · split
          · exact ring_mul_zero R _
          · rfl
        · split
          · split
            · exact ring_mul_zero R _
            · rfl
          · split
            · apply sumList_eq_zero_of_all; intro a _
              apply sumList_eq_zero_of_all; intro b _
              rw [ring_zero_mul, ring_zero_mul]
            · rfl
      change R.zero = R.add _ (R.mul (signUnit R m) _)
      rw [h1, h2, ring_mul_zero, R.zero_add]

private theorem minCatDG_strictlyDirected {R : CommRingData} {n : Nat}
    (M : DirectedMinCat R n) : IsStrictlyDirected (minCatDG M) rfl := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij k f
    apply minCatHom_ext
    · intro heq _; exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt hij).symm
    · intro hlt _; exact absurd hlt (Nat.lt_asymm hij)
  · intro i k hk f
    apply minCatHom_ext
    · intro _ hk0; exact absurd hk0 hk
    · intro hlt _; exact absurd hlt (Nat.lt_irrefl i.val)
  · intro i
    refine ⟨?_, ?_⟩
    · intro r s hrs
      have h := congrArg (fun a => a.scalar rfl rfl) hrs
      change R.mul r R.one = R.mul s R.one at h
      rw [R.mul_one, R.mul_one] at h
      exact h
    · intro b
      refine ⟨b.scalar rfl rfl, ?_⟩
      apply minCatHom_ext
      · intro _ _; change R.mul (b.scalar rfl rfl) R.one = b.scalar rfl rfl; exact R.mul_one _
      · intro hlt _; exact absurd hlt (Nat.lt_irrefl i.val)

private theorem minCatDG_isMinimalRealization {R : CommRingData} {n : Nat}
    (M : DirectedMinCat R n) :
    IsMinimalRealization M (minCatDG M) rfl (fun _ _ _ => rfl) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro i k j hik hkj g₁ g₂ h
  change (minCatComp M _ _).coeff (Nat.lt_trans hik hkj) h = M.compCoeff g₁ g₂ h
  rw [minCatComp_coeff_lt _ _ hik hkj h]
  rw [sumList_eq_of_mem_nodup R (M.nodup_genList i k) (M.mem_genList g₁)]
  · rw [sumList_eq_of_mem_nodup R (M.nodup_genList k j) (M.mem_genList g₂)]
    · dsimp only
      cases h1 : M.genDecEq i k g₁ g₁ with
      | isFalse hn => exact absurd rfl hn
      | isTrue _ =>
        cases h2 : M.genDecEq k j g₂ g₂ with
        | isFalse hn => exact absurd rfl hn
        | isTrue _ =>
          change R.mul (R.mul R.one R.one) (M.compCoeff g₁ g₂ h) = M.compCoeff g₁ g₂ h
          rw [R.one_mul, R.one_mul]
    · intro u _ hne
      dsimp only
      cases M.genDecEq k j u g₂ with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => change R.mul (R.mul _ R.zero) _ = R.zero; rw [ring_mul_zero, ring_zero_mul]
  · intro u _ hne
    apply sumList_eq_zero_of_all; intro v _
    dsimp only
    cases M.genDecEq i k u g₁ with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => change R.mul (R.mul R.zero _) _ = R.zero; rw [ring_zero_mul, ring_zero_mul]

/-! ## Section 6: Finite Enumeration of `BarCell` and `CellPath`, Concatenation & Linear Operators -/

private theorem barCell_lt {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → (c : BarCell M i j) → i.val < j.val
  | _, _, .single hij _ => hij
  | _, _, .cons hik _ rest => Nat.lt_trans hik (barCell_lt rest)

private theorem cellPath_le {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → (p : CellPath M i j) → i.val ≤ j.val
  | _, _, .nil _ => Nat.le_refl _
  | _, _, .cons c rest => Nat.le_trans (Nat.le_of_lt (barCell_lt c)) (cellPath_le rest)

private def cellPathAppend {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i k j : Fin n} → CellPath M i k → CellPath M k j → CellPath M i j
  | _, _, _, .nil _, q => q
  | _, _, _, .cons c rest, q => .cons c (cellPathAppend rest q)

private theorem cellPathAppend_nil {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} (p : CellPath M i j) : cellPathAppend p (.nil j) = p := by
  induction p with
  | nil _ => rfl
  | cons c rest ih => exact congrArg (CellPath.cons c) ih

private theorem cellPathAppend_assoc {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i k l j : Fin n} (p : CellPath M i k) (q : CellPath M k l) (r : CellPath M l j) :
    cellPathAppend (cellPathAppend p q) r = cellPathAppend p (cellPathAppend q r) := by
  induction p with
  | nil _ => rfl
  | cons c rest ih => exact congrArg (CellPath.cons c) (ih q)

private theorem cellPath_deg_append {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i k j : Fin n} (p : CellPath M i k) (q : CellPath M k j) :
    (cellPathAppend p q).deg = p.deg + q.deg := by
  induction p with
  | nil _ => exact (Int.zero_add q.deg).symm
  | cons c rest ih =>
    change c.deg + (cellPathAppend rest q).deg = (c.deg + rest.deg) + q.deg
    rw [ih, Int.add_assoc]

private def cellPathLen {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → CellPath M i j → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + cellPathLen rest

private theorem cellPathLen_le_span {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → (p : CellPath M i j) → cellPathLen p ≤ j.val - i.val
  | _, _, .nil _ => Nat.zero_le _
  | i, j, .cons (k := k) c rest => by
    have hik : i.val < k.val := barCell_lt c
    have hkj : k.val ≤ j.val := cellPath_le rest
    have ih : cellPathLen rest ≤ j.val - k.val := cellPathLen_le_span rest
    have h1 : 1 + (j.val - k.val) ≤ j.val - i.val := by
      have hsub : j.val - k.val + k.val = j.val := Nat.sub_add_cancel hkj
      have hsub2 : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hik) hkj)
      have hle : (1 + (j.val - k.val)) + i.val ≤ (j.val - i.val) + i.val := by
        rw [hsub2, Nat.add_comm 1 (j.val - k.val), Nat.add_assoc, Nat.add_comm 1 i.val]
        have hki : i.val + 1 ≤ k.val := hik
        exact Nat.le_trans (Nat.add_le_add_left hki (j.val - k.val)) (Nat.le_of_eq hsub)
      exact Nat.le_of_add_le_add_right hle
    exact Nat.le_trans (Nat.add_le_add_left ih 1) h1

private def allBarCellsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    (fuel : Nat) → (i j : Fin n) → List (BarCell M i j)
  | 0, _, _ => []
  | fuel + 1, i, j =>
    (if h : i.val < j.val then (M.genList i j).map (BarCell.single h) else []) ++
    (allFin n).flatMap (fun k =>
      if hik : i.val < k.val then
        (M.genList i k).flatMap (fun g =>
          (allBarCellsAux M fuel k j).map (BarCell.cons hik g))
      else [])

private theorem mem_allBarCellsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {fuel : Nat} {i j : Fin n} (c : BarCell M i j), j.val - i.val ≤ fuel →
      c ∈ allBarCellsAux M fuel i j
  | 0, i, j, c, hle => by
    have hlt : i.val < j.val := barCell_lt c
    have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
    exact absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
  | fuel + 1, i, j, .single hij g, _ => by
    apply List.mem_append_left
    rw [dif_pos hij]
    exact List.mem_map.mpr ⟨g, M.mem_genList g, rfl⟩
  | fuel + 1, i, j, .cons (k := k) hik g rest, hle => by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨k, mem_allFin k, ?_⟩
    rw [dif_pos hik]
    apply List.mem_flatMap.mpr
    refine ⟨g, M.mem_genList g, ?_⟩
    apply List.mem_map.mpr
    have hkj : k.val < j.val := barCell_lt rest
    have hsub : j.val - k.val < j.val - i.val := by
      have h1 : j.val - k.val + k.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt hkj)
      have h2 : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_trans hik hkj))
      have h3 : (j.val - k.val) + i.val < (j.val - i.val) + i.val := by
        rw [h2]
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hik (j.val - k.val)) h1
      exact Nat.lt_of_add_lt_add_right h3
    have hle' : j.val - k.val ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub hle)
    exact ⟨rest, mem_allBarCellsAux M rest hle', rfl⟩

private theorem nodup_allBarCellsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ (fuel : Nat) (i j : Fin n), (allBarCellsAux M fuel i j).Nodup
  | 0, _, _ => List.Pairwise.nil
  | fuel + 1, i, j => by
    unfold allBarCellsAux
    apply nodup_append_disj
    · by_cases h : i.val < j.val
      · rw [dif_pos h]
        exact nodup_map_inj (fun a b heq => by cases heq; rfl) (M.nodup_genList i j)
      · rw [dif_neg h]; exact List.Pairwise.nil
    · apply nodup_flatMap_disj (nodup_allFin n)
      · intro k _
        by_cases hik : i.val < k.val
        · rw [dif_pos hik]
          apply nodup_flatMap_disj (M.nodup_genList i k)
          · intro g _
            exact nodup_map_inj (fun a b heq => by cases heq; rfl) (nodup_allBarCellsAux M fuel k j)
          · intro g₁ g₂ _ _ hne y hy1 hy2
            rcases List.mem_map.mp hy1 with ⟨r₁, _, hr1⟩
            rcases List.mem_map.mp hy2 with ⟨r₂, _, hr2⟩
            have heq := hr1.trans hr2.symm
            cases heq
            exact hne rfl
        · rw [dif_neg hik]; exact List.Pairwise.nil
      · intro k₁ k₂ _ _ hne y hy1 hy2
        by_cases h1 : i.val < k₁.val
        · rw [dif_pos h1] at hy1
          by_cases h2 : i.val < k₂.val
          · rw [dif_pos h2] at hy2
            rcases List.mem_flatMap.mp hy1 with ⟨g₁, _, hg1⟩
            rcases List.mem_flatMap.mp hy2 with ⟨g₂, _, hg2⟩
            rcases List.mem_map.mp hg1 with ⟨r₁, _, hr1⟩
            rcases List.mem_map.mp hg2 with ⟨r₂, _, hr2⟩
            have heq := hr1.trans hr2.symm
            cases heq
            exact hne rfl
          · rw [dif_neg h2] at hy2; cases hy2
        · rw [dif_neg h1] at hy1; cases hy1
    · intro y hy1 hy2
      by_cases h : i.val < j.val
      · rw [dif_pos h] at hy1
        rcases List.mem_map.mp hy1 with ⟨g, _, hg⟩
        rcases List.mem_flatMap.mp hy2 with ⟨k, _, hk⟩
        by_cases hik : i.val < k.val
        · rw [dif_pos hik] at hk
          rcases List.mem_flatMap.mp hk with ⟨g', _, hg'⟩
          rcases List.mem_map.mp hg' with ⟨r', _, hr'⟩
          have heq := hg.trans hr'.symm
          cases heq
        · rw [dif_neg hik] at hk; cases hk
      · rw [dif_neg h] at hy1; cases hy1

private def allBarCells {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : List (BarCell M i j) :=
  allBarCellsAux M (j.val - i.val) i j

private theorem mem_allBarCells {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) : c ∈ allBarCells M i j :=
  mem_allBarCellsAux M c (Nat.le_refl _)

private theorem nodup_allBarCells {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : (allBarCells M i j).Nodup :=
  nodup_allBarCellsAux M (j.val - i.val) i j

private def allCellPathsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    (fuel : Nat) → (i j : Fin n) → List (CellPath M i j)
  | 0, i, j =>
    if h : i = j then [@Eq.ndrec (Fin n) i (fun x => CellPath M i x) (CellPath.nil i) j h] else []
  | fuel + 1, i, j =>
    (if h : i = j then [@Eq.ndrec (Fin n) i (fun x => CellPath M i x) (CellPath.nil i) j h] else []) ++
    (allFin n).flatMap (fun k =>
      (allBarCells M i k).flatMap (fun c =>
        (allCellPathsAux M fuel k j).map (CellPath.cons c)))

private theorem mem_allCellPathsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {fuel : Nat} {i j : Fin n} (p : CellPath M i j), j.val - i.val ≤ fuel →
      p ∈ allCellPathsAux M fuel i j
  | 0, i, _, .nil _, _ => by
    unfold allCellPathsAux
    rw [dif_pos rfl]
    exact List.Mem.head _
  | 0, i, j, .cons c rest, hle => by
    have hlt : i.val < j.val := Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le rest)
    have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
    exact absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
  | fuel + 1, i, _, .nil _, _ => by
    apply List.mem_append_left
    rw [dif_pos rfl]
    exact List.Mem.head _
  | fuel + 1, i, j, .cons (k := k) c rest, hle => by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨k, mem_allFin k, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨c, mem_allBarCells M c, ?_⟩
    apply List.mem_map.mpr
    have hik : i.val < k.val := barCell_lt c
    have hkj : k.val ≤ j.val := cellPath_le rest
    have hsub : j.val - k.val < j.val - i.val := by
      have h1 : j.val - k.val + k.val = j.val := Nat.sub_add_cancel hkj
      have h2 : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hik) hkj)
      have h3 : (j.val - k.val) + i.val < (j.val - i.val) + i.val := by
        rw [h2]
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hik (j.val - k.val)) h1
      exact Nat.lt_of_add_lt_add_right h3
    have hle' : j.val - k.val ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsub hle)
    exact ⟨rest, mem_allCellPathsAux M rest hle', rfl⟩

private theorem nodup_allCellPathsAux {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ (fuel : Nat) (i j : Fin n), (allCellPathsAux M fuel i j).Nodup
  | 0, i, j => by
    unfold allCellPathsAux
    split
    · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
    · exact List.Pairwise.nil
  | fuel + 1, i, j => by
    unfold allCellPathsAux
    apply nodup_append_disj
    · split
      · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
      · exact List.Pairwise.nil
    · apply nodup_flatMap_disj (nodup_allFin n)
      · intro k _
        apply nodup_flatMap_disj (nodup_allBarCells M i k)
        · intro c _
          exact nodup_map_inj (fun a b heq => by cases heq; rfl) (nodup_allCellPathsAux M fuel k j)
        · intro c₁ c₂ _ _ hne y hy1 hy2
          rcases List.mem_map.mp hy1 with ⟨r₁, _, hr1⟩
          rcases List.mem_map.mp hy2 with ⟨r₂, _, hr2⟩
          have heq := hr1.trans hr2.symm
          cases heq
          exact hne rfl
      · intro k₁ k₂ _ _ hne y hy1 hy2
        rcases List.mem_flatMap.mp hy1 with ⟨c₁, _, hc1⟩
        rcases List.mem_flatMap.mp hy2 with ⟨c₂, _, hc2⟩
        rcases List.mem_map.mp hc1 with ⟨r₁, _, hr1⟩
        rcases List.mem_map.mp hc2 with ⟨r₂, _, hr2⟩
        have heq := hr1.trans hr2.symm
        cases heq
        exact hne rfl
    · intro y hy1 hy2
      by_cases hij : i = j
      · subst hij
        rw [dif_pos rfl] at hy1
        cases hy1 with
        | head =>
          rcases List.mem_flatMap.mp hy2 with ⟨k, _, hk⟩
          rcases List.mem_flatMap.mp hk with ⟨c, _, hc⟩
          rcases List.mem_map.mp hc with ⟨r, _, hr⟩
          cases hr
        | tail _ h => cases h
      · rw [dif_neg hij] at hy1; cases hy1

private def allCellPaths {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : List (CellPath M i j) :=
  allCellPathsAux M (j.val - i.val) i j

private theorem mem_allCellPaths {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p : CellPath M i j) : p ∈ allCellPaths M i j :=
  mem_allCellPathsAux M p (Nat.le_refl _)

private theorem nodup_allCellPaths {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : (allCellPaths M i j).Nodup :=
  nodup_allCellPathsAux M (j.val - i.val) i j

/-! ### Linear Combinations of `CellPath`s & `extLin` -/

private def basisPath {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p : CellPath M i j) : CellPath M i j → R.Carrier :=
  fun q => match decEqCellPath M q p with | isTrue _ => R.one | isFalse _ => R.zero

private def extLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → (CellPath M i j → R.Carrier))
    (f : CellPath M i j → R.Carrier) : CellPath M i j → R.Carrier :=
  fun q => sumList R (allCellPaths M i j) (fun p => R.mul (f p) (F p q))

private theorem extLin_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → (CellPath M i j → R.Carrier))
    (p q : CellPath M i j) :
    extLin M F (basisPath M p) q = F p q := by
  unfold extLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M p)]
  · unfold basisPath
    cases decEqCellPath M p p with
    | isTrue _ => rw [R.one_mul]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y p with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem extLin_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → (CellPath M i j → R.Carrier)) (q : CellPath M i j) :
    extLin M F (fun _ => R.zero) q = R.zero := by
  unfold extLin
  apply sumList_eq_zero_of_all; intro p _; exact ring_zero_mul R _

private theorem extLin_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → (CellPath M i j → R.Carrier))
    (f g : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M F (fun p => R.add (f p) (g p)) q = R.add (extLin M F f q) (extLin M F g q) := by
  unfold extLin
  rw [← sumList_add]
  apply sumList_congr; intro p _; exact R.right_distrib _ _ _

private theorem extLin_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → (CellPath M i j → R.Carrier))
    (r : R.Carrier) (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M F (fun p => R.mul r (f p)) q = R.mul r (extLin M F f q) := by
  unfold extLin
  rw [← sumList_mul_left]
  apply sumList_congr; intro p _; exact R.mul_assoc _ _ _

private theorem extLin_comp {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (G F : CellPath M i j → (CellPath M i j → R.Carrier))
    (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M G (extLin M F f) q = extLin M (fun p => extLin M G (F p)) f q := by
  unfold extLin
  have h1 : sumList R (allCellPaths M i j)
      (fun r => R.mul (sumList R (allCellPaths M i j) (fun p => R.mul (f p) (F p r))) (G r q)) =
      sumList R (allCellPaths M i j)
      (fun r => sumList R (allCellPaths M i j) (fun p => R.mul (f p) (R.mul (F p r) (G r q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p _
  rw [sumList_mul_left]

private theorem extLin_id {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M (basisPath M) f q = f q := by
  unfold extLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M q)]
  · unfold basisPath
    cases decEqCellPath M q q with
    | isTrue _ => exact R.mul_one _
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M q y with
    | isTrue heq => exact absurd heq.symm hne
    | isFalse _ => exact ring_mul_zero R _

/-! ## Section 7: Finite Cell Bar-Cobar DG Category `barCobarDG` -/

private abbrev linZero {R : CommRingData} {α : Type} : α → R.Carrier :=
  fun _ => R.zero

private abbrev linAdd {R : CommRingData} {α : Type} (f g : α → R.Carrier) : α → R.Carrier :=
  fun x => R.add (f x) (g x)

private abbrev linSmul {R : CommRingData} {α : Type} (r : R.Carrier) (f : α → R.Carrier) : α → R.Carrier :=
  fun x => R.mul r (f x)

private def appendLeftLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (f : CellPath M k j → R.Carrier) :
    CellPath M i j → R.Carrier :=
  fun q => sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) q))

private def appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k j) :
    CellPath M i j → R.Carrier :=
  fun q => sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) q))

private def prependGenBasis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k) :
    CellPath M k j → (CellPath M i j → R.Carrier)
  | .nil _ => linZero
  | .cons c rest => basisPath M (.cons (.cons hik g c) rest)

private def prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k) (f : CellPath M k j → R.Carrier) :
    CellPath M i j → R.Carrier :=
  fun q => sumList R (allCellPaths M k j) (fun p => R.mul (f p) (prependGenBasis M hik g p q))

private theorem appendRightLin_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (p₂ : CellPath M k j) (q : CellPath M i j) :
    appendRightLin M (basisPath M p₁) p₂ q = basisPath M (cellPathAppend p₁ p₂) q := by
  unfold appendRightLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i k) (mem_allCellPaths M p₁)]
  · unfold basisPath
    cases decEqCellPath M p₁ p₁ with
    | isTrue _ => rw [R.one_mul]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y p₁ with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem appendLeftLin_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (q : CellPath M i j) :
    appendLeftLin M p₁ linZero q = R.zero := by
  unfold appendLeftLin linZero
  apply sumList_eq_zero_of_all; intro p₂ _; exact ring_zero_mul R _

private theorem appendLeftLin_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (f g : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    appendLeftLin M p₁ (linAdd f g) q = R.add (appendLeftLin M p₁ f q) (appendLeftLin M p₁ g q) := by
  unfold appendLeftLin linAdd
  rw [← sumList_add]
  apply sumList_congr; intro p₂ _; exact R.right_distrib _ _ _

private theorem appendLeftLin_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (r : R.Carrier) (f : CellPath M k j → R.Carrier)
    (q : CellPath M i j) :
    appendLeftLin M p₁ (linSmul r f) q = R.mul r (appendLeftLin M p₁ f q) := by
  unfold appendLeftLin linSmul
  rw [← sumList_mul_left]
  apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _

private theorem appendRightLin_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₂ : CellPath M k j) (q : CellPath M i j) :
    appendRightLin M linZero p₂ q = R.zero := by
  unfold appendRightLin linZero
  apply sumList_eq_zero_of_all; intro p₁ _; exact ring_zero_mul R _

private theorem appendRightLin_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (f g : CellPath M i k → R.Carrier) (p₂ : CellPath M k j) (q : CellPath M i j) :
    appendRightLin M (linAdd f g) p₂ q = R.add (appendRightLin M f p₂ q) (appendRightLin M g p₂ q) := by
  unfold appendRightLin linAdd
  rw [← sumList_add]
  apply sumList_congr; intro p₁ _; exact R.right_distrib _ _ _

private theorem appendRightLin_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (r : R.Carrier) (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k j)
    (q : CellPath M i j) :
    appendRightLin M (linSmul r f) p₂ q = R.mul r (appendRightLin M f p₂ q) := by
  unfold appendRightLin linSmul
  rw [← sumList_mul_left]
  apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _

private theorem prependGenLin_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k) (q : CellPath M i j) :
    prependGenLin M hik g linZero q = R.zero := by
  unfold prependGenLin
  apply sumList_eq_zero_of_all; intro p _; exact ring_zero_mul R _

private theorem prependGenLin_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (f₁ f₂ : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    prependGenLin M hik g (linAdd f₁ f₂) q =
      R.add (prependGenLin M hik g f₁ q) (prependGenLin M hik g f₂ q) := by
  unfold prependGenLin
  rw [← sumList_add]
  apply sumList_congr; intro p _; exact R.right_distrib _ _ _

private theorem prependGenLin_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k) (r : R.Carrier)
    (f : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    prependGenLin M hik g (linSmul r f) q = R.mul r (prependGenLin M hik g f q) := by
  unfold prependGenLin
  rw [← sumList_mul_left]
  apply sumList_congr; intro p _; exact R.mul_assoc _ _ _

private theorem appendLeftLin_nil {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    appendLeftLin M (.nil i) f q = f q :=
  extLin_id M f q

private theorem appendRightLin_nil {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    appendRightLin M f (.nil j) q = f q := by
  unfold appendRightLin
  have h1 : sumList R (allCellPaths M i j)
      (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ (.nil j)) q)) =
      sumList R (allCellPaths M i j) (fun p₁ => R.mul (f p₁) (basisPath M p₁ q)) := by
    apply sumList_congr; intro p₁ _; rw [cellPathAppend_nil]
  rw [h1]
  exact extLin_id M f q

private theorem appendLeftLin_appendLeftLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (p₁ : CellPath M i k) (p₂ : CellPath M k l)
    (f : CellPath M l j → R.Carrier) (q : CellPath M i j) :
    appendLeftLin M p₁ (appendLeftLin M p₂ f) q =
      appendLeftLin M (cellPathAppend p₁ p₂) f q := by
  unfold appendLeftLin
  have h1 : sumList R (allCellPaths M k j)
      (fun r => R.mul (sumList R (allCellPaths M l j) (fun p₃ => R.mul (f p₃) (basisPath M (cellPathAppend p₂ p₃) r)))
        (basisPath M (cellPathAppend p₁ r) q)) =
      sumList R (allCellPaths M k j)
      (fun r => sumList R (allCellPaths M l j) (fun p₃ =>
        R.mul (f p₃) (R.mul (basisPath M (cellPathAppend p₂ p₃) r) (basisPath M (cellPathAppend p₁ r) q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p₃ _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p₃ _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M k j) (mem_allCellPaths M (cellPathAppend p₂ p₃))]
  · unfold basisPath
    cases decEqCellPath M (cellPathAppend p₂ p₃) (cellPathAppend p₂ p₃) with
    | isTrue _ => rw [R.one_mul, cellPathAppend_assoc]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (cellPathAppend p₂ p₃) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem appendRightLin_appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k l)
    (p₃ : CellPath M l j) (q : CellPath M i j) :
    appendRightLin M (appendRightLin M f p₂) p₃ q =
      appendRightLin M f (cellPathAppend p₂ p₃) q := by
  unfold appendRightLin
  have h1 : sumList R (allCellPaths M i l)
      (fun r => R.mul (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) r)))
        (basisPath M (cellPathAppend r p₃) q)) =
      sumList R (allCellPaths M i l)
      (fun r => sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (R.mul (basisPath M (cellPathAppend p₁ p₂) r) (basisPath M (cellPathAppend r p₃) q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p₁ _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i l) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
  · unfold basisPath
    cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
    | isTrue _ => rw [R.one_mul, cellPathAppend_assoc]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (cellPathAppend p₁ p₂) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem appendLeftLin_appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (p₁ : CellPath M i k) (f : CellPath M k l → R.Carrier)
    (p₃ : CellPath M l j) (q : CellPath M i j) :
    appendLeftLin M p₁ (appendRightLin M f p₃) q =
      appendRightLin M (appendLeftLin M p₁ f) p₃ q := by
  unfold appendLeftLin appendRightLin
  have hL : sumList R (allCellPaths M k j)
      (fun r => R.mul (sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₂ p₃) r)))
        (basisPath M (cellPathAppend p₁ r) q)) =
      sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ (cellPathAppend p₂ p₃)) q)) := by
    have step1 : sumList R (allCellPaths M k j)
        (fun r => R.mul (sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₂ p₃) r)))
          (basisPath M (cellPathAppend p₁ r) q)) =
        sumList R (allCellPaths M k j)
        (fun r => sumList R (allCellPaths M k l) (fun p₂ =>
          R.mul (f p₂) (R.mul (basisPath M (cellPathAppend p₂ p₃) r) (basisPath M (cellPathAppend p₁ r) q)))) := by
      apply sumList_congr; intro r _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _
    rw [step1, sumList_swap]
    apply sumList_congr; intro p₂ _
    rw [sumList_mul_left]
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M k j) (mem_allCellPaths M (cellPathAppend p₂ p₃))]
    · unfold basisPath
      cases decEqCellPath M (cellPathAppend p₂ p₃) (cellPathAppend p₂ p₃) with
      | isTrue _ => rw [R.one_mul]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      unfold basisPath
      cases decEqCellPath M y (cellPathAppend p₂ p₃) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _
  have hR : sumList R (allCellPaths M i l)
      (fun r => R.mul (sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) r)))
        (basisPath M (cellPathAppend r p₃) q)) =
      sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend (cellPathAppend p₁ p₂) p₃) q)) := by
    have step1 : sumList R (allCellPaths M i l)
        (fun r => R.mul (sumList R (allCellPaths M k l) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) r)))
          (basisPath M (cellPathAppend r p₃) q)) =
        sumList R (allCellPaths M i l)
        (fun r => sumList R (allCellPaths M k l) (fun p₂ =>
          R.mul (f p₂) (R.mul (basisPath M (cellPathAppend p₁ p₂) r) (basisPath M (cellPathAppend r p₃) q)))) := by
      apply sumList_congr; intro r _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _
    rw [step1, sumList_swap]
    apply sumList_congr; intro p₂ _
    rw [sumList_mul_left]
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i l) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
    · unfold basisPath
      cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
      | isTrue _ => rw [R.one_mul]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      unfold basisPath
      cases decEqCellPath M y (cellPathAppend p₁ p₂) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _
  rw [hL, hR]
  apply sumList_congr; intro p₂ _; rw [cellPathAppend_assoc]

private theorem prependGenLin_appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (f : CellPath M k l → R.Carrier) (p₂ : CellPath M l j)
    (hnil : ∀ (heq : k = l), f (heq ▸ CellPath.nil k) = R.zero) (q : CellPath M i j) :
    prependGenLin M hik g (appendRightLin M f p₂) q =
      appendRightLin M (prependGenLin M hik g f) p₂ q := by
  unfold prependGenLin appendRightLin
  have hL : sumList R (allCellPaths M k j) (fun p =>
      R.mul (sumList R (allCellPaths M k l) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) p)))
        (prependGenBasis M hik g p q)) =
      sumList R (allCellPaths M k l) (fun p₁ => R.mul (f p₁) (prependGenBasis M hik g (cellPathAppend p₁ p₂) q)) := by
    have s1 : sumList R (allCellPaths M k j) (fun p =>
        R.mul (sumList R (allCellPaths M k l) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) p)))
          (prependGenBasis M hik g p q)) =
        sumList R (allCellPaths M k j) (fun p =>
          sumList R (allCellPaths M k l) (fun p₁ =>
            R.mul (f p₁) (R.mul (basisPath M (cellPathAppend p₁ p₂) p) (prependGenBasis M hik g p q)))) := by
      apply sumList_congr; intro p _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
    rw [s1, sumList_swap]
    apply sumList_congr; intro p₁ _
    rw [sumList_mul_left]
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M k j) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
    · unfold basisPath
      cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
      | isTrue _ => rw [R.one_mul]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      unfold basisPath
      cases decEqCellPath M y (cellPathAppend p₁ p₂) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _
  have hR : sumList R (allCellPaths M i l) (fun p₁ =>
      R.mul (sumList R (allCellPaths M k l) (fun p => R.mul (f p) (prependGenBasis M hik g p p₁)))
        (basisPath M (cellPathAppend p₁ p₂) q)) =
      sumList R (allCellPaths M k l) (fun p =>
        R.mul (f p) (sumList R (allCellPaths M i l) (fun p₁ =>
          R.mul (prependGenBasis M hik g p p₁) (basisPath M (cellPathAppend p₁ p₂) q)))) := by
    have s1 : sumList R (allCellPaths M i l) (fun p₁ =>
        R.mul (sumList R (allCellPaths M k l) (fun p => R.mul (f p) (prependGenBasis M hik g p p₁)))
          (basisPath M (cellPathAppend p₁ p₂) q)) =
        sumList R (allCellPaths M i l) (fun p₁ =>
          sumList R (allCellPaths M k l) (fun p =>
            R.mul (f p) (R.mul (prependGenBasis M hik g p p₁) (basisPath M (cellPathAppend p₁ p₂) q)))) := by
      apply sumList_congr; intro p₁ _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p _; exact R.mul_assoc _ _ _
    rw [s1, sumList_swap]
    apply sumList_congr; intro p _
    rw [sumList_mul_left]
  rw [hL, hR]
  apply sumList_congr; intro p _
  cases p with
  | nil _ =>
    have h0 : f (.nil k) = R.zero := hnil rfl
    rw [h0, ring_zero_mul, ring_zero_mul]
  | cons c r =>
    congr 1
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i l) (mem_allCellPaths M (.cons (.cons hik g c) r))]
    · dsimp only [prependGenBasis, cellPathAppend]
      unfold basisPath
      cases decEqCellPath M (.cons (.cons hik g c) r) (.cons (.cons hik g c) r) with
      | isTrue _ => rw [R.one_mul]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      dsimp only [prependGenBasis]
      unfold basisPath
      cases decEqCellPath M y (.cons (.cons hik g c) r) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _

/-! ### `dCobarCell`, `dBarCell`, and `dLeib` -/

private def dCobarCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {i j : Fin n} → BarCell M i j → (CellPath M i j → R.Carrier)
  | _, _, .single _ _ => linZero
  | _, j, .cons hik g rest =>
    linAdd
      (linSmul (signUnit R rest.deg) (basisPath M (.cons (.single hik g) (.cons rest (.nil j)))))
      (prependGenLin M hik g (dCobarCell M rest))

private def dBarCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {i j : Fin n} → BarCell M i j → (CellPath M i j → R.Carrier)
  | _, _, .single _ _ => linZero
  | i, j, .cons hik g₁ (.single hkj g₂) =>
    fun q => sumList R (M.genList i j) (fun h =>
      R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ h))
        (basisPath M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) q))
  | i, j, .cons hik g₁ (.cons (k := l) hkl g₂ rest) =>
    linAdd
      (fun q => sumList R (M.genList i l) (fun h =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ h))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) q)))
      (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)))

private def dLeib {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier) :
    {i j : Fin n} → CellPath M i j → (CellPath M i j → R.Carrier)
  | _, _, .nil _ => linZero
  | _, _, .cons c rest =>
    linAdd
      (appendLeftLin M (.cons c (.nil _)) (dLeib M dc rest))
      (linSmul (signUnit R rest.deg) (appendRightLin M (dc c) rest))

private theorem dLeib_append {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    {i k j : Fin n} (p₁ : CellPath M i k) (p₂ : CellPath M k j) (q : CellPath M i j) :
    dLeib M dc (cellPathAppend p₁ p₂) q =
      R.add
        (appendLeftLin M p₁ (dLeib M dc p₂) q)
        (R.mul (signUnit R p₂.deg) (appendRightLin M (dLeib M dc p₁) p₂ q)) := by
  revert p₂ q
  induction p₁ with
  | nil _ =>
    intro p₂ q
    change dLeib M dc p₂ q = R.add (appendLeftLin M (.nil _) (dLeib M dc p₂) q)
      (R.mul (signUnit R p₂.deg) (appendRightLin M linZero p₂ q))
    rw [appendLeftLin_nil, appendRightLin_zero, ring_mul_zero, R.add_zero]
  | cons c rest ih =>
    intro p₂ q
    change R.add
        (appendLeftLin M (.cons c (.nil _)) (dLeib M dc (cellPathAppend rest p₂)) q)
        (R.mul (signUnit R (cellPathAppend rest p₂).deg) (appendRightLin M (dc c) (cellPathAppend rest p₂) q)) =
      R.add
        (appendLeftLin M (.cons c rest) (dLeib M dc p₂) q)
        (R.mul (signUnit R p₂.deg)
          (appendRightLin M (linAdd (appendLeftLin M (.cons c (.nil _)) (dLeib M dc rest))
            (linSmul (signUnit R rest.deg) (appendRightLin M (dc c) rest))) p₂ q))
    have h1 : appendLeftLin M (.cons c (.nil _)) (dLeib M dc (cellPathAppend rest p₂)) q =
        R.add
          (appendLeftLin M (.cons c (.nil _)) (appendLeftLin M rest (dLeib M dc p₂)) q)
          (R.mul (signUnit R p₂.deg)
            (appendLeftLin M (.cons c (.nil _)) (appendRightLin M (dLeib M dc rest) p₂) q)) := by
      have hcongr : appendLeftLin M (.cons c (.nil _)) (dLeib M dc (cellPathAppend rest p₂)) q =
          appendLeftLin M (.cons c (.nil _))
            (linAdd (appendLeftLin M rest (dLeib M dc p₂))
              (linSmul (signUnit R p₂.deg) (appendRightLin M (dLeib M dc rest) p₂))) q := by
        unfold appendLeftLin linAdd linSmul
        apply sumList_congr; intro r _; rw [ih p₂ r]; rfl
      rw [hcongr, appendLeftLin_add, appendLeftLin_smul]
    rw [h1, appendLeftLin_appendLeftLin, appendLeftLin_appendRightLin,
      appendRightLin_add, appendRightLin_smul, appendRightLin_appendRightLin,
      cellPath_deg_append, signUnit_add, R.left_distrib, ← R.mul_assoc,
      R.mul_comm (signUnit R p₂.deg) (signUnit R rest.deg), R.add_assoc]
    rfl

private theorem extLin_appendLeftLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (F : CellPath M i j → CellPath M i j → R.Carrier)
    (p₁ : CellPath M i k) (f : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    extLin M F (appendLeftLin M p₁ f) q =
      sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (F (cellPathAppend p₁ p₂) q)) := by
  unfold extLin appendLeftLin
  have h1 : sumList R (allCellPaths M i j)
      (fun r => R.mul (sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) r))) (F r q)) =
      sumList R (allCellPaths M i j)
      (fun r => sumList R (allCellPaths M k j) (fun p₂ =>
        R.mul (f p₂) (R.mul (basisPath M (cellPathAppend p₁ p₂) r) (F r q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p₂ _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
  · unfold basisPath
    cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
    | isTrue _ => rw [R.one_mul]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (cellPathAppend p₁ p₂) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem extLin_appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (F : CellPath M i j → CellPath M i j → R.Carrier)
    (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k j) (q : CellPath M i j) :
    extLin M F (appendRightLin M f p₂) q =
      sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (F (cellPathAppend p₁ p₂) q)) := by
  unfold extLin appendRightLin
  have h1 : sumList R (allCellPaths M i j)
      (fun r => R.mul (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) r))) (F r q)) =
      sumList R (allCellPaths M i j)
      (fun r => sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (R.mul (basisPath M (cellPathAppend p₁ p₂) r) (F r q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p₁ _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
  · unfold basisPath
    cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
    | isTrue _ => rw [R.one_mul]
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (cellPathAppend p₁ p₂) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem extLin_dLeib_appendLeft {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    {i k j : Fin n} (p₁ : CellPath M i k) (f : CellPath M k j → R.Carrier) (d : Int)
    (hdeg : ∀ p₂, p₂.deg ≠ d → f p₂ = R.zero) (q : CellPath M i j) :
    extLin M (dLeib M dc) (appendLeftLin M p₁ f) q =
      R.add
        (appendLeftLin M p₁ (extLin M (dLeib M dc) f) q)
        (R.mul (signUnit R d)
          (sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (appendRightLin M (dLeib M dc p₁) p₂ q)))) := by
  rw [extLin_appendLeftLin]
  have h1 : sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (dLeib M dc (cellPathAppend p₁ p₂) q)) =
      sumList R (allCellPaths M k j) (fun p₂ =>
        R.add
          (R.mul (f p₂) (appendLeftLin M p₁ (dLeib M dc p₂) q))
          (R.mul (signUnit R d) (R.mul (f p₂) (appendRightLin M (dLeib M dc p₁) p₂ q)))) := by
    apply sumList_congr; intro p₂ _
    rw [dLeib_append, R.left_distrib]
    by_cases hp : p₂.deg = d
    · rw [hp, ← R.mul_assoc, R.mul_comm (f p₂) (signUnit R d), R.mul_assoc]
    · rw [hdeg p₂ hp, ring_zero_mul, ring_zero_mul, ring_zero_mul, ring_mul_zero]
  rw [h1, sumList_add, sumList_mul_left]
  have hL : sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (appendLeftLin M p₁ (dLeib M dc p₂) q)) =
      appendLeftLin M p₁ (extLin M (dLeib M dc) f) q := by
    unfold appendLeftLin extLin
    have s1 : sumList R (allCellPaths M k j) (fun p₂ =>
        R.mul (f p₂) (sumList R (allCellPaths M k j) (fun r =>
          R.mul (dLeib M dc p₂ r) (basisPath M (cellPathAppend p₁ r) q)))) =
        sumList R (allCellPaths M k j) (fun p₂ =>
          sumList R (allCellPaths M k j) (fun r =>
            R.mul (R.mul (f p₂) (dLeib M dc p₂ r)) (basisPath M (cellPathAppend p₁ r) q))) := by
      apply sumList_congr; intro p₂ _
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _; exact (R.mul_assoc _ _ _).symm
    rw [s1, sumList_swap]
    apply sumList_congr; intro r _
    rw [sumList_mul_right]
  rw [hL]

private theorem extLin_dLeib_appendRight {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    {i k j : Fin n} (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k j) (q : CellPath M i j) :
    extLin M (dLeib M dc) (appendRightLin M f p₂) q =
      R.add
        (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (appendLeftLin M p₁ (dLeib M dc p₂) q)))
        (R.mul (signUnit R p₂.deg) (appendRightLin M (extLin M (dLeib M dc) f) p₂ q)) := by
  rw [extLin_appendRightLin]
  have h1 : sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (dLeib M dc (cellPathAppend p₁ p₂) q)) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        R.add
          (R.mul (f p₁) (appendLeftLin M p₁ (dLeib M dc p₂) q))
          (R.mul (signUnit R p₂.deg) (R.mul (f p₁) (appendRightLin M (dLeib M dc p₁) p₂ q)))) := by
    apply sumList_congr; intro p₁ _
    rw [dLeib_append, R.left_distrib, ← R.mul_assoc, R.mul_comm (f p₁) (signUnit R p₂.deg), R.mul_assoc]
  rw [h1, sumList_add, sumList_mul_left]
  have hR : sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (appendRightLin M (dLeib M dc p₁) p₂ q)) =
      appendRightLin M (extLin M (dLeib M dc) f) p₂ q := by
    unfold appendRightLin extLin
    have s1 : sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (sumList R (allCellPaths M i k) (fun r =>
          R.mul (dLeib M dc p₁ r) (basisPath M (cellPathAppend r p₂) q)))) =
        sumList R (allCellPaths M i k) (fun p₁ =>
          sumList R (allCellPaths M i k) (fun r =>
            R.mul (R.mul (f p₁) (dLeib M dc p₁ r)) (basisPath M (cellPathAppend r p₂) q))) := by
      apply sumList_congr; intro p₁ _
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _; exact (R.mul_assoc _ _ _).symm
    rw [s1, sumList_swap]
    apply sumList_congr; intro r _
    rw [sumList_mul_right]
  rw [hR]

private theorem dLeib_deg_ok {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    (hdc : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b), q.deg ≠ c.deg + 1 → dc c q = R.zero) :
    ∀ {i j : Fin n} (p q : CellPath M i j), q.deg ≠ p.deg + 1 → dLeib M dc p q = R.zero := by
  intro i j p
  induction p with
  | nil _ => intro _ _; rfl
  | cons c rest ih =>
    intro q hq
    change R.add (appendLeftLin M (.cons c (.nil _)) (dLeib M dc rest) q)
      (R.mul (signUnit R rest.deg) (appendRightLin M (dc c) rest q)) = R.zero
    have h1 : appendLeftLin M (.cons c (.nil _)) (dLeib M dc rest) q = R.zero := by
      unfold appendLeftLin
      apply sumList_eq_zero_of_all; intro p₂ _
      by_cases hp : p₂.deg = rest.deg + 1
      · unfold basisPath
        cases decEqCellPath M q (cellPathAppend (.cons c (.nil _)) p₂) with
        | isTrue heq =>
          subst heq
          have hd : (cellPathAppend (.cons c (.nil _)) p₂).deg = (CellPath.cons c rest).deg + 1 := by
            change c.deg + p₂.deg = (c.deg + rest.deg) + 1
            rw [hp, Int.add_assoc]
          exact absurd hd hq
        | isFalse _ => exact ring_mul_zero R _
      · rw [ih p₂ hp, ring_zero_mul]
    have h2 : appendRightLin M (dc c) rest q = R.zero := by
      unfold appendRightLin
      apply sumList_eq_zero_of_all; intro p₁ _
      by_cases hp : p₁.deg = c.deg + 1
      · unfold basisPath
        cases decEqCellPath M q (cellPathAppend p₁ rest) with
        | isTrue heq =>
          subst heq
          have hd : (cellPathAppend p₁ rest).deg = (CellPath.cons c rest).deg + 1 := by
            rw [cellPath_deg_append, hp]
            change (c.deg + 1) + rest.deg = (c.deg + rest.deg) + 1
            rw [Int.add_right_comm]
          exact absurd hd hq
        | isFalse _ => exact ring_mul_zero R _
      · rw [hdc c p₁ hp, ring_zero_mul]
    rw [h1, h2, ring_mul_zero, R.add_zero]

private theorem dLeib_anticomm_of_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc₁ dc₂ : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    (hd1 : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b), q.deg ≠ c.deg + 1 → dc₁ c q = R.zero)
    (hd2 : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b), q.deg ≠ c.deg + 1 → dc₂ c q = R.zero)
    (hcell : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b),
      R.add (extLin M (dLeib M dc₁) (dc₂ c) q) (extLin M (dLeib M dc₂) (dc₁ c) q) = R.zero) :
    ∀ {i j : Fin n} (p q : CellPath M i j),
      R.add (extLin M (dLeib M dc₁) (dLeib M dc₂ p) q) (extLin M (dLeib M dc₂) (dLeib M dc₁ p) q) = R.zero := by
  intro i j p
  induction p with
  | nil _ =>
    intro q
    change R.add (extLin M (dLeib M dc₁) (fun _ => R.zero) q)
      (extLin M (dLeib M dc₂) (fun _ => R.zero) q) = R.zero
    rw [extLin_zero, extLin_zero, R.zero_add]
  | @cons i' k' j' c rest ih =>
    intro q
    change R.add
        (extLin M (dLeib M dc₁) (linAdd (appendLeftLin M (.cons c (.nil _)) (dLeib M dc₂ rest))
          (linSmul (signUnit R rest.deg) (appendRightLin M (dc₂ c) rest))) q)
        (extLin M (dLeib M dc₂) (linAdd (appendLeftLin M (.cons c (.nil _)) (dLeib M dc₁ rest))
          (linSmul (signUnit R rest.deg) (appendRightLin M (dc₁ c) rest))) q) = R.zero
    rw [extLin_add, extLin_smul, extLin_add, extLin_smul]
    rw [extLin_dLeib_appendLeft M dc₁ (.cons c (.nil _)) (dLeib M dc₂ rest) (rest.deg + 1)
      (fun r hr => dLeib_deg_ok M dc₂ hd2 rest r hr) q]
    rw [extLin_dLeib_appendLeft M dc₂ (.cons c (.nil _)) (dLeib M dc₁ rest) (rest.deg + 1)
      (fun r hr => dLeib_deg_ok M dc₁ hd1 rest r hr) q]
    rw [extLin_dLeib_appendRight M dc₁ (dc₂ c) rest q]
    rw [extLin_dLeib_appendRight M dc₂ (dc₁ c) rest q]
    -- Simplify dLeib on (.cons c (.nil _)) = dc c
    have hsingle1 : ∀ r, dLeib M dc₁ (.cons c (.nil _)) r = dc₁ c r := by
      intro r
      change R.add (appendLeftLin M (.cons c (.nil _)) linZero r)
        (R.mul (signUnit R 0) (appendRightLin M (dc₁ c) (.nil _) r)) = dc₁ c r
      rw [appendLeftLin_zero, R.zero_add, appendRightLin_nil]
      exact R.one_mul _
    have hsingle2 : ∀ r, dLeib M dc₂ (.cons c (.nil _)) r = dc₂ c r := by
      intro r
      change R.add (appendLeftLin M (.cons c (.nil _)) linZero r)
        (R.mul (signUnit R 0) (appendRightLin M (dc₂ c) (.nil _) r)) = dc₂ c r
      rw [appendLeftLin_zero, R.zero_add, appendRightLin_nil]
      exact R.one_mul _
    -- Cross term 12: sumList p₂ (dLeib dc₂ rest p₂ * appendRightLin (dc₁ c) p₂ q)
    -- equals sumList p₁ (dc₁ c p₁ * appendLeftLin p₁ (dLeib dc₂ rest) q)!
    have hcross : ∀ (f : CellPath M i' k' → R.Carrier) (g : CellPath M k' j' → R.Carrier),
        sumList R (allCellPaths M k' j') (fun p₂ => R.mul (g p₂) (appendRightLin M f p₂ q)) =
        sumList R (allCellPaths M i' k') (fun p₁ => R.mul (f p₁) (appendLeftLin M p₁ g q)) := by
      intro f g
      unfold appendRightLin appendLeftLin
      have s1 : sumList R (allCellPaths M k' j') (fun p₂ =>
          R.mul (g p₂) (sumList R (allCellPaths M i' k') (fun p₁ =>
            R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) q)))) =
          sumList R (allCellPaths M k' j') (fun p₂ =>
            sumList R (allCellPaths M i' k') (fun p₁ =>
              R.mul (f p₁) (R.mul (g p₂) (basisPath M (cellPathAppend p₁ p₂) q)))) := by
        apply sumList_congr; intro p₂ _
        rw [← sumList_mul_left]
        apply sumList_congr; intro p₁ _
        rw [← R.mul_assoc, R.mul_comm (g p₂) (f p₁), R.mul_assoc]
      rw [s1, sumList_swap]
      apply sumList_congr; intro p₁ _
      rw [sumList_mul_left]
    -- Let's name the 4 pairs of terms:
    -- Pair A (rest IH): appendLeftLin (cons c nil) (extLin D1 (D2 rest) + extLin D2 (D1 rest)) = 0
    -- Pair B (cross 12): (signUnit (rest.deg + 1) + signUnit rest.deg) * C12 = 0
    -- Pair C (cross 21): (signUnit (rest.deg + 1) + signUnit rest.deg) * C21 = 0
    -- Pair D (cell hyp): signUnit rest.deg * signUnit rest.deg * appendRightLin (extLin D1 (dc2 c) + extLin D2 (dc1 c)) rest = 0
    have hA : R.add (appendLeftLin M (.cons c (.nil _)) (extLin M (dLeib M dc₁) (dLeib M dc₂ rest)) q)
        (appendLeftLin M (.cons c (.nil _)) (extLin M (dLeib M dc₂) (dLeib M dc₁ rest)) q) = R.zero := by
      rw [← appendLeftLin_add]
      have hz : ∀ r, linAdd (extLin M (dLeib M dc₁) (dLeib M dc₂ rest))
          (extLin M (dLeib M dc₂) (dLeib M dc₁ rest)) r = R.zero := fun r => ih r
      unfold appendLeftLin
      apply sumList_eq_zero_of_all; intro r _; rw [hz r, ring_zero_mul]
    have hD : R.add (appendRightLin M (extLin M (dLeib M dc₁) (dc₂ c)) rest q)
        (appendRightLin M (extLin M (dLeib M dc₂) (dc₁ c)) rest q) = R.zero := by
      rw [← appendRightLin_add]
      unfold appendRightLin
      apply sumList_eq_zero_of_all; intro r _
      change R.mul (R.add (extLin M (dLeib M dc₁) (dc₂ c) r) (extLin M (dLeib M dc₂) (dc₁ c) r)) _ = R.zero
      rw [hcell c r, ring_zero_mul]
    have hsign_cancel : R.add (signUnit R (rest.deg + 1)) (signUnit R rest.deg) = R.zero := by
      rw [signUnit_add, show signUnit R 1 = R.neg R.one from rfl, ring_mul_neg, R.mul_one, R.add_left_neg]
    have hC1 : sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₂ rest p₂) (appendRightLin M (dLeib M dc₁ (.cons c (.nil _))) p₂ q)) =
        sumList R (allCellPaths M i' k') (fun p₁ => R.mul (dc₁ c p₁) (appendLeftLin M p₁ (dLeib M dc₂ rest) q)) := by
      rw [show sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₂ rest p₂) (appendRightLin M (dLeib M dc₁ (.cons c (.nil _))) p₂ q)) =
        sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₂ rest p₂) (appendRightLin M (dc₁ c) p₂ q)) by
          apply sumList_congr; intro p₂ _
          congr 1; unfold appendRightLin; apply sumList_congr; intro p₁ _; rw [hsingle1 p₁]]
      exact hcross (dc₁ c) (dLeib M dc₂ rest)
    have hC2 : sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₁ rest p₂) (appendRightLin M (dLeib M dc₂ (.cons c (.nil _))) p₂ q)) =
        sumList R (allCellPaths M i' k') (fun p₁ => R.mul (dc₂ c p₁) (appendLeftLin M p₁ (dLeib M dc₁ rest) q)) := by
      rw [show sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₁ rest p₂) (appendRightLin M (dLeib M dc₂ (.cons c (.nil _))) p₂ q)) =
        sumList R (allCellPaths M k' j') (fun p₂ => R.mul (dLeib M dc₁ rest p₂) (appendRightLin M (dc₂ c) p₂ q)) by
          apply sumList_congr; intro p₂ _
          congr 1; unfold appendRightLin; apply sumList_congr; intro p₁ _; rw [hsingle2 p₁]]
      exact hcross (dc₂ c) (dLeib M dc₁ rest)
    -- Rewrite all cross terms and distribute signUnit
    rw [hC1, hC2, R.left_distrib, R.left_distrib, ← R.mul_assoc, ← R.mul_assoc, signUnit_mul_self,
      R.one_mul, R.one_mul]
    -- Abelian group rearrangement: ((a1 + b1) + (c2 + d1)) + ((a2 + b2) + (c1 + d2))
    -- = (a1 + a2) + (b1 + c1) + (b2 + c2) + (d1 + d2) = 0!
    have hrearr : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : R.Carrier),
        R.add (R.add (R.add a₁ b₁) (R.add c₂ d₁)) (R.add (R.add a₂ b₂) (R.add c₁ d₂)) =
        R.add (R.add (R.add a₁ a₂) (R.add b₁ c₁)) (R.add (R.add b₂ c₂) (R.add d₁ d₂)) := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
      have swap4 : ∀ (x y z w : R.Carrier),
          R.add (R.add x y) (R.add z w) = R.add (R.add x z) (R.add y w) := by
        intro x y z w
        rw [R.add_assoc x y _, ← R.add_assoc y z w, R.add_comm y z, R.add_assoc z y w, ← R.add_assoc x z _]
      rw [swap4 (R.add a₁ b₁) (R.add c₂ d₁) (R.add a₂ b₂) (R.add c₁ d₂),
        swap4 a₁ b₁ a₂ b₂, swap4 c₂ d₁ c₁ d₂,
        swap4 (R.add a₁ a₂) (R.add b₁ b₂) (R.add c₂ c₁) (R.add d₁ d₂),
        R.add_comm c₂ c₁,
        R.add_assoc (R.add a₁ a₂) (R.add c₁ c₂) _,
        ← R.add_assoc (R.add c₁ c₂) (R.add b₁ b₂) _,
        R.add_comm (R.add c₁ c₂) (R.add b₁ b₂),
        swap4 b₁ b₂ c₁ c₂,
        R.add_assoc (R.add b₁ c₁) (R.add b₂ c₂) _,
        ← R.add_assoc (R.add a₁ a₂) (R.add b₁ c₁) _]
    rw [hrearr, hA, hD, R.zero_add, R.add_zero]
    rw [← R.right_distrib, ← R.right_distrib, hsign_cancel, ring_zero_mul, ring_zero_mul, R.zero_add]

private theorem signUnit_add_one (R : CommRingData) (k : Int) :
    signUnit R (k + 1) = R.neg (signUnit R k) := by
  rw [signUnit_add, show signUnit R 1 = R.neg R.one from rfl, ring_mul_neg, R.mul_one]

private theorem signUnit_sub_one (R : CommRingData) (k : Int) :
    signUnit R (k - 1) = R.neg (signUnit R k) := by
  have h1 := signUnit_add_one R (k - 1)
  rw [Int.sub_add_cancel] at h1
  rw [h1, ring_neg_neg]

private theorem dCobarCell_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      q.deg ≠ c.deg + 1 → dCobarCell M c q = R.zero
  | _, _, .single _ _, _, _ => rfl
  | i, j, .cons (k := k) hik g rest, q, hq => by
    change R.add
      (R.mul (signUnit R rest.deg) (basisPath M (.cons (.single hik g) (.cons rest (.nil j))) q))
      (prependGenLin M hik g (dCobarCell M rest) q) = R.zero
    have h1 : basisPath M (.cons (.single hik g) (.cons rest (.nil j))) q = R.zero := by
      unfold basisPath
      cases decEqCellPath M q (.cons (.single hik g) (.cons rest (.nil j))) with
      | isTrue heq =>
        subst heq
        have hd : (CellPath.cons (.single hik g) (.cons rest (.nil j))).deg =
            (BarCell.cons hik g rest).deg + 1 := by
          change M.genDeg g + (rest.deg + 0) = ((M.genDeg g - 1) + rest.deg) + 1
          rw [Int.add_zero, Int.add_right_comm, Int.sub_add_cancel]
        exact absurd hd hq
      | isFalse _ => rfl
    have h2 : prependGenLin M hik g (dCobarCell M rest) q = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p _
      by_cases hp : p.deg = rest.deg + 1
      · cases p with
        | nil _ => exact ring_mul_zero R _
        | cons c' r' =>
          dsimp only [prependGenBasis]
          unfold basisPath
          cases decEqCellPath M q (.cons (.cons hik g c') r') with
          | isTrue heq =>
            subst heq
            have hd : (CellPath.cons (.cons hik g c') r').deg = (BarCell.cons hik g rest).deg + 1 := by
              change ((M.genDeg g - 1) + c'.deg) + r'.deg = ((M.genDeg g - 1) + rest.deg) + 1
              rw [Int.add_assoc, show c'.deg + r'.deg = rest.deg + 1 from hp, Int.add_assoc]
            exact absurd hd hq
          | isFalse _ => exact ring_mul_zero R _
      · rw [dCobarCell_deg M rest p hp, ring_zero_mul]
    rw [h1, h2, ring_mul_zero, R.zero_add]

private theorem dBarCell_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      q.deg ≠ c.deg + 1 → dBarCell M c q = R.zero
  | _, _, .single _ _, _, _ => rfl
  | i, j, .cons hik g₁ (.single hkj g₂), q, hq => by
    change sumList R (M.genList i j) (fun h =>
      R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ h))
        (basisPath M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) q)) = R.zero
    apply sumList_eq_zero_of_all; intro h _
    by_cases hh : M.genDeg h = M.genDeg g₁ + M.genDeg g₂
    · unfold basisPath
      cases decEqCellPath M q (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) with
      | isTrue heq =>
        subst heq
        have hd : (CellPath.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)).deg =
            (BarCell.cons hik g₁ (.single hkj g₂)).deg + 1 := by
          change M.genDeg h + 0 = ((M.genDeg g₁ - 1) + M.genDeg g₂) + 1
          rw [Int.add_zero, hh, Int.add_right_comm, Int.sub_add_cancel]
        exact absurd hd hq
      | isFalse _ => exact ring_mul_zero R _
    · rw [M.compCoeff_deg g₁ g₂ h hh, ring_mul_zero, ring_zero_mul]
  | i, j, .cons hik g₁ (.cons (k := l) hkl g₂ rest), q, hq => by
    change R.add
      (sumList R (M.genList i l) (fun h =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ h))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) q)))
      (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)) q) = R.zero
    have h1 : sumList R (M.genList i l) (fun h =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ h))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) q)) = R.zero := by
      apply sumList_eq_zero_of_all; intro h _
      by_cases hh : M.genDeg h = M.genDeg g₁ + M.genDeg g₂
      · unfold basisPath
        cases decEqCellPath M q (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) with
        | isTrue heq =>
          subst heq
          have hd : (CellPath.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)).deg =
              (BarCell.cons hik g₁ (.cons hkl g₂ rest)).deg + 1 := by
            change ((M.genDeg h - 1) + rest.deg) + 0 =
              ((M.genDeg g₁ - 1) + ((M.genDeg g₂ - 1) + rest.deg)) + 1
            rw [Int.add_zero, hh]
            have hsub : (M.genDeg g₁ + M.genDeg g₂ - 1) = (M.genDeg g₁ - 1) + (M.genDeg g₂ - 1) + 1 := by
              rw [Int.add_right_comm (M.genDeg g₁ - 1) (M.genDeg g₂ - 1) 1,
                Int.sub_add_cancel, Int.add_sub_assoc]
            rw [hsub, Int.add_right_comm _ 1 rest.deg, Int.add_assoc (M.genDeg g₁ - 1)]
          exact absurd hd hq
        | isFalse _ => exact ring_mul_zero R _
      · rw [M.compCoeff_deg g₁ g₂ h hh, ring_mul_zero, ring_zero_mul]
    have h2 : prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)) q = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p _
      by_cases hp : p.deg = (BarCell.cons hkl g₂ rest).deg + 1
      · cases p with
        | nil _ => exact ring_mul_zero R _
        | cons c' r' =>
          dsimp only [prependGenBasis]
          unfold basisPath
          cases decEqCellPath M q (.cons (.cons hik g₁ c') r') with
          | isTrue heq =>
            subst heq
            have hd : (CellPath.cons (.cons hik g₁ c') r').deg =
                (BarCell.cons hik g₁ (.cons hkl g₂ rest)).deg + 1 := by
              change ((M.genDeg g₁ - 1) + c'.deg) + r'.deg =
                ((M.genDeg g₁ - 1) + (BarCell.cons hkl g₂ rest).deg) + 1
              rw [Int.add_assoc, show c'.deg + r'.deg = (BarCell.cons hkl g₂ rest).deg + 1 from hp, Int.add_assoc]
            exact absurd hd hq
          | isFalse _ => exact ring_mul_zero R _
      · rw [dBarCell_deg M (.cons hkl g₂ rest) p hp, ring_zero_mul]
    rw [h1, h2, R.zero_add]

private theorem dCobarCell_nil {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) (heq : i = j) :
    dCobarCell M c (heq ▸ CellPath.nil i) = R.zero :=
  absurd (congrArg Fin.val heq) (Nat.ne_of_lt (barCell_lt c))

private theorem dBarCell_nil {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) (heq : i = j) :
    dBarCell M c (heq ▸ CellPath.nil i) = R.zero :=
  absurd (congrArg Fin.val heq) (Nat.ne_of_lt (barCell_lt c))

private theorem prependGenLin_appendLeftLin_cons {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (c : BarCell M k l) (f : CellPath M l j → R.Carrier) (q : CellPath M i j) :
    prependGenLin M hik g (appendLeftLin M (.cons c (.nil l)) f) q =
      appendLeftLin M (.cons (.cons hik g c) (.nil l)) f q := by
  unfold prependGenLin appendLeftLin
  dsimp only [cellPathAppend]
  have h1 : sumList R (allCellPaths M k j)
      (fun p => R.mul (sumList R (allCellPaths M l j) (fun p₂ => R.mul (f p₂) (basisPath M (.cons c p₂) p)))
        (prependGenBasis M hik g p q)) =
      sumList R (allCellPaths M k j)
      (fun p => sumList R (allCellPaths M l j) (fun p₂ =>
        R.mul (f p₂) (R.mul (basisPath M (.cons c p₂) p) (prependGenBasis M hik g p q)))) := by
    apply sumList_congr; intro p _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _
  rw [h1, sumList_swap]
  apply sumList_congr; intro p₂ _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M k j) (mem_allCellPaths M (.cons c p₂))]
  · unfold basisPath
    cases decEqCellPath M (.cons c p₂) (.cons c p₂) with
    | isTrue _ => rw [R.one_mul]; rfl
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (.cons c p₂) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private def extLin2 {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier)
    (f : CellPath M a b → R.Carrier) (q : CellPath M c d) : R.Carrier :=
  sumList R (allCellPaths M a b) (fun p => R.mul (f p) (F p q))

private theorem extLin2_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier) (q : CellPath M c d) :
    extLin2 M F linZero q = R.zero := by
  unfold extLin2 linZero
  apply sumList_eq_zero_of_all; intro p _; exact ring_zero_mul R _

private theorem extLin2_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier)
    (f g : CellPath M a b → R.Carrier) (q : CellPath M c d) :
    extLin2 M F (linAdd f g) q = R.add (extLin2 M F f q) (extLin2 M F g q) := by
  unfold extLin2 linAdd
  rw [← sumList_add]
  apply sumList_congr; intro p _; exact R.right_distrib _ _ _

private theorem extLin2_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier)
    (r : R.Carrier) (f : CellPath M a b → R.Carrier) (q : CellPath M c d) :
    extLin2 M F (linSmul r f) q = R.mul r (extLin2 M F f q) := by
  unfold extLin2 linSmul
  rw [← sumList_mul_left]
  apply sumList_congr; intro p _; exact R.mul_assoc _ _ _

private theorem extLin2_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier)
    (p : CellPath M a b) (q : CellPath M c d) :
    extLin2 M F (basisPath M p) q = F p q := by
  unfold extLin2
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M a b) (mem_allCellPaths M p)]
  · unfold basisPath
    cases decEqCellPath M p p with
    | isTrue _ => exact R.one_mul _
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y p with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem extLin2_sumList {α : Type} {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {a b c d : Fin n} (F : CellPath M a b → CellPath M c d → R.Carrier)
    (l : List α) (g : α → CellPath M a b → R.Carrier) (q : CellPath M c d) :
    extLin2 M F (fun p => sumList R l (fun x => g x p)) q =
      sumList R l (fun x => extLin2 M F (g x) q) := by
  induction l with
  | nil => exact extLin2_zero M F q
  | cons x t ih =>
    change extLin2 M F (linAdd (g x) (fun p => sumList R t (fun y => g y p))) q =
      R.add (extLin2 M F (g x) q) (sumList R t (fun y => extLin2 M F (g y) q))
    rw [extLin2_add, ih]

private def applyPrepend {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j c d : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (F : CellPath M i j → CellPath M c d → R.Carrier) :
    CellPath M k j → CellPath M c d → R.Carrier
  | .nil _ => linZero
  | .cons cc rest => F (.cons (.cons hik g cc) rest)

private theorem extLin2_prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j c d : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (F : CellPath M i j → CellPath M c d → R.Carrier)
    (f : CellPath M k j → R.Carrier) (q : CellPath M c d) :
    extLin2 M F (prependGenLin M hik g f) q =
      extLin2 M (applyPrepend M hik g F) f q := by
  unfold extLin2 prependGenLin
  have s1 : sumList R (allCellPaths M i j)
      (fun r => R.mul (sumList R (allCellPaths M k j) (fun p => R.mul (f p) (prependGenBasis M hik g p r))) (F r q)) =
      sumList R (allCellPaths M i j)
      (fun r => sumList R (allCellPaths M k j) (fun p =>
        R.mul (f p) (R.mul (prependGenBasis M hik g p r) (F r q)))) := by
    apply sumList_congr; intro r _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p _; exact R.mul_assoc _ _ _
  rw [s1, sumList_swap]
  apply sumList_congr; intro p _
  cases p with
  | nil _ =>
    change sumList R (allCellPaths M i k) (fun r => R.mul (f (.nil k)) (R.mul R.zero (F r q))) =
      R.mul (f (.nil k)) R.zero
    rw [ring_mul_zero]
    apply sumList_eq_zero_of_all; intro r _
    rw [ring_zero_mul, ring_mul_zero]
  | cons cc rr =>
    rw [sumList_mul_left]
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M (.cons (.cons hik g cc) rr))]
    · dsimp only [prependGenBasis, applyPrepend]
      unfold basisPath
      cases decEqCellPath M (.cons (.cons hik g cc) rr) (.cons (.cons hik g cc) rr) with
      | isTrue _ => rw [R.one_mul]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      dsimp only [prependGenBasis]
      unfold basisPath
      cases decEqCellPath M y (.cons (.cons hik g cc) rr) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _

private theorem extLin_prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (F : CellPath M i j → CellPath M i j → R.Carrier)
    (f : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    extLin M F (prependGenLin M hik g f) q =
      extLin2 M (applyPrepend M hik g F) f q :=
  extLin2_prependGenLin M hik g F f q

private theorem dLeib_single_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j) :
    dLeib M dc (.cons c (.nil j)) q = dc c q := by
  change R.add (appendLeftLin M (.cons c (.nil j)) linZero q)
    (R.mul (signUnit R 0) (appendRightLin M (dc c) (.nil j) q)) = dc c q
  rw [appendLeftLin_zero, R.zero_add, appendRightLin_nil, show signUnit R 0 = R.one from rfl, R.one_mul]

private theorem extLin_sumList {α : Type} {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → CellPath M i j → R.Carrier)
    (l : List α) (g : α → CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M F (fun p => sumList R l (fun a => g a p)) q =
      sumList R l (fun a => extLin M F (g a) q) := by
  induction l with
  | nil => exact extLin_zero M F q
  | cons a t ih =>
    change extLin M F (linAdd (g a) (fun p => sumList R t (fun b => g b p))) q =
      R.add (extLin M F (g a) q) (sumList R t (fun b => extLin M F (g b) q))
    rw [extLin_add, ih]

private theorem extLin_dCobar_prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (f : CellPath M k j → R.Carrier) (d : Int)
    (hdeg : ∀ p, p.deg ≠ d → f p = R.zero)
    (hnil : ∀ (heq : k = j), f (heq ▸ CellPath.nil k) = R.zero)
    (q : CellPath M i j) :
    extLin M (dLeib M (dCobarCell M)) (prependGenLin M hik g f) q =
      R.add
        (prependGenLin M hik g (extLin M (dLeib M (dCobarCell M)) f) q)
        (R.mul (signUnit R d) (appendLeftLin M (.cons (.single hik g) (.nil k)) f q)) := by
  rw [extLin_prependGenLin]
  have hstep : ∀ {l : Fin n} (c : BarCell M k l) (rest : CellPath M l j),
      dLeib M (dCobarCell M) (.cons (.cons hik g c) rest) q =
      R.add
        (prependGenLin M hik g (dLeib M (dCobarCell M) (.cons c rest)) q)
        (R.mul (signUnit R (CellPath.cons c rest).deg) (basisPath M (.cons (.single hik g) (.cons c rest)) q)) := by
    intro l c rest
    change R.add
        (appendLeftLin M (.cons (.cons hik g c) (.nil l)) (dLeib M (dCobarCell M) rest) q)
        (R.mul (signUnit R rest.deg)
          (appendRightLin M (linAdd
            (linSmul (signUnit R c.deg) (basisPath M (.cons (.single hik g) (.cons c (.nil l)))))
            (prependGenLin M hik g (dCobarCell M c))) rest q)) =
      R.add
        (prependGenLin M hik g (linAdd
          (appendLeftLin M (.cons c (.nil l)) (dLeib M (dCobarCell M) rest))
          (linSmul (signUnit R rest.deg) (appendRightLin M (dCobarCell M c) rest))) q)
        (R.mul (signUnit R (c.deg + rest.deg)) (basisPath M (.cons (.single hik g) (.cons c rest)) q))
    rw [appendRightLin_add, appendRightLin_smul, appendRightLin_basis,
      prependGenLin_add, prependGenLin_smul, prependGenLin_appendLeftLin_cons,
      prependGenLin_appendRightLin M hik g (dCobarCell M c) rest (dCobarCell_nil M c),
      R.left_distrib, ← R.mul_assoc, R.mul_comm (signUnit R rest.deg) (signUnit R c.deg),
      ← signUnit_add, R.add_comm (R.mul (signUnit R (c.deg + rest.deg)) _) _,
      ← R.add_assoc]
    rfl
  unfold extLin2
  have hsum : sumList R (allCellPaths M k j) (fun p => R.mul (f p) (applyPrepend M hik g (dLeib M (dCobarCell M)) p q)) =
      sumList R (allCellPaths M k j) (fun p =>
        R.add
          (R.mul (f p) (prependGenLin M hik g (dLeib M (dCobarCell M) p) q))
          (R.mul (signUnit R d) (R.mul (f p) (basisPath M (cellPathAppend (.cons (.single hik g) (.nil k)) p) q)))) := by
    apply sumList_congr; intro p _
    cases p with
    | nil _ =>
      have h0 : f (.nil k) = R.zero := hnil rfl
      rw [h0, ring_zero_mul, ring_zero_mul, ring_zero_mul, ring_mul_zero, R.zero_add]
    | cons c rest =>
      dsimp only [applyPrepend]
      rw [hstep c rest, R.left_distrib]
      by_cases hp : (CellPath.cons c rest).deg = d
      · rw [hp, ← R.mul_assoc, R.mul_comm (f (.cons c rest)) (signUnit R d), R.mul_assoc]; rfl
      · rw [hdeg (.cons c rest) hp, ring_zero_mul, ring_zero_mul, ring_zero_mul, ring_mul_zero]
  rw [hsum, sumList_add, sumList_mul_left]
  have hL : sumList R (allCellPaths M k j) (fun p => R.mul (f p) (prependGenLin M hik g (dLeib M (dCobarCell M) p) q)) =
      prependGenLin M hik g (extLin M (dLeib M (dCobarCell M)) f) q := by
    unfold prependGenLin extLin
    have s1 : sumList R (allCellPaths M k j) (fun p =>
        R.mul (f p) (sumList R (allCellPaths M k j) (fun r =>
          R.mul (dLeib M (dCobarCell M) p r) (prependGenBasis M hik g r q)))) =
        sumList R (allCellPaths M k j) (fun p =>
          sumList R (allCellPaths M k j) (fun r =>
            R.mul (R.mul (f p) (dLeib M (dCobarCell M) p r)) (prependGenBasis M hik g r q))) := by
      apply sumList_congr; intro p _
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _; exact (R.mul_assoc _ _ _).symm
    rw [s1, sumList_swap]
    apply sumList_congr; intro r _
    rw [sumList_mul_right]
  rw [hL]; rfl

private theorem dCobar_dCobar_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      extLin M (dLeib M (dCobarCell M)) (dCobarCell M c) q = R.zero
  | _, _, .single _ _, q => extLin_zero M _ q
  | i, j, .cons (k := k) hik g rest, q => by
    change extLin M (dLeib M (dCobarCell M))
      (linAdd
        (linSmul (signUnit R rest.deg) (basisPath M (.cons (.single hik g) (.cons rest (.nil j)))))
        (prependGenLin M hik g (dCobarCell M rest))) q = R.zero
    rw [extLin_add, extLin_smul, extLin_basis]
    rw [extLin_dCobar_prependGenLin M hik g (dCobarCell M rest) (rest.deg + 1)
      (dCobarCell_deg M rest) (dCobarCell_nil M rest) q]
    have hIH : prependGenLin M hik g (extLin M (dLeib M (dCobarCell M)) (dCobarCell M rest)) q = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p _
      rw [dCobar_dCobar_cell M rest p, ring_zero_mul]
    have hterm1 : dLeib M (dCobarCell M) (.cons (.single hik g) (.cons rest (.nil j))) q =
        appendLeftLin M (.cons (.single hik g) (.nil k)) (dCobarCell M rest) q := by
      change R.add
        (appendLeftLin M (.cons (.single hik g) (.nil k)) (dLeib M (dCobarCell M) (.cons rest (.nil j))) q)
        (R.mul (signUnit R (CellPath.cons rest (.nil j)).deg)
          (appendRightLin M linZero (.cons rest (.nil j)) q)) = _
      rw [appendRightLin_zero, ring_mul_zero, R.add_zero]
      unfold appendLeftLin
      apply sumList_congr; intro p _
      rw [dLeib_single_cell]
    rw [hIH, R.zero_add, hterm1, ← R.right_distrib, signUnit_add_one, R.add_comm, R.add_left_neg, ring_zero_mul]

private def mergeHeadCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g₁ : M.Gen i k) :
    BarCell M k j → (CellPath M i j → R.Carrier)
  | .single hkj g₂ =>
    fun q => sumList R (M.genList i j) (fun h =>
      R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ h))
        (basisPath M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) q))
  | .cons (k := l) hkl g₂ rest =>
    fun q => sumList R (M.genList i l) (fun h =>
      R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ h))
        (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) q))

private def mergeHeadPath {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g₁ : M.Gen i k) :
    CellPath M k j → (CellPath M i j → R.Carrier)
  | .nil _ => linZero
  | .cons c rest => linSmul (signUnit R rest.deg) (appendRightLin M (mergeHeadCell M hik g₁ c) rest)

private theorem dBarCell_cons_eq {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g₁ : M.Gen i k) (c₂ : BarCell M k j) (q : CellPath M i j) :
    dBarCell M (.cons hik g₁ c₂) q =
      R.add (mergeHeadCell M hik g₁ c₂ q) (prependGenLin M hik g₁ (dBarCell M c₂) q) := by
  cases c₂ with
  | single hkj g₂ =>
    change mergeHeadCell M hik g₁ (.single hkj g₂) q =
      R.add (mergeHeadCell M hik g₁ (.single hkj g₂) q) (prependGenLin M hik g₁ linZero q)
    rw [prependGenLin_zero, R.add_zero]
  | cons hkl g₂ rest => rfl

private theorem extLin_dBar_prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g₁ : M.Gen i k)
    (f : CellPath M k j → R.Carrier) (q : CellPath M i j) :
    extLin M (dLeib M (dBarCell M)) (prependGenLin M hik g₁ f) q =
      R.add
        (prependGenLin M hik g₁ (extLin M (dLeib M (dBarCell M)) f) q)
        (extLin2 M (mergeHeadPath M hik g₁) f q) := by
  rw [extLin_prependGenLin]
  have hstep : ∀ {l : Fin n} (c : BarCell M k l) (rest : CellPath M l j),
      dLeib M (dBarCell M) (.cons (.cons hik g₁ c) rest) q =
      R.add
        (prependGenLin M hik g₁ (dLeib M (dBarCell M) (.cons c rest)) q)
        (mergeHeadPath M hik g₁ (.cons c rest) q) := by
    intro l c rest
    change R.add
        (appendLeftLin M (.cons (.cons hik g₁ c) (.nil l)) (dLeib M (dBarCell M) rest) q)
        (R.mul (signUnit R rest.deg) (appendRightLin M (dBarCell M (.cons hik g₁ c)) rest q)) =
      R.add
        (prependGenLin M hik g₁ (linAdd
          (appendLeftLin M (.cons c (.nil l)) (dLeib M (dBarCell M) rest))
          (linSmul (signUnit R rest.deg) (appendRightLin M (dBarCell M c) rest))) q)
        (R.mul (signUnit R rest.deg) (appendRightLin M (mergeHeadCell M hik g₁ c) rest q))
    have hsplit : appendRightLin M (dBarCell M (.cons hik g₁ c)) rest q =
        R.add
          (appendRightLin M (mergeHeadCell M hik g₁ c) rest q)
          (appendRightLin M (prependGenLin M hik g₁ (dBarCell M c)) rest q) := by
      rw [← appendRightLin_add]
      unfold appendRightLin linAdd
      apply sumList_congr; intro r _; rw [dBarCell_cons_eq]
    rw [hsplit, R.left_distrib, prependGenLin_add, prependGenLin_smul,
      prependGenLin_appendLeftLin_cons,
      prependGenLin_appendRightLin M hik g₁ (dBarCell M c) rest (dBarCell_nil M c),
      R.add_comm (R.mul (signUnit R rest.deg) (appendRightLin M (mergeHeadCell M hik g₁ c) rest q)) _,
      ← R.add_assoc]
  unfold extLin2
  have hsum : sumList R (allCellPaths M k j) (fun p => R.mul (f p) (applyPrepend M hik g₁ (dLeib M (dBarCell M)) p q)) =
      sumList R (allCellPaths M k j) (fun p =>
        R.add
          (R.mul (f p) (prependGenLin M hik g₁ (dLeib M (dBarCell M) p) q))
          (R.mul (f p) (mergeHeadPath M hik g₁ p q))) := by
    apply sumList_congr; intro p _
    cases p with
    | nil _ =>
      change R.mul (f (.nil k)) R.zero =
        R.add (R.mul (f (.nil k)) (prependGenLin M hik g₁ linZero q)) (R.mul (f (.nil k)) R.zero)
      rw [prependGenLin_zero, ring_mul_zero, R.zero_add]
    | cons c rest => dsimp only [applyPrepend]; rw [hstep c rest, R.left_distrib]
  rw [hsum, sumList_add]
  have hL : sumList R (allCellPaths M k j) (fun p => R.mul (f p) (prependGenLin M hik g₁ (dLeib M (dBarCell M) p) q)) =
      prependGenLin M hik g₁ (extLin M (dLeib M (dBarCell M)) f) q := by
    unfold prependGenLin extLin
    have s1 : sumList R (allCellPaths M k j) (fun p =>
        R.mul (f p) (sumList R (allCellPaths M k j) (fun r =>
          R.mul (dLeib M (dBarCell M) p r) (prependGenBasis M hik g₁ r q)))) =
        sumList R (allCellPaths M k j) (fun p =>
          sumList R (allCellPaths M k j) (fun r =>
            R.mul (R.mul (f p) (dLeib M (dBarCell M) p r)) (prependGenBasis M hik g₁ r q))) := by
      apply sumList_congr; intro p _
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _; exact (R.mul_assoc _ _ _).symm
    rw [s1, sumList_swap]
    apply sumList_congr; intro r _
    rw [sumList_mul_right]
  rw [hL]

private theorem mergeHeadPath_cons_single {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g₁ : M.Gen i k) (c : BarCell M k j) (q : CellPath M i j) :
    mergeHeadPath M hik g₁ (.cons c (.nil j)) q = mergeHeadCell M hik g₁ c q := by
  change R.mul (signUnit R 0) (appendRightLin M (mergeHeadCell M hik g₁ c) (.nil j) q) = _
  rw [show signUnit R 0 = R.one from rfl, R.one_mul, appendRightLin_nil]

private theorem appendRightLin_mergeHeadCell_cons {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l m j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (g₁ : M.Gen i k) (g₂ : M.Gen k l)
    (c' : BarCell M l m) (r' : CellPath M m j) (q : CellPath M i j) :
    appendRightLin M (mergeHeadCell M hik g₁ (.cons hkl g₂ c')) r' q =
      sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ c').deg - 1)) (M.compCoeff g₁ g₂ u))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) u c') r') q)) := by
  unfold mergeHeadCell appendRightLin
  have s2 : sumList R (allCellPaths M i m) (fun p₁ =>
      R.mul (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ c').deg - 1)) (M.compCoeff g₁ g₂ u))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m)) p₁)))
        (basisPath M (cellPathAppend p₁ r') q)) =
      sumList R (allCellPaths M i m) (fun p₁ =>
        sumList R (M.genList i l) (fun u =>
          R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ c').deg - 1)) (M.compCoeff g₁ g₂ u))
            (R.mul (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m)) p₁)
              (basisPath M (cellPathAppend p₁ r') q)))) := by
    apply sumList_congr; intro p₁ _
    rw [← sumList_mul_right]
    apply sumList_congr; intro u _; exact R.mul_assoc _ _ _
  rw [s2, sumList_swap]
  apply sumList_congr; intro u _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i m)
    (mem_allCellPaths M (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m)))]
  · unfold basisPath
    cases decEqCellPath M (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m))
        (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m)) with
    | isTrue _ => rw [R.one_mul]; rfl
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (.cons (.cons (Nat.lt_trans hik hkl) u c') (.nil m)) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem extLin_mergeHead_prependGen {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (g₁ : M.Gen i k) (g₂ : M.Gen k l)
    (rest : BarCell M l j) (q : CellPath M i j) :
    extLin2 M (mergeHeadPath M hik g₁) (prependGenLin M hkl g₂ (dBarCell M rest)) q =
      R.neg (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
          (prependGenLin M (Nat.lt_trans hik hkl) u (dBarCell M rest) q))) := by
  rw [extLin2_prependGenLin, ← sumList_neg]
  have hRHS : sumList R (M.genList i l) (fun u =>
      R.neg (R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
        (prependGenLin M (Nat.lt_trans hik hkl) u (dBarCell M rest) q))) =
      sumList R (allCellPaths M l j) (fun p' =>
        R.mul (dBarCell M rest p')
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u))
              (prependGenBasis M (Nat.lt_trans hik hkl) u p' q)))) := by
    have s1 : sumList R (M.genList i l) (fun u =>
        R.neg (R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
          (prependGenLin M (Nat.lt_trans hik hkl) u (dBarCell M rest) q))) =
        sumList R (M.genList i l) (fun u =>
          sumList R (allCellPaths M l j) (fun p' =>
            R.mul (dBarCell M rest p')
              (R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u))
                (prependGenBasis M (Nat.lt_trans hik hkl) u p' q)))) := by
      apply sumList_congr; intro u _
      unfold prependGenLin
      rw [← ring_neg_mul, ← ring_neg_mul, ← sumList_mul_left]
      apply sumList_congr; intro p' _
      rw [← R.mul_assoc, R.mul_comm _ (dBarCell M rest p'), R.mul_assoc]
    rw [s1, sumList_swap]
    apply sumList_congr; intro p' _
    rw [sumList_mul_left]
  rw [hRHS]
  unfold extLin2
  apply sumList_congr; intro p' _
  cases p' with
  | nil _ =>
    change R.mul (dBarCell M rest (.nil l)) R.zero =
      R.mul (dBarCell M rest (.nil l)) (sumList R (M.genList i l) (fun u => R.mul _ R.zero))
    rw [ring_mul_zero]
    symm
    have hz : sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u)) R.zero) = R.zero := by
      apply sumList_eq_zero_of_all; intro u _; exact ring_mul_zero R _
    rw [hz, ring_mul_zero]
  | cons c' r' =>
    by_cases hp' : (CellPath.cons c' r').deg = rest.deg + 1
    · congr 1
      change R.mul (signUnit R r'.deg) (appendRightLin M (mergeHeadCell M hik g₁ (.cons hkl g₂ c')) r' q) = _
      rw [appendRightLin_mergeHeadCell_cons, ← sumList_mul_left]
      apply sumList_congr; intro u _
      dsimp only [prependGenBasis]
      rw [← R.mul_assoc, ← R.mul_assoc]
      have hsg : R.mul (signUnit R r'.deg) (signUnit R ((BarCell.cons hkl g₂ c').deg - 1)) =
          R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) := by
        rw [← signUnit_add]
        have hdeg_eq : r'.deg + ((BarCell.cons hkl g₂ c').deg - 1) =
            ((BarCell.cons hkl g₂ rest).deg - 1) + 1 := by
          change r'.deg + (((M.genDeg g₂ - 1) + c'.deg) - 1) =
            (((M.genDeg g₂ - 1) + rest.deg) - 1) + 1
          have hcr : c'.deg + r'.deg = rest.deg + 1 := hp'
          rw [Int.add_sub_assoc, Int.add_left_comm r'.deg (M.genDeg g₂ - 1),
            ← Int.add_sub_assoc r'.deg c'.deg 1, Int.add_comm r'.deg c'.deg, hcr,
            Int.add_sub_cancel, Int.sub_add_cancel]
        rw [hdeg_eq, signUnit_add_one]
      rw [hsg]
    · rw [dBarCell_deg M rest (.cons c' r') hp', ring_zero_mul, ring_zero_mul]

private theorem dBar_dBar_assoc_single {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (hlj : l.val < j.val)
    (g₁ : M.Gen i k) (g₂ : M.Gen k l) (g₃ : M.Gen l j) (q : CellPath M i j) :
    R.add
      (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (M.compCoeff g₁ g₂ u))
          (mergeHeadCell M (Nat.lt_trans hik hkl) u (.single hlj g₃) q)))
      (extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.single hlj g₃)) q) = R.zero := by
  have hP1 : sumList R (M.genList i l) (fun u =>
      R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (M.compCoeff g₁ g₂ u))
        (mergeHeadCell M (Nat.lt_trans hik hkl) u (.single hlj g₃) q)) =
      sumList R (M.genList i j) (fun h =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1)))
          (R.mul (sumList R (M.genList i l) (fun u => R.mul (M.compCoeff g₁ g₂ u) (M.compCoeff u g₃ h)))
            (basisPath M (.cons (.single (Nat.lt_trans hik (Nat.lt_trans hkl hlj)) h) (.nil j)) q))) := by
    unfold mergeHeadCell
    have s1 : sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (M.compCoeff g₁ g₂ u))
          (sumList R (M.genList i j) (fun h =>
            R.mul (R.mul (signUnit R (M.genDeg g₃ - 1)) (M.compCoeff u g₃ h))
              (basisPath M (.cons (.single (Nat.lt_trans (Nat.lt_trans hik hkl) hlj) h) (.nil j)) q)))) =
        sumList R (M.genList i l) (fun u =>
          sumList R (M.genList i j) (fun h =>
            R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1)))
              (R.mul (R.mul (M.compCoeff g₁ g₂ u) (M.compCoeff u g₃ h))
                (basisPath M (.cons (.single (Nat.lt_trans hik (Nat.lt_trans hkl hlj)) h) (.nil j)) q)))) := by
      apply sumList_congr; intro u _
      rw [← sumList_mul_left]
      apply sumList_congr; intro h _
      rw [← R.mul_assoc, ← R.mul_assoc,
        R.mul_assoc (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (M.compCoeff g₁ g₂ u),
        R.mul_comm (M.compCoeff g₁ g₂ u) (signUnit R (M.genDeg g₃ - 1)),
        ← R.mul_assoc (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)),
        R.mul_assoc (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1))),
        R.mul_assoc (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1)))]
    rw [s1, sumList_swap]
    apply sumList_congr; intro h _
    rw [sumList_mul_left, sumList_mul_right]
  have hP2 : extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.single hlj g₃)) q =
      sumList R (M.genList i j) (fun h =>
        R.mul (R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1))))
          (R.mul (sumList R (M.genList k j) (fun v => R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v h)))
            (basisPath M (.cons (.single (Nat.lt_trans hik (Nat.lt_trans hkl hlj)) h) (.nil j)) q))) := by
    have s1 : extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.single hlj g₃)) q =
        sumList R (M.genList k j) (fun v =>
          R.mul (R.mul (signUnit R (M.genDeg g₃ - 1)) (M.compCoeff g₂ g₃ v))
            (mergeHeadCell M hik g₁ (.single (Nat.lt_trans hkl hlj) v) q)) := by
      unfold mergeHeadCell
      rw [extLin2_sumList]
      apply sumList_congr; intro v _
      rw [extLin2_smul, extLin2_basis, mergeHeadPath_cons_single]; rfl
    rw [s1]
    unfold mergeHeadCell
    have s3 : sumList R (M.genList k j) (fun v =>
        R.mul (R.mul (signUnit R (M.genDeg g₃ - 1)) (M.compCoeff g₂ g₃ v))
          (sumList R (M.genList i j) (fun h =>
            R.mul (R.mul (signUnit R (M.genDeg v - 1)) (M.compCoeff g₁ v h))
              (basisPath M (.cons (.single (Nat.lt_trans hik (Nat.lt_trans hkl hlj)) h) (.nil j)) q)))) =
        sumList R (M.genList k j) (fun v =>
          sumList R (M.genList i j) (fun h =>
            R.mul (R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1))))
              (R.mul (R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v h))
                (basisPath M (.cons (.single (Nat.lt_trans hik (Nat.lt_trans hkl hlj)) h) (.nil j)) q)))) := by
      apply sumList_congr; intro v _
      rw [← sumList_mul_left]
      apply sumList_congr; intro h _
      by_cases hv : M.genDeg v = M.genDeg g₂ + M.genDeg g₃
      · have hsg : R.mul (signUnit R (M.genDeg g₃ - 1)) (signUnit R (M.genDeg v - 1)) =
            R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)) (signUnit R (M.genDeg g₃ - 1))) := by
          rw [hv, R.mul_comm (signUnit R ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1)), ← ring_mul_neg]
          congr 1
          have hdeq : M.genDeg g₂ + M.genDeg g₃ - 1 = ((BarCell.cons hkl g₂ (.single hlj g₃)).deg - 1) + 1 := by
            change M.genDeg g₂ + M.genDeg g₃ - 1 = (((M.genDeg g₂ - 1) + M.genDeg g₃) - 1) + 1
            rw [Int.sub_add_cancel, Int.add_comm (M.genDeg g₂), Int.add_sub_assoc, Int.add_comm]
          rw [hdeq, signUnit_add_one]
        rw [← R.mul_assoc, ← R.mul_assoc,
          R.mul_assoc (signUnit R (M.genDeg g₃ - 1)) (M.compCoeff g₂ g₃ v),
          R.mul_comm (M.compCoeff g₂ g₃ v) (signUnit R (M.genDeg v - 1)),
          ← R.mul_assoc (signUnit R (M.genDeg g₃ - 1)), hsg,
          R.mul_assoc (R.neg _), R.mul_assoc (R.neg _)]
      · rw [M.compCoeff_deg g₂ g₃ v hv, ring_mul_zero, ring_zero_mul, ring_zero_mul, ring_zero_mul, ring_mul_zero]
    rw [s3, sumList_swap]
    apply sumList_congr; intro h _
    rw [sumList_mul_left, sumList_mul_right]
  rw [hP1, hP2, ← sumList_add]
  apply sumList_eq_zero_of_all; intro h _
  rw [M.compCoeff_assoc g₁ g₂ g₃ h, ← R.right_distrib, R.add_comm, R.add_left_neg, ring_zero_mul]

private theorem dBar_dBar_assoc_cons {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l m j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (hlm : l.val < m.val)
    (g₁ : M.Gen i k) (g₂ : M.Gen k l) (g₃ : M.Gen l m) (rest' : BarCell M m j) (q : CellPath M i j) :
    R.add
      (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)) (M.compCoeff g₁ g₂ u))
          (mergeHeadCell M (Nat.lt_trans hik hkl) u (.cons hlm g₃ rest') q)))
      (extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.cons hlm g₃ rest')) q) = R.zero := by
  have hP1 : sumList R (M.genList i l) (fun u =>
      R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)) (M.compCoeff g₁ g₂ u))
        (mergeHeadCell M (Nat.lt_trans hik hkl) u (.cons hlm g₃ rest') q)) =
      sumList R (M.genList i m) (fun h =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
          (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)))
          (R.mul (sumList R (M.genList i l) (fun u => R.mul (M.compCoeff g₁ g₂ u) (M.compCoeff u g₃ h)))
            (basisPath M (.cons (.cons (Nat.lt_trans hik (Nat.lt_trans hkl hlm)) h rest') (.nil j)) q))) := by
    unfold mergeHeadCell
    have s1 : sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)) (M.compCoeff g₁ g₂ u))
          (sumList R (M.genList i m) (fun h =>
            R.mul (R.mul (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)) (M.compCoeff u g₃ h))
              (basisPath M (.cons (.cons (Nat.lt_trans (Nat.lt_trans hik hkl) hlm) h rest') (.nil j)) q)))) =
        sumList R (M.genList i l) (fun u =>
          sumList R (M.genList i m) (fun h =>
            R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
              (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)))
              (R.mul (R.mul (M.compCoeff g₁ g₂ u) (M.compCoeff u g₃ h))
                (basisPath M (.cons (.cons (Nat.lt_trans hik (Nat.lt_trans hkl hlm)) h rest') (.nil j)) q)))) := by
      apply sumList_congr; intro u _
      rw [← sumList_mul_left]
      apply sumList_congr; intro h _
      rw [← R.mul_assoc, ← R.mul_assoc,
        R.mul_assoc (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)) (M.compCoeff g₁ g₂ u),
        R.mul_comm (M.compCoeff g₁ g₂ u) (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)),
        ← R.mul_assoc (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)),
        R.mul_assoc (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
          (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1))),
        R.mul_assoc (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
          (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)))]
    rw [s1, sumList_swap]
    apply sumList_congr; intro h _
    rw [sumList_mul_left, sumList_mul_right]
  have hP2 : extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.cons hlm g₃ rest')) q =
      sumList R (M.genList i m) (fun h =>
        R.mul (R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
          (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1))))
          (R.mul (sumList R (M.genList k m) (fun v => R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v h)))
            (basisPath M (.cons (.cons (Nat.lt_trans hik (Nat.lt_trans hkl hlm)) h rest') (.nil j)) q))) := by
    have s1 : extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ (.cons hlm g₃ rest')) q =
        sumList R (M.genList k m) (fun v =>
          R.mul (R.mul (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)) (M.compCoeff g₂ g₃ v))
            (mergeHeadCell M hik g₁ (.cons (Nat.lt_trans hkl hlm) v rest') q)) := by
      unfold mergeHeadCell
      rw [extLin2_sumList]
      apply sumList_congr; intro v _
      rw [extLin2_smul, extLin2_basis, mergeHeadPath_cons_single]; rfl
    rw [s1]
    unfold mergeHeadCell
    have s3 : sumList R (M.genList k m) (fun v =>
        R.mul (R.mul (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)) (M.compCoeff g₂ g₃ v))
          (sumList R (M.genList i m) (fun h =>
            R.mul (R.mul (signUnit R ((BarCell.cons (Nat.lt_trans hkl hlm) v rest').deg - 1)) (M.compCoeff g₁ v h))
              (basisPath M (.cons (.cons (Nat.lt_trans hik (Nat.lt_trans hkl hlm)) h rest') (.nil j)) q)))) =
        sumList R (M.genList k m) (fun v =>
          sumList R (M.genList i m) (fun h =>
            R.mul (R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
              (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1))))
              (R.mul (R.mul (M.compCoeff g₂ g₃ v) (M.compCoeff g₁ v h))
                (basisPath M (.cons (.cons (Nat.lt_trans hik (Nat.lt_trans hkl hlm)) h rest') (.nil j)) q)))) := by
      apply sumList_congr; intro v _
      rw [← sumList_mul_left]
      apply sumList_congr; intro h _
      by_cases hv : M.genDeg v = M.genDeg g₂ + M.genDeg g₃
      · have hsg : R.mul (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1))
            (signUnit R ((BarCell.cons (Nat.lt_trans hkl hlm) v rest').deg - 1)) =
            R.neg (R.mul (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1))
              (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1))) := by
          rw [R.mul_comm (signUnit R ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1)), ← ring_mul_neg]
          congr 1
          have hdeq : (BarCell.cons (Nat.lt_trans hkl hlm) v rest').deg - 1 =
              ((BarCell.cons hkl g₂ (.cons hlm g₃ rest')).deg - 1) + 1 := by
            change ((M.genDeg v - 1) + rest'.deg) - 1 =
              (((M.genDeg g₂ - 1) + ((M.genDeg g₃ - 1) + rest'.deg)) - 1) + 1
            rw [hv, Int.sub_add_cancel]
            have hsub : (M.genDeg g₂ + M.genDeg g₃ - 1) = (M.genDeg g₂ - 1) + (M.genDeg g₃ - 1) + 1 := by
              rw [Int.add_right_comm (M.genDeg g₂ - 1) (M.genDeg g₃ - 1) 1,
                Int.sub_add_cancel, Int.add_sub_assoc]
            rw [hsub, Int.add_right_comm _ 1 rest'.deg, Int.add_sub_cancel, Int.add_assoc (M.genDeg g₂ - 1)]
          rw [hdeq, signUnit_add_one]
        rw [← R.mul_assoc, ← R.mul_assoc,
          R.mul_assoc (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)) (M.compCoeff g₂ g₃ v),
          R.mul_comm (M.compCoeff g₂ g₃ v) (signUnit R ((BarCell.cons (Nat.lt_trans hkl hlm) v rest').deg - 1)),
          ← R.mul_assoc (signUnit R ((BarCell.cons hlm g₃ rest').deg - 1)), hsg,
          R.mul_assoc (R.neg _), R.mul_assoc (R.neg _)]
      · rw [M.compCoeff_deg g₂ g₃ v hv, ring_mul_zero, ring_zero_mul, ring_zero_mul, ring_zero_mul, ring_mul_zero]
    rw [s3, sumList_swap]
    apply sumList_congr; intro h _
    rw [sumList_mul_left, sumList_mul_right]
  rw [hP1, hP2, ← sumList_add]
  apply sumList_eq_zero_of_all; intro h _
  rw [M.compCoeff_assoc g₁ g₂ g₃ h, ← R.right_distrib, R.add_comm, R.add_left_neg, ring_zero_mul]

private theorem dBar_dBar_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      extLin M (dLeib M (dBarCell M)) (dBarCell M c) q = R.zero
  | _, _, .single _ _, q => extLin_zero M _ q
  | _, _, .cons _ _ (.single _ _), q => by
    change extLin M (dLeib M (dBarCell M)) (fun p => sumList R (M.genList _ _) (fun h =>
      R.mul _ (basisPath M (.cons (.single _ h) (.nil _)) p))) q = R.zero
    rw [extLin_sumList]
    apply sumList_eq_zero_of_all; intro h _
    rw [extLin_smul, extLin_basis, dLeib_single_cell]
    exact ring_mul_zero R _
  | i, j, .cons (k := k) hik g₁ (.cons (k := l) hkl g₂ rest), q => by
    rw [show extLin M (dLeib M (dBarCell M)) (dBarCell M (.cons hik g₁ (.cons hkl g₂ rest))) q =
      R.add
        (extLin M (dLeib M (dBarCell M)) (mergeHeadCell M hik g₁ (.cons hkl g₂ rest)) q)
        (extLin M (dLeib M (dBarCell M)) (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest))) q) by
      change extLin M (dLeib M (dBarCell M)) (linAdd (mergeHeadCell M hik g₁ (.cons hkl g₂ rest))
        (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)))) q = _
      exact extLin_add M _ _ _ q]
    rw [extLin_dBar_prependGenLin]
    have hIH : prependGenLin M hik g₁ (extLin M (dLeib M (dBarCell M)) (dBarCell M (.cons hkl g₂ rest))) q = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p _
      rw [dBar_dBar_cell M (.cons hkl g₂ rest) p, ring_zero_mul]
    rw [hIH, R.zero_add]
    have hT1 : extLin M (dLeib M (dBarCell M)) (mergeHeadCell M hik g₁ (.cons hkl g₂ rest)) q =
        R.add
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
              (mergeHeadCell M (Nat.lt_trans hik hkl) u rest q)))
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
              (prependGenLin M (Nat.lt_trans hik hkl) u (dBarCell M rest) q))) := by
      unfold mergeHeadCell
      rw [extLin_sumList, ← sumList_add]
      apply sumList_congr; intro u _
      rw [extLin_smul, extLin_basis, dLeib_single_cell, dBarCell_cons_eq, R.left_distrib]; rfl
    have hT2 : extLin2 M (mergeHeadPath M hik g₁) (dBarCell M (.cons hkl g₂ rest)) q =
        R.add
          (extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ rest) q)
          (extLin2 M (mergeHeadPath M hik g₁) (prependGenLin M hkl g₂ (dBarCell M rest)) q) := by
      rw [← extLin2_add]
      unfold extLin2 linAdd
      apply sumList_congr; intro p _; rw [dBarCell_cons_eq]
    rw [hT1, hT2, extLin_mergeHead_prependGen]
    have hre : ∀ (a₁ b₁ a₂ : R.Carrier),
        R.add (R.add a₁ b₁) (R.add a₂ (R.neg b₁)) = R.add (R.add a₁ a₂) (R.add b₁ (R.neg b₁)) := by
      intro a₁ b₁ a₂
      rw [R.add_assoc a₁ b₁ _, ← R.add_assoc b₁ a₂ (R.neg b₁), R.add_comm b₁ a₂,
        R.add_assoc a₂ b₁ (R.neg b₁), ← R.add_assoc a₁ a₂ _]
    rw [hre]
    have hAssoc : R.add
        (sumList R (M.genList i l) (fun u =>
          R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
            (mergeHeadCell M (Nat.lt_trans hik hkl) u rest q)))
        (extLin2 M (mergeHeadPath M hik g₁) (mergeHeadCell M hkl g₂ rest) q) = R.zero := by
      cases rest with
      | single hlj g₃ => exact dBar_dBar_assoc_single M hik hkl hlj g₁ g₂ g₃ q
      | cons hlm g₃ rest' => exact dBar_dBar_assoc_cons M hik hkl hlm g₁ g₂ g₃ rest' q
    rw [hAssoc, R.add_comm _ (R.neg _), R.add_left_neg, R.zero_add]

/-! ### Section 7c: Anticommutation `DP + PD = 0`, `dTotal² = 0`, and `barCobarDG` -/

private theorem extLin_mergeHead_prependGen_of_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (g₁ : M.Gen i k) (g₂ : M.Gen k l)
    (rest : BarCell M l j) (f : CellPath M l j → R.Carrier)
    (hf_deg : ∀ p, p.deg ≠ rest.deg + 1 → f p = R.zero) (q : CellPath M i j) :
    extLin2 M (mergeHeadPath M hik g₁) (prependGenLin M hkl g₂ f) q =
      R.neg (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
          (prependGenLin M (Nat.lt_trans hik hkl) u f q))) := by
  rw [extLin2_prependGenLin, ← sumList_neg]
  have hRHS : sumList R (M.genList i l) (fun u =>
      R.neg (R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
        (prependGenLin M (Nat.lt_trans hik hkl) u f q))) =
      sumList R (allCellPaths M l j) (fun p' =>
        R.mul (f p')
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u))
              (prependGenBasis M (Nat.lt_trans hik hkl) u p' q)))) := by
    have s1 : sumList R (M.genList i l) (fun u =>
        R.neg (R.mul (R.mul (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) (M.compCoeff g₁ g₂ u))
          (prependGenLin M (Nat.lt_trans hik hkl) u f q))) =
        sumList R (M.genList i l) (fun u =>
          sumList R (allCellPaths M l j) (fun p' =>
            R.mul (f p')
              (R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u))
                (prependGenBasis M (Nat.lt_trans hik hkl) u p' q)))) := by
      apply sumList_congr; intro u _
      unfold prependGenLin
      rw [← ring_neg_mul, ← ring_neg_mul, ← sumList_mul_left]
      apply sumList_congr; intro p' _
      rw [← R.mul_assoc, R.mul_comm _ (f p'), R.mul_assoc]
    rw [s1, sumList_swap]
    apply sumList_congr; intro p' _
    rw [sumList_mul_left]
  rw [hRHS]
  unfold extLin2
  apply sumList_congr; intro p' _
  cases p' with
  | nil _ =>
    change R.mul (f (.nil l)) R.zero =
      R.mul (f (.nil l)) (sumList R (M.genList i l) (fun u => R.mul _ R.zero))
    rw [ring_mul_zero]
    symm
    have hz : sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1))) (M.compCoeff g₁ g₂ u)) R.zero) = R.zero := by
      apply sumList_eq_zero_of_all; intro u _; exact ring_mul_zero R _
    rw [hz, ring_mul_zero]
  | cons c' r' =>
    by_cases hp' : (CellPath.cons c' r').deg = rest.deg + 1
    · congr 1
      change R.mul (signUnit R r'.deg) (appendRightLin M (mergeHeadCell M hik g₁ (.cons hkl g₂ c')) r' q) = _
      rw [appendRightLin_mergeHeadCell_cons, ← sumList_mul_left]
      apply sumList_congr; intro u _
      dsimp only [prependGenBasis]
      rw [← R.mul_assoc, ← R.mul_assoc]
      have hsg : R.mul (signUnit R r'.deg) (signUnit R ((BarCell.cons hkl g₂ c').deg - 1)) =
          R.neg (signUnit R ((BarCell.cons hkl g₂ rest).deg - 1)) := by
        rw [← signUnit_add]
        have hdeg_eq : r'.deg + ((BarCell.cons hkl g₂ c').deg - 1) =
            ((BarCell.cons hkl g₂ rest).deg - 1) + 1 := by
          change r'.deg + (((M.genDeg g₂ - 1) + c'.deg) - 1) =
            (((M.genDeg g₂ - 1) + rest.deg) - 1) + 1
          have hcr : c'.deg + r'.deg = rest.deg + 1 := hp'
          rw [Int.add_sub_assoc, Int.add_left_comm r'.deg (M.genDeg g₂ - 1),
            ← Int.add_sub_assoc r'.deg c'.deg 1, Int.add_comm r'.deg c'.deg, hcr,
            Int.add_sub_cancel, Int.sub_add_cancel]
        rw [hdeg_eq, signUnit_add_one]
      rw [hsg]
    · rw [hf_deg (.cons c' r') hp', ring_zero_mul, ring_zero_mul]

private theorem appendRightLin_mergeHeadCell_single {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (hik : i.val < k.val) (hkl : k.val < l.val) (g₁ : M.Gen i k) (g₂ : M.Gen k l)
    (r' : CellPath M l j) (q : CellPath M i j) :
    appendRightLin M (mergeHeadCell M hik g₁ (.single hkl g₂)) r' q =
      sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ u))
          (basisPath M (.cons (.single (Nat.lt_trans hik hkl) u) r') q)) := by
  unfold mergeHeadCell appendRightLin
  have s2 : sumList R (allCellPaths M i l) (fun p₁ =>
      R.mul (sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ u))
          (basisPath M (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l)) p₁)))
        (basisPath M (cellPathAppend p₁ r') q)) =
      sumList R (allCellPaths M i l) (fun p₁ =>
        sumList R (M.genList i l) (fun u =>
          R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ u))
            (R.mul (basisPath M (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l)) p₁)
              (basisPath M (cellPathAppend p₁ r') q)))) := by
    apply sumList_congr; intro p₁ _
    rw [← sumList_mul_right]
    apply sumList_congr; intro u _; exact R.mul_assoc _ _ _
  rw [s2, sumList_swap]
  apply sumList_congr; intro u _
  rw [sumList_mul_left]
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i l)
    (mem_allCellPaths M (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l)))]
  · unfold basisPath
    cases decEqCellPath M (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l))
        (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l)) with
    | isTrue _ => rw [R.one_mul]; rfl
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (.cons (.single (Nat.lt_trans hik hkl) u) (.nil l)) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem dCobar_dBar_anticomm_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      R.add (extLin M (dLeib M (dCobarCell M)) (dBarCell M c) q)
            (extLin M (dLeib M (dBarCell M)) (dCobarCell M c) q) = R.zero
  | _, _, .single _ _, q => by
    change R.add (extLin M _ linZero q) (extLin M _ linZero q) = R.zero
    rw [extLin_zero, extLin_zero, R.zero_add]
  | i, j, .cons (k := k) hik g₁ (.single hkj g₂), q => by
    have h1 : extLin M (dLeib M (dCobarCell M)) (dBarCell M (.cons hik g₁ (.single hkj g₂))) q = R.zero := by
      change extLin M (dLeib M (dCobarCell M)) (fun p => sumList R (M.genList i j) (fun h =>
        R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ h))
          (basisPath M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) p))) q = R.zero
      rw [extLin_sumList]
      apply sumList_eq_zero_of_all; intro h _
      rw [extLin_smul, extLin_basis, dLeib_single_cell]
      exact ring_mul_zero R _
    have h2 : extLin M (dLeib M (dBarCell M)) (dCobarCell M (.cons hik g₁ (.single hkj g₂))) q = R.zero := by
      change extLin M (dLeib M (dBarCell M)) (linAdd
        (linSmul (signUnit R (BarCell.single hkj g₂).deg)
          (basisPath M (.cons (.single hik g₁) (.cons (.single hkj g₂) (.nil j)))))
        (prependGenLin M hik g₁ linZero)) q = R.zero
      rw [extLin_add, extLin_smul, extLin_basis,
        show prependGenLin M hik g₁ linZero = linZero from funext (prependGenLin_zero M hik g₁),
        extLin_zero, R.add_zero]
      have hd : dLeib M (dBarCell M) (.cons (.single hik g₁) (.cons (.single hkj g₂) (.nil j))) q = R.zero := by
        change R.add
          (appendLeftLin M (.cons (.single hik g₁) (.nil k))
            (dLeib M (dBarCell M) (.cons (.single hkj g₂) (.nil j))) q)
          (R.mul (signUnit R _) (appendRightLin M linZero (.cons (.single hkj g₂) (.nil j)) q)) = R.zero
        rw [appendRightLin_zero, ring_mul_zero, R.add_zero]
        have hinner : dLeib M (dBarCell M) (.cons (.single hkj g₂) (.nil j)) = linZero :=
          funext (dLeib_single_cell M (dBarCell M) (.single hkj g₂))
        rw [hinner, appendLeftLin_zero]
      rw [hd, ring_mul_zero]
    rw [h1, h2, R.zero_add]
  | i, j, .cons (k := k) hik g₁ (.cons (k := l) hkl g₂ rest), q => by
    let c₂ : BarCell M k j := .cons hkl g₂ rest
    have hDP : extLin M (dLeib M (dCobarCell M)) (dBarCell M (.cons hik g₁ c₂)) q =
        R.add
          (extLin M (dLeib M (dCobarCell M)) (mergeHeadCell M hik g₁ c₂) q)
          (R.add
            (prependGenLin M hik g₁ (extLin M (dLeib M (dCobarCell M)) (dBarCell M c₂)) q)
            (R.mul (signUnit R (c₂.deg + 1)) (appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dBarCell M c₂) q))) := by
      rw [show extLin M (dLeib M (dCobarCell M)) (dBarCell M (.cons hik g₁ c₂)) q =
        R.add
          (extLin M (dLeib M (dCobarCell M)) (mergeHeadCell M hik g₁ c₂) q)
          (extLin M (dLeib M (dCobarCell M)) (prependGenLin M hik g₁ (dBarCell M c₂)) q) by
        change extLin M (dLeib M (dCobarCell M))
          (linAdd (mergeHeadCell M hik g₁ c₂) (prependGenLin M hik g₁ (dBarCell M c₂))) q = _
        exact extLin_add M _ _ _ q]
      rw [extLin_dCobar_prependGenLin M hik g₁ (dBarCell M c₂) (c₂.deg + 1)
        (dBarCell_deg M c₂) (dBarCell_nil M c₂) q]
    have hPD : extLin M (dLeib M (dBarCell M)) (dCobarCell M (.cons hik g₁ c₂)) q =
        R.add
          (R.mul (signUnit R c₂.deg) (appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dBarCell M c₂) q))
          (R.add
            (prependGenLin M hik g₁ (extLin M (dLeib M (dBarCell M)) (dCobarCell M c₂)) q)
            (extLin2 M (mergeHeadPath M hik g₁) (dCobarCell M c₂) q)) := by
      change extLin M (dLeib M (dBarCell M))
        (linAdd
          (linSmul (signUnit R c₂.deg) (basisPath M (.cons (.single hik g₁) (.cons c₂ (.nil j)))))
          (prependGenLin M hik g₁ (dCobarCell M c₂))) q = _
      rw [extLin_add, extLin_smul, extLin_basis, extLin_dBar_prependGenLin]
      have hterm1 : dLeib M (dBarCell M) (.cons (.single hik g₁) (.cons c₂ (.nil j))) q =
          appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dBarCell M c₂) q := by
        change R.add
          (appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dLeib M (dBarCell M) (.cons c₂ (.nil j))) q)
          (R.mul (signUnit R _) (appendRightLin M linZero (.cons c₂ (.nil j)) q)) = _
        rw [appendRightLin_zero, ring_mul_zero, R.add_zero]
        unfold appendLeftLin
        apply sumList_congr; intro p _; rw [dLeib_single_cell]
      rw [hterm1]
    -- Expand D(mergeHeadCell g₁ c₂) = A₁ + B₁
    have hT1 : extLin M (dLeib M (dCobarCell M)) (mergeHeadCell M hik g₁ c₂) q =
        R.add
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R (c₂.deg - 1)) (M.compCoeff g₁ g₂ u))
              (R.mul (signUnit R rest.deg)
                (basisPath M (.cons (.single (Nat.lt_trans hik hkl) u) (.cons rest (.nil j))) q))))
          (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R (c₂.deg - 1)) (M.compCoeff g₁ g₂ u))
              (prependGenLin M (Nat.lt_trans hik hkl) u (dCobarCell M rest) q))) := by
      change extLin M (dLeib M (dCobarCell M)) (fun p => sumList R (M.genList i l) (fun u =>
        R.mul (R.mul (signUnit R (c₂.deg - 1)) (M.compCoeff g₁ g₂ u))
          (basisPath M (.cons (.cons (Nat.lt_trans hik hkl) u rest) (.nil j)) p))) q = _
      rw [extLin_sumList, ← sumList_add]
      apply sumList_congr; intro u _
      rw [extLin_smul, extLin_basis, dLeib_single_cell]
      change R.mul _ (R.add _ _) = _
      rw [R.left_distrib]
    -- Expand extLin2 (mergeHeadPath g₁) (dCobarCell c₂) = (-A₁) + (-B₁)
    have hT2 : extLin2 M (mergeHeadPath M hik g₁) (dCobarCell M c₂) q =
        R.add
          (R.neg (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R (c₂.deg - 1)) (M.compCoeff g₁ g₂ u))
              (R.mul (signUnit R rest.deg)
                (basisPath M (.cons (.single (Nat.lt_trans hik hkl) u) (.cons rest (.nil j))) q)))))
          (R.neg (sumList R (M.genList i l) (fun u =>
            R.mul (R.mul (signUnit R (c₂.deg - 1)) (M.compCoeff g₁ g₂ u))
              (prependGenLin M (Nat.lt_trans hik hkl) u (dCobarCell M rest) q)))) := by
      change extLin2 M (mergeHeadPath M hik g₁)
        (linAdd
          (linSmul (signUnit R rest.deg) (basisPath M (.cons (.single hkl g₂) (.cons rest (.nil j)))))
          (prependGenLin M hkl g₂ (dCobarCell M rest))) q = _
      rw [extLin2_add, extLin2_smul, extLin2_basis,
        extLin_mergeHead_prependGen_of_deg M hik hkl g₁ g₂ rest (dCobarCell M rest) (dCobarCell_deg M rest) q]
      congr 1
      change R.mul (signUnit R rest.deg)
        (R.mul (signUnit R (rest.deg + 0))
          (appendRightLin M (mergeHeadCell M hik g₁ (.single hkl g₂)) (.cons rest (.nil j)) q)) = _
      rw [Int.add_zero, ← R.mul_assoc, signUnit_mul_self, R.one_mul,
        appendRightLin_mergeHeadCell_single, ← sumList_neg]
      apply sumList_congr; intro u _
      have hsg : signUnit R (M.genDeg g₂ - 1) =
          R.neg (R.mul (signUnit R (c₂.deg - 1)) (signUnit R rest.deg)) := by
        symm
        rw [← signUnit_add]
        have hdeq : (c₂.deg - 1) + rest.deg = ((M.genDeg g₂ - 1) + (rest.deg + rest.deg)) - 1 := by
          change (((M.genDeg g₂ - 1) + rest.deg) - 1) + rest.deg = _
          rw [Int.add_comm (((M.genDeg g₂ - 1) + rest.deg) - 1) rest.deg,
            Int.add_sub_assoc, Int.add_left_comm rest.deg (M.genDeg g₂ - 1),
            ← Int.add_sub_assoc rest.deg rest.deg 1, ← Int.add_sub_assoc (M.genDeg g₂ - 1)]
        rw [hdeq, signUnit_sub_one, signUnit_add, signUnit_add, signUnit_mul_self, R.mul_one, ring_neg_neg]
      rw [← ring_neg_mul, ← ring_neg_mul, ← R.mul_assoc]
      congr 1
      rw [R.mul_assoc (R.neg (signUnit R (c₂.deg - 1))) (M.compCoeff g₁ g₂ u),
        R.mul_comm (M.compCoeff g₁ g₂ u) (signUnit R rest.deg),
        ← R.mul_assoc (R.neg (signUnit R (c₂.deg - 1))), ring_neg_mul, ← hsg]
    -- Combine IH, sign cancellation, and A₁/B₁ cancellation!
    have hIH : R.add
        (prependGenLin M hik g₁ (extLin M (dLeib M (dCobarCell M)) (dBarCell M c₂)) q)
        (prependGenLin M hik g₁ (extLin M (dLeib M (dBarCell M)) (dCobarCell M c₂)) q) = R.zero := by
      rw [← prependGenLin_add]
      unfold prependGenLin linAdd
      apply sumList_eq_zero_of_all; intro p _
      rw [dCobar_dBar_anticomm_cell M c₂ p, ring_zero_mul]
    have hSign : R.add
        (R.mul (signUnit R (c₂.deg + 1)) (appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dBarCell M c₂) q))
        (R.mul (signUnit R c₂.deg) (appendLeftLin M (.cons (.single hik g₁) (.nil k)) (dBarCell M c₂) q)) = R.zero := by
      rw [← R.right_distrib, signUnit_add_one, R.add_left_neg, ring_zero_mul]
    rw [hDP, hPD, hT1, hT2]
    have halg : ∀ (a₁ b₁ ih₁ s₁ s₂ ih₂ : R.Carrier),
        R.add (R.add (R.add a₁ b₁) (R.add ih₁ s₁)) (R.add s₂ (R.add ih₂ (R.add (R.neg a₁) (R.neg b₁)))) =
        R.add (R.add ih₁ ih₂) (R.add s₁ s₂) := by
      intro a₁ b₁ ih₁ s₁ s₂ ih₂
      have swap4 : ∀ (x y z w : R.Carrier),
          R.add (R.add x y) (R.add z w) = R.add (R.add x z) (R.add y w) := by
        intro x y z w
        rw [R.add_assoc x y _, ← R.add_assoc y z w, R.add_comm y z, R.add_assoc z y w, ← R.add_assoc x z _]
      rw [R.add_comm s₂ (R.add ih₂ _), R.add_assoc ih₂ _ s₂,
        R.add_comm (R.add (R.neg a₁) (R.neg b₁)) s₂, ← R.add_assoc ih₂ s₂ _,
        R.add_comm (R.add ih₂ s₂) _,
        swap4 (R.add a₁ b₁) (R.add ih₁ s₁) (R.add (R.neg a₁) (R.neg b₁)) (R.add ih₂ s₂),
        swap4 a₁ b₁ (R.neg a₁) (R.neg b₁),
        R.add_comm a₁ (R.neg a₁), R.add_left_neg,
        R.add_comm b₁ (R.neg b₁), R.add_left_neg,
        R.zero_add, R.zero_add, swap4 ih₁ s₁ ih₂ s₂]
    rw [halg, hIH, hSign, R.zero_add]

private theorem dLeib_sq_zero_of_cell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    (hd : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b), q.deg ≠ c.deg + 1 → dc c q = R.zero)
    (hcell : ∀ {a b : Fin n} (c : BarCell M a b) (q : CellPath M a b),
      extLin M (dLeib M dc) (dc c) q = R.zero)
    {i j : Fin n} (p : CellPath M i j) (q : CellPath M i j) :
    extLin M (dLeib M dc) (dLeib M dc p) q = R.zero := by
  induction p with
  | nil i' => exact extLin_zero M _ q
  | @cons i' k' j' c rest ih =>
    change extLin M (dLeib M dc)
      (linAdd (appendLeftLin M (.cons c (.nil k')) (dLeib M dc rest))
              (linSmul (signUnit R rest.deg) (appendRightLin M (dc c) rest))) q = R.zero
    rw [extLin_add, extLin_smul]
    rw [extLin_dLeib_appendLeft M dc (.cons c (.nil k')) (dLeib M dc rest) (rest.deg + 1)
      (dLeib_deg_ok M dc hd rest) q]
    rw [extLin_dLeib_appendRight M dc (dc c) rest q]
    have hsingle : ∀ r, dLeib M dc (.cons c (.nil k')) r = dc c r := dLeib_single_cell M dc c
    have hcross : ∀ (f : CellPath M i' k' → R.Carrier) (g : CellPath M k' j' → R.Carrier),
        sumList R (allCellPaths M k' j') (fun p₂ => R.mul (g p₂) (appendRightLin M f p₂ q)) =
        sumList R (allCellPaths M i' k') (fun p₁ => R.mul (f p₁) (appendLeftLin M p₁ g q)) := by
      intro f g
      unfold appendRightLin appendLeftLin
      have s1 : sumList R (allCellPaths M k' j') (fun p₂ =>
          R.mul (g p₂) (sumList R (allCellPaths M i' k') (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) q)))) =
          sumList R (allCellPaths M k' j') (fun p₂ =>
            sumList R (allCellPaths M i' k') (fun p₁ =>
              R.mul (f p₁) (R.mul (g p₂) (basisPath M (cellPathAppend p₁ p₂) q)))) := by
        apply sumList_congr; intro p₂ _
        rw [← sumList_mul_left]
        apply sumList_congr; intro p₁ _
        rw [← R.mul_assoc, R.mul_comm (g p₂) (f p₁), R.mul_assoc]
      rw [s1, sumList_swap]
      apply sumList_congr; intro p₁ _
      rw [sumList_mul_left]
    have hA : appendLeftLin M (.cons c (.nil k')) (extLin M (dLeib M dc) (dLeib M dc rest)) q = R.zero := by
      unfold appendLeftLin
      apply sumList_eq_zero_of_all; intro p₂ _; rw [ih p₂, ring_zero_mul]
    have hD : appendRightLin M (extLin M (dLeib M dc) (dc c)) rest q = R.zero := by
      unfold appendRightLin
      apply sumList_eq_zero_of_all; intro p₁ _; rw [hcell c p₁, ring_zero_mul]
    have hC : sumList R (allCellPaths M k' j') (fun p₂ =>
        R.mul (dLeib M dc rest p₂) (appendRightLin M (dLeib M dc (.cons c (.nil k'))) p₂ q)) =
        sumList R (allCellPaths M i' k') (fun p₁ =>
          R.mul (dc c p₁) (appendLeftLin M p₁ (dLeib M dc rest) q)) := by
      rw [show sumList R (allCellPaths M k' j') (fun p₂ =>
          R.mul (dLeib M dc rest p₂) (appendRightLin M (dLeib M dc (.cons c (.nil k'))) p₂ q)) =
          sumList R (allCellPaths M k' j') (fun p₂ =>
            R.mul (dLeib M dc rest p₂) (appendRightLin M (dc c) p₂ q)) by
        apply sumList_congr; intro p₂ _
        congr 1; unfold appendRightLin; apply sumList_congr; intro p₁ _; rw [hsingle p₁]]
      exact hcross (dc c) (dLeib M dc rest)
    rw [hA, R.zero_add, hD, ring_mul_zero, R.add_zero, hC,
      ← R.right_distrib, signUnit_add_one, R.add_left_neg, ring_zero_mul]

private def dTotalCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j) : R.Carrier :=
  R.add (dCobarCell M c q) (dBarCell M c q)

private theorem dTotalCell_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j) (hq : q.deg ≠ c.deg + 1) :
    dTotalCell M c q = R.zero := by
  unfold dTotalCell
  rw [dCobarCell_deg M c q hq, dBarCell_deg M c q hq, R.zero_add]

private theorem dLeib_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (dc₁ dc₂ : ∀ {a b : Fin n}, BarCell M a b → CellPath M a b → R.Carrier)
    {i j : Fin n} (p q : CellPath M i j) :
    dLeib M (fun c r => R.add (dc₁ c r) (dc₂ c r)) p q =
      R.add (dLeib M dc₁ p q) (dLeib M dc₂ p q) := by
  induction p with
  | nil _ => exact (R.zero_add R.zero).symm
  | @cons i' k' j' c rest ih =>
    change R.add
        (appendLeftLin M (.cons c (.nil k')) (dLeib M (fun c r => R.add (dc₁ c r) (dc₂ c r)) rest) q)
        (R.mul (signUnit R rest.deg) (appendRightLin M (linAdd (dc₁ c) (dc₂ c)) rest q)) =
      R.add
        (R.add (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₁ rest) q)
               (R.mul (signUnit R rest.deg) (appendRightLin M (dc₁ c) rest q)))
        (R.add (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₂ rest) q)
               (R.mul (signUnit R rest.deg) (appendRightLin M (dc₂ c) rest q)))
    have hL : appendLeftLin M (.cons c (.nil k')) (dLeib M (fun c r => R.add (dc₁ c r) (dc₂ c r)) rest) q =
        R.add (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₁ rest) q)
              (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₂ rest) q) := by
      rw [← appendLeftLin_add]
      unfold appendLeftLin linAdd
      apply sumList_congr; intro p₂ _; rw [ih p₂]
    rw [hL, appendRightLin_add, R.left_distrib]
    rw [R.add_assoc (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₁ rest) q),
      ← R.add_assoc (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₂ rest) q),
      R.add_comm (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₂ rest) q)
                 (R.mul (signUnit R rest.deg) (appendRightLin M (dc₁ c) rest q)),
      R.add_assoc (R.mul (signUnit R rest.deg) (appendRightLin M (dc₁ c) rest q)),
      ← R.add_assoc (appendLeftLin M (.cons c (.nil k')) (dLeib M dc₁ rest) q)]

private theorem dTotalPath_sq_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) :
    extLin M (dLeib M (dTotalCell M)) (dLeib M (dTotalCell M) p) q = R.zero := by
  apply dLeib_sq_zero_of_cell M (dTotalCell M) (dTotalCell_deg M)
  intro a b c r
  have h1 : extLin M (dLeib M (dTotalCell M)) (dTotalCell M c) r =
      R.add (extLin M (dLeib M (dCobarCell M)) (dTotalCell M c) r)
            (extLin M (dLeib M (dBarCell M)) (dTotalCell M c) r) := by
    unfold extLin
    rw [← sumList_add]
    apply sumList_congr; intro p' _
    have hd : dLeib M (dTotalCell M) p' r = R.add (dLeib M (dCobarCell M) p' r) (dLeib M (dBarCell M) p' r) :=
      dLeib_add M (dCobarCell M) (dBarCell M) p' r
    rw [hd, R.left_distrib]
  rw [h1]
  change R.add
    (extLin M (dLeib M (dCobarCell M)) (linAdd (dCobarCell M c) (dBarCell M c)) r)
    (extLin M (dLeib M (dBarCell M)) (linAdd (dCobarCell M c) (dBarCell M c)) r) = R.zero
  rw [extLin_add, extLin_add, dCobar_dCobar_cell, dBar_dBar_cell, R.zero_add, R.add_zero]
  exact dCobar_dBar_anticomm_cell M c r

/-! ### Construction of `barCobarDG M : DGCategory R` and `IsFiniteCellBarCobar` -/

private def barCobarComp {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (f : CellPath M i k → R.Carrier) (g : CellPath M k j → R.Carrier)
    (q : CellPath M i j) : R.Carrier :=
  sumList R (allCellPaths M i k) (fun p₁ =>
    R.mul (f p₁) (appendLeftLin M p₁ g q))

private theorem cellPathAppend_deg {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i k j : Fin n} (p₁ : CellPath M i k) (p₂ : CellPath M k j) :
    (cellPathAppend p₁ p₂).deg = p₁.deg + p₂.deg := by
  induction p₁ with
  | nil _ => exact (Int.zero_add _).symm
  | cons c r ih =>
    change c.deg + (cellPathAppend r p₂).deg = (c.deg + r.deg) + p₂.deg
    rw [ih, Int.add_assoc]

private theorem barCobarComp_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} {d₁ d₂ : Int}
    (f : BarCobarHom M i k d₁) (g : BarCobarHom M k j d₂)
    (q : CellPath M i j) (hq : q.deg ≠ d₂ + d₁) :
    barCobarComp M f.coeff g.coeff q = R.zero := by
  unfold barCobarComp appendLeftLin
  apply sumList_eq_zero_of_all; intro p₁ _
  by_cases hp₁ : p₁.deg = d₁
  · have hinner : sumList R (allCellPaths M k j)
        (fun p₂ => R.mul (g.coeff p₂) (basisPath M (cellPathAppend p₁ p₂) q)) = R.zero := by
      apply sumList_eq_zero_of_all; intro p₂ _
      by_cases hp₂ : p₂.deg = d₂
      · unfold basisPath
        cases decEqCellPath M q (cellPathAppend p₁ p₂) with
        | isTrue heq =>
          subst heq
          rw [cellPathAppend_deg, hp₁, hp₂, Int.add_comm] at hq
          exact absurd rfl hq
        | isFalse _ => exact ring_mul_zero R _
      · rw [g.deg_ok p₂ hp₂, ring_zero_mul]
    rw [hinner, ring_mul_zero]
  · rw [f.deg_ok p₁ hp₁, ring_zero_mul]

private theorem barCobarComp_leibniz {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} {d₁ d₂ : Int}
    (f : BarCobarHom M i k d₁) (g : BarCobarHom M k j d₂) (q : CellPath M i j) :
    extLin M (dLeib M (dTotalCell M)) (barCobarComp M f.coeff g.coeff) q =
      R.add
        (barCobarComp M f.coeff (extLin M (dLeib M (dTotalCell M)) g.coeff) q)
        (R.mul (signUnit R d₂)
          (barCobarComp M (extLin M (dLeib M (dTotalCell M)) f.coeff) g.coeff q)) := by
  unfold barCobarComp
  rw [extLin_sumList]
  have hterm : ∀ p₁ ∈ allCellPaths M i k,
      extLin M (dLeib M (dTotalCell M)) (fun r => R.mul (f.coeff p₁) (appendLeftLin M p₁ g.coeff r)) q =
      R.add
        (R.mul (f.coeff p₁) (appendLeftLin M p₁ (extLin M (dLeib M (dTotalCell M)) g.coeff) q))
        (R.mul (signUnit R d₂)
          (R.mul (f.coeff p₁)
            (sumList R (allCellPaths M k j) (fun p₂ =>
              R.mul (g.coeff p₂) (appendRightLin M (dLeib M (dTotalCell M) p₁) p₂ q))))) := by
    intro p₁ _
    change extLin M (dLeib M (dTotalCell M)) (linSmul (f.coeff p₁) (appendLeftLin M p₁ g.coeff)) q = _
    rw [extLin_smul, extLin_dLeib_appendLeft M (dTotalCell M) p₁ g.coeff d₂ g.deg_ok q, R.left_distrib]
    congr 1
    rw [← R.mul_assoc, R.mul_comm (f.coeff p₁) (signUnit R d₂), R.mul_assoc]
  rw [sumList_congr R _ _ _ hterm, sumList_add, sumList_mul_left]
  congr 1; congr 1
  -- Swap sums in the second term:
  -- ∑ p₁ f(p₁) * (∑ p₂ g(p₂) * (∑ r (d p₁ r) * basis(r ++ p₂, q)))
  -- = ∑ r (∑ p₁ f(p₁) * (d p₁ r)) * (∑ p₂ g(p₂) * basis(r ++ p₂, q))
  unfold extLin appendLeftLin appendRightLin
  have s1 : sumList R (allCellPaths M i k) (fun p₁ =>
      R.mul (f.coeff p₁) (sumList R (allCellPaths M k j) (fun p₂ =>
        R.mul (g.coeff p₂) (sumList R (allCellPaths M i k) (fun r =>
          R.mul (dLeib M (dTotalCell M) p₁ r) (basisPath M (cellPathAppend r p₂) q)))))) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        sumList R (allCellPaths M i k) (fun r =>
          R.mul (R.mul (f.coeff p₁) (dLeib M (dTotalCell M) p₁ r))
            (sumList R (allCellPaths M k j) (fun p₂ =>
              R.mul (g.coeff p₂) (basisPath M (cellPathAppend r p₂) q))))) := by
    apply sumList_congr; intro p₁ _
    have inner1 : sumList R (allCellPaths M k j) (fun p₂ =>
        R.mul (g.coeff p₂) (sumList R (allCellPaths M i k) (fun r =>
          R.mul (dLeib M (dTotalCell M) p₁ r) (basisPath M (cellPathAppend r p₂) q)))) =
        sumList R (allCellPaths M k j) (fun p₂ =>
          sumList R (allCellPaths M i k) (fun r =>
            R.mul (dLeib M (dTotalCell M) p₁ r)
              (R.mul (g.coeff p₂) (basisPath M (cellPathAppend r p₂) q)))) := by
      apply sumList_congr; intro p₂ _
      rw [← sumList_mul_left]
      apply sumList_congr; intro r _
      rw [← R.mul_assoc, R.mul_comm (g.coeff p₂) _, R.mul_assoc]
    rw [inner1, sumList_swap, ← sumList_mul_left]
    apply sumList_congr; intro r _
    rw [sumList_mul_left, ← R.mul_assoc]
  rw [s1, sumList_swap]
  apply sumList_congr; intro r _
  rw [sumList_mul_right]

private theorem barCobarComp_assoc {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k l j : Fin n} (f : CellPath M i k → R.Carrier) (g : CellPath M k l → R.Carrier)
    (h : CellPath M l j → R.Carrier) (q : CellPath M i j) :
    barCobarComp M f (barCobarComp M g h) q = barCobarComp M (barCobarComp M f g) h q := by
  unfold barCobarComp appendLeftLin
  -- LHS: ∑ p₁ f p₁ * ∑ p₂₃ (∑ p₂ g p₂ * ∑ p₃ h p₃ * basis(p₂++p₃, p₂₃)) * basis(p₁++p₂₃, q)
  have hLHS : sumList R (allCellPaths M i k) (fun p₁ =>
      R.mul (f p₁) (sumList R (allCellPaths M k j) (fun p₂₃ =>
        R.mul (sumList R (allCellPaths M k l) (fun p₂ =>
          R.mul (g p₂) (sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (h p₃) (basisPath M (cellPathAppend p₂ p₃) p₂₃)))))
          (basisPath M (cellPathAppend p₁ p₂₃) q)))) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        sumList R (allCellPaths M k l) (fun p₂ =>
          sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (R.mul (f p₁) (g p₂)) (R.mul (h p₃) (basisPath M (cellPathAppend p₁ (cellPathAppend p₂ p₃)) q))))) := by
    apply sumList_congr; intro p₁ _
    have inner : sumList R (allCellPaths M k j) (fun p₂₃ =>
        R.mul (sumList R (allCellPaths M k l) (fun p₂ =>
          R.mul (g p₂) (sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (h p₃) (basisPath M (cellPathAppend p₂ p₃) p₂₃)))))
          (basisPath M (cellPathAppend p₁ p₂₃) q)) =
        sumList R (allCellPaths M k l) (fun p₂ =>
          sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (g p₂) (R.mul (h p₃) (basisPath M (cellPathAppend p₁ (cellPathAppend p₂ p₃)) q)))) := by
      have s1 : sumList R (allCellPaths M k j) (fun p₂₃ =>
          R.mul (sumList R (allCellPaths M k l) (fun p₂ =>
            R.mul (g p₂) (sumList R (allCellPaths M l j) (fun p₃ =>
              R.mul (h p₃) (basisPath M (cellPathAppend p₂ p₃) p₂₃)))))
            (basisPath M (cellPathAppend p₁ p₂₃) q)) =
          sumList R (allCellPaths M k j) (fun p₂₃ =>
            sumList R (allCellPaths M k l) (fun p₂ =>
              R.mul (g p₂) (sumList R (allCellPaths M l j) (fun p₃ =>
                R.mul (h p₃) (R.mul (basisPath M (cellPathAppend p₂ p₃) p₂₃)
                  (basisPath M (cellPathAppend p₁ p₂₃) q)))))) := by
        apply sumList_congr; intro p₂₃ _
        rw [← sumList_mul_right]
        apply sumList_congr; intro p₂ _
        rw [R.mul_assoc, ← sumList_mul_right]
        congr 1; apply sumList_congr; intro p₃ _; exact R.mul_assoc _ _ _
      rw [s1, sumList_swap]
      apply sumList_congr; intro p₂ _
      have s2 : sumList R (allCellPaths M k j) (fun p₂₃ =>
          R.mul (g p₂) (sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (h p₃) (R.mul (basisPath M (cellPathAppend p₂ p₃) p₂₃)
              (basisPath M (cellPathAppend p₁ p₂₃) q))))) =
          sumList R (allCellPaths M k j) (fun p₂₃ =>
            sumList R (allCellPaths M l j) (fun p₃ =>
              R.mul (g p₂) (R.mul (h p₃) (R.mul (basisPath M (cellPathAppend p₂ p₃) p₂₃)
                (basisPath M (cellPathAppend p₁ p₂₃) q))))) := by
        apply sumList_congr; intro p₂₃ _; exact (sumList_mul_left R _ _ _).symm
      rw [s2, sumList_swap]
      apply sumList_congr; intro p₃ _
      rw [sumList_mul_left, sumList_mul_left]
      congr 1; congr 1
      rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M k j) (mem_allCellPaths M (cellPathAppend p₂ p₃))]
      · unfold basisPath
        cases decEqCellPath M (cellPathAppend p₂ p₃) (cellPathAppend p₂ p₃) with
        | isTrue _ => exact R.one_mul _
        | isFalse h => exact absurd rfl h
      · intro y _ hne
        unfold basisPath
        cases decEqCellPath M y (cellPathAppend p₂ p₃) with
        | isTrue heq => exact absurd heq hne
        | isFalse _ => exact ring_zero_mul R _
    rw [inner, ← sumList_mul_left]
    apply sumList_congr; intro p₂ _
    rw [← sumList_mul_left]
    apply sumList_congr; intro p₃ _
    exact (R.mul_assoc _ _ _).symm
  have hRHS : sumList R (allCellPaths M i l) (fun p₁₂ =>
      R.mul (sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (sumList R (allCellPaths M k l) (fun p₂ =>
          R.mul (g p₂) (basisPath M (cellPathAppend p₁ p₂) p₁₂)))))
        (sumList R (allCellPaths M l j) (fun p₃ =>
          R.mul (h p₃) (basisPath M (cellPathAppend p₁₂ p₃) q)))) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        sumList R (allCellPaths M k l) (fun p₂ =>
          sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (R.mul (f p₁) (g p₂)) (R.mul (h p₃) (basisPath M (cellPathAppend (cellPathAppend p₁ p₂) p₃) q))))) := by
    have s1 : sumList R (allCellPaths M i l) (fun p₁₂ =>
        R.mul (sumList R (allCellPaths M i k) (fun p₁ =>
          R.mul (f p₁) (sumList R (allCellPaths M k l) (fun p₂ =>
            R.mul (g p₂) (basisPath M (cellPathAppend p₁ p₂) p₁₂)))))
          (sumList R (allCellPaths M l j) (fun p₃ =>
            R.mul (h p₃) (basisPath M (cellPathAppend p₁₂ p₃) q)))) =
        sumList R (allCellPaths M i l) (fun p₁₂ =>
          sumList R (allCellPaths M i k) (fun p₁ =>
            sumList R (allCellPaths M k l) (fun p₂ =>
              R.mul (R.mul (f p₁) (g p₂))
                (R.mul (basisPath M (cellPathAppend p₁ p₂) p₁₂)
                  (sumList R (allCellPaths M l j) (fun p₃ =>
                    R.mul (h p₃) (basisPath M (cellPathAppend p₁₂ p₃) q))))))) := by
      apply sumList_congr; intro p₁₂ _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₁ _
      rw [R.mul_assoc, ← sumList_mul_right, ← sumList_mul_left]
      apply sumList_congr; intro p₂ _
      rw [R.mul_assoc (g p₂), ← R.mul_assoc (f p₁)]
    rw [s1, sumList_swap]
    apply sumList_congr; intro p₁ _
    rw [sumList_swap]
    apply sumList_congr; intro p₂ _
    rw [sumList_mul_left]
    rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i l) (mem_allCellPaths M (cellPathAppend p₁ p₂))]
    · unfold basisPath
      cases decEqCellPath M (cellPathAppend p₁ p₂) (cellPathAppend p₁ p₂) with
      | isTrue _ => rw [R.one_mul, ← sumList_mul_left]
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      unfold basisPath
      cases decEqCellPath M y (cellPathAppend p₁ p₂) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _
  rw [hLHS, hRHS]
  apply sumList_congr; intro p₁ _
  apply sumList_congr; intro p₂ _
  apply sumList_congr; intro p₃ _
  rw [cellPathAppend_assoc]

private theorem barCobarComp_id_left {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    barCobarComp M f (basisPath M (.nil j)) q = f q := by
  unfold barCobarComp appendLeftLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M q)]
  · rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M j j) (mem_allCellPaths M (.nil j))]
    · rw [cellPathAppend_nil]
      unfold basisPath
      cases decEqCellPath M (.nil j) (.nil j) with
      | isTrue _ =>
        cases decEqCellPath M q q with
        | isTrue _ => rw [R.one_mul, R.mul_one]
        | isFalse h => exact absurd rfl h
      | isFalse h => exact absurd rfl h
    · intro y _ hne
      unfold basisPath
      cases decEqCellPath M y (.nil j) with
      | isTrue heq => exact absurd heq hne
      | isFalse _ => exact ring_zero_mul R _
  · intro y _ hne
    have hz : sumList R (allCellPaths M j j)
        (fun p₂ => R.mul (basisPath M (.nil j) p₂) (basisPath M (cellPathAppend y p₂) q)) = R.zero := by
      apply sumList_eq_zero_of_all; intro p₂ _
      unfold basisPath
      cases decEqCellPath M p₂ (.nil j) with
      | isTrue heq =>
        subst heq; rw [cellPathAppend_nil]
        cases decEqCellPath M q y with
        | isTrue heq2 => exact absurd heq2.symm hne
        | isFalse _ => exact ring_mul_zero R _
      | isFalse _ => exact ring_zero_mul R _
    rw [hz, ring_mul_zero]

private theorem barCobarComp_id_right {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    barCobarComp M (basisPath M (.nil i)) f q = f q := by
  unfold barCobarComp appendLeftLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i i) (mem_allCellPaths M (.nil i))]
  · unfold basisPath
    cases decEqCellPath M (.nil i) (.nil i) with
    | isTrue _ =>
      rw [R.one_mul]
      rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M q)]
      · dsimp only [cellPathAppend]; cases decEqCellPath M q q with
        | isTrue _ => exact R.mul_one _
        | isFalse h => exact absurd rfl h
      · intro y _ hne
        dsimp only [cellPathAppend]; cases decEqCellPath M q y with
        | isTrue heq => exact absurd heq.symm hne
        | isFalse _ => exact ring_mul_zero R _
    | isFalse h => exact absurd rfl h
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y (.nil i) with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem barCobarHom_ext {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {d : Int} {x y : BarCobarHom M i j d}
    (h : ∀ p, x.coeff p = y.coeff p) : x = y := by
  cases x; cases y; congr; exact funext h

private def barCobarHomComplex {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : CochainComplex R where
  Carrier d := BarCobarHom M i j d
  zero d := ⟨fun _ => R.zero, fun _ _ => rfl⟩
  add x y := ⟨fun p => R.add (x.coeff p) (y.coeff p), fun p hp => by rw [x.deg_ok p hp, y.deg_ok p hp, R.zero_add]⟩
  neg x := ⟨fun p => R.neg (x.coeff p), fun p hp => by rw [x.deg_ok p hp, ring_neg_zero]⟩
  smul r x := ⟨fun p => R.mul r (x.coeff p), fun p hp => by rw [x.deg_ok p hp, ring_mul_zero]⟩
  add_assoc _ _ _ := barCobarHom_ext fun _ => R.add_assoc _ _ _
  add_comm _ _ := barCobarHom_ext fun _ => R.add_comm _ _
  zero_add _ := barCobarHom_ext fun _ => R.zero_add _
  add_zero _ := barCobarHom_ext fun _ => R.add_zero _
  add_left_neg _ := barCobarHom_ext fun _ => R.add_left_neg _
  one_smul _ := barCobarHom_ext fun _ => R.one_mul _
  mul_smul _ _ _ := barCobarHom_ext fun _ => R.mul_assoc _ _ _
  smul_add _ _ _ := barCobarHom_ext fun _ => R.left_distrib _ _ _
  add_smul _ _ _ := barCobarHom_ext fun _ => R.right_distrib _ _ _
  d {d} x := ⟨extLin M (dLeib M (dTotalCell M)) x.coeff, fun q hq => by
    unfold extLin
    apply sumList_eq_zero_of_all; intro p _
    by_cases hp : p.deg = d
    · rw [dLeib_deg_ok M (dTotalCell M) (dTotalCell_deg M) p q (by rw [hp]; exact hq), ring_mul_zero]
    · rw [x.deg_ok p hp, ring_zero_mul]⟩
  d_add x y := barCobarHom_ext fun q => extLin_add M _ x.coeff y.coeff q
  d_smul r x := barCobarHom_ext fun q => extLin_smul M _ r x.coeff q
  d_d x := barCobarHom_ext fun q => by
    change extLin M (dLeib M (dTotalCell M)) (extLin M (dLeib M (dTotalCell M)) x.coeff) q = R.zero
    rw [extLin_comp]
    unfold extLin
    apply sumList_eq_zero_of_all; intro p _
    dsimp only; have hsq := dTotalPath_sq_zero M p q; unfold extLin at hsq; rw [hsq, ring_mul_zero]

private theorem cast_barCobarHom_coeff {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} {d₁ d₂ : Int} (h : d₁ = d₂) (x : (barCobarHomComplex M i j).Carrier d₁) (q : CellPath M i j) :
    (h ▸ x).coeff q = x.coeff q := by
  subst h; rfl

private def barCobarDG {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) : DGCategory R where
  Ob := Fin n
  Hom i j := barCobarHomComplex M i j
  id i := ⟨basisPath M (.nil i), fun p hp => by
    unfold basisPath
    cases decEqCellPath M p (.nil i) with
    | isTrue heq => subst heq; exact absurd rfl hp
    | isFalse _ => rfl⟩
  comp g f := ⟨barCobarComp M f.coeff g.coeff, fun q hq => barCobarComp_deg M f g q hq⟩
  comp_add_left g₁ g₂ f := barCobarHom_ext fun q => by
    change barCobarComp M f.coeff (linAdd g₁.coeff g₂.coeff) q =
      R.add (barCobarComp M f.coeff g₁.coeff q) (barCobarComp M f.coeff g₂.coeff q)
    unfold barCobarComp
    rw [← sumList_add]
    apply sumList_congr; intro p₁ _
    rw [appendLeftLin_add, R.left_distrib]
  comp_add_right g f₁ f₂ := barCobarHom_ext fun q => by
    change barCobarComp M (linAdd f₁.coeff f₂.coeff) g.coeff q =
      R.add (barCobarComp M f₁.coeff g.coeff q) (barCobarComp M f₂.coeff g.coeff q)
    unfold barCobarComp
    rw [← sumList_add]
    apply sumList_congr; intro p₁ _; exact R.right_distrib _ _ _
  comp_smul_left r g f := barCobarHom_ext fun q => by
    change barCobarComp M f.coeff (linSmul r g.coeff) q = R.mul r (barCobarComp M f.coeff g.coeff q)
    unfold barCobarComp
    rw [← sumList_mul_left]
    apply sumList_congr; intro p₁ _
    rw [appendLeftLin_smul, ← R.mul_assoc, R.mul_comm (f.coeff p₁) r, R.mul_assoc]
  comp_smul_right r g f := barCobarHom_ext fun q => by
    change barCobarComp M (linSmul r f.coeff) g.coeff q = R.mul r (barCobarComp M f.coeff g.coeff q)
    unfold barCobarComp
    rw [← sumList_mul_left]
    apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
  comp_assoc h g f := barCobarHom_ext fun q =>
    (cast_barCobarHom_coeff _ _ q).trans (barCobarComp_assoc M f.coeff g.coeff h.coeff q)
  id_comp f := barCobarHom_ext fun q =>
    (cast_barCobarHom_coeff _ _ q).trans (barCobarComp_id_left M f.coeff q)
  comp_id f := barCobarHom_ext fun q =>
    (cast_barCobarHom_coeff _ _ q).trans (barCobarComp_id_right M f.coeff q)
  d_id i := barCobarHom_ext fun q => by
    change extLin M (dLeib M (dTotalCell M)) (basisPath M (.nil i)) q = R.zero
    rw [extLin_basis]; rfl
  leibniz g f := barCobarHom_ext fun q => by
    refine (barCobarComp_leibniz M f g q).trans ?_
    change R.add _ _ = R.add _ _
    congr 1
    · symm; exact cast_barCobarHom_coeff _ _ q
    · symm; exact cast_barCobarHom_coeff _ _ q

private theorem barCobarDG_strictlyDirected {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    IsStrictlyDirected (barCobarDG M) (rfl : (barCobarDG M).Ob = Fin n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij d x
    apply barCobarHom_ext; intro p
    exact absurd (cellPath_le p) (Nat.not_le_of_gt hij)
  · intro i d hd x
    apply barCobarHom_ext; intro p
    cases p with
    | nil _ => exact x.deg_ok (.nil i) (fun h => hd h.symm)
    | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
  · intro i
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ h
      have h0 : R.mul r₁ (basisPath M (.nil i) (.nil i)) = R.mul r₂ (basisPath M (.nil i) (.nil i)) :=
        congrArg (fun x => x.coeff (.nil i)) h
      unfold basisPath at h0
      cases heq : decEqCellPath M (.nil i) (.nil i) with
      | isTrue _ => rw [heq] at h0; dsimp only at h0; rw [R.mul_one, R.mul_one] at h0; exact h0
      | isFalse hf => exact absurd rfl hf
    · intro x
      refine ⟨x.coeff (.nil i), ?_⟩
      apply barCobarHom_ext; intro p
      cases p with
      | nil _ =>
        change R.mul (x.coeff (.nil i)) (basisPath M (.nil i) (.nil i)) = x.coeff (.nil i)
        unfold basisPath
        cases decEqCellPath M (.nil i) (.nil i) with
        | isTrue _ => exact R.mul_one _
        | isFalse h => exact absurd rfl h
      | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)

private theorem allCellsBelow_of_span_lt {R : CommRingData} {n : Nat} {M : DirectedMinCat R n}
    {i j : Fin n} (p : CellPath M i j) (w : Nat × Nat) (h : j.val - i.val < w.1) :
    p.allCellsBelow w := by
  induction p with
  | nil _ => trivial
  | @cons a b d c r ih =>
    refine ⟨Or.inl ?_, ih (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_of_lt (barCell_lt c)) _) h)⟩
    have hbd : b.val ≤ d.val := cellPath_le r
    exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hbd a.val) h

private def decAllCellsBelow {R : CommRingData} {n : Nat} {M : DirectedMinCat R n} :
    {i j : Fin n} → (p : CellPath M i j) → (w : Nat × Nat) → Decidable (p.allCellsBelow w)
  | _, _, .nil _, _ => isTrue trivial
  | _, _, .cons c rest, w =>
    match inferInstanceAs (Decidable (c.weight.1 < w.1 ∨ (c.weight.1 = w.1 ∧ c.weight.2 < w.2))),
          decAllCellsBelow rest w with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)

private theorem dCobarCell_eq_zero_of_not_below {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {i j : Fin n} → (c : BarCell M i j) → (p : CellPath M i j) →
      ¬ p.allCellsBelow c.weight → dCobarCell M c p = R.zero
  | _, _, .single _ _, _, _ => rfl
  | i, j, .cons (k := k) hik g rest, p, hnot => by
    have hkj : k.val < j.val := barCell_lt rest
    change R.add
      (R.mul (signUnit R rest.deg) (basisPath M (.cons (.single hik g) (.cons rest (.nil j))) p))
      (prependGenLin M hik g (dCobarCell M rest) p) = R.zero
    have h1 : basisPath M (.cons (.single hik g) (.cons rest (.nil j))) p = R.zero := by
      unfold basisPath
      cases decEqCellPath M p (.cons (.single hik g) (.cons rest (.nil j))) with
      | isFalse _ => rfl
      | isTrue hp =>
        subst hp
        exfalso; apply hnot
        refine ⟨Or.inl ?_, Or.inl ?_, trivial⟩
        · change k.val - i.val < j.val - i.val
          exact Nat.sub_lt_sub_right (Nat.le_of_lt hik) hkj
        · change j.val - k.val < j.val - i.val
          exact Nat.sub_lt_sub_left (Nat.lt_trans hik hkj) hik
    have h2 : prependGenLin M hik g (dCobarCell M rest) p = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p' _
      cases p' with
      | nil _ => exact ring_mul_zero R _
      | @cons _ m _ cc rr =>
        dsimp only [prependGenBasis]; unfold basisPath
        cases decEqCellPath M p (.cons (.cons hik g cc) rr) with
        | isFalse _ => exact ring_mul_zero R _
        | isTrue hp =>
          subst hp
          have hnot_rest : ¬ (CellPath.cons cc rr).allCellsBelow rest.weight := by
            intro hIH; apply hnot
            refine ⟨?_, ?_⟩
            · rcases hIH.1 with hspan | ⟨hspan, hlen⟩
              · left
                change m.val - i.val < j.val - i.val
                have hm : m.val < j.val := by
                  have hmj : m.val ≤ j.val := cellPath_le rr
                  exact Nat.lt_of_le_of_ne hmj (fun heq => by
                    change m.val - k.val < j.val - k.val at hspan
                    rw [heq] at hspan; exact Nat.lt_irrefl _ hspan)
                exact Nat.sub_lt_sub_right (Nat.le_of_lt (Nat.lt_trans hik (barCell_lt cc))) hm
              · have hm : m.val = j.val := by
                  have hkm : k.val < m.val := barCell_lt cc
                  have h1' : m.val - k.val + k.val = j.val - k.val + k.val := congrArg (· + k.val) hspan
                  rw [Nat.sub_add_cancel (Nat.le_of_lt hkm), Nat.sub_add_cancel (Nat.le_of_lt hkj)] at h1'
                  exact h1'
                right
                refine ⟨?_, ?_⟩
                · change m.val - i.val = j.val - i.val; rw [hm]
                · change 1 + cc.barLen < 1 + rest.barLen
                  exact Nat.add_lt_add_left hlen 1
            · exact allCellsBelow_of_span_lt rr (BarCell.cons hik g rest).weight
                (Nat.sub_lt_sub_left (Nat.lt_trans hik hkj) (Nat.lt_trans hik (barCell_lt cc)))
          rw [dCobarCell_eq_zero_of_not_below M rest (.cons cc rr) hnot_rest, ring_zero_mul]
    rw [h1, ring_mul_zero, h2, R.zero_add]

private theorem dBarCell_eq_zero_of_not_below {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {i j : Fin n} → (c : BarCell M i j) → (p : CellPath M i j) →
      ¬ p.allCellsBelow c.weight → dBarCell M c p = R.zero
  | _, _, .single _ _, _, _ => rfl
  | i, j, .cons (k := k) hik g₁ (.single hkj g₂), p, hnot => by
    rw [dBarCell_cons_eq]
    change R.add (mergeHeadCell M hik g₁ (.single hkj g₂) p) (prependGenLin M hik g₁ linZero p) = R.zero
    rw [prependGenLin_zero, R.add_zero]
    unfold mergeHeadCell
    apply sumList_eq_zero_of_all; intro h _
    unfold basisPath
    cases decEqCellPath M p (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) with
    | isFalse _ => exact ring_mul_zero R _
    | isTrue hp =>
      subst hp
      exfalso; apply hnot
      exact ⟨Or.inr ⟨rfl, Nat.lt_succ_self 1⟩, trivial⟩
  | i, j, .cons (k := k) hik g₁ (.cons (k := l) hkl g₂ rest), p, hnot => by
    let c₂ : BarCell M k j := .cons hkl g₂ rest
    have hkj : k.val < j.val := barCell_lt c₂
    rw [dBarCell_cons_eq]
    have h1 : mergeHeadCell M hik g₁ c₂ p = R.zero := by
      unfold mergeHeadCell
      apply sumList_eq_zero_of_all; intro h _
      unfold basisPath
      cases decEqCellPath M p (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) with
      | isFalse _ => exact ring_mul_zero R _
      | isTrue hp =>
        subst hp
        exfalso; apply hnot
        refine ⟨Or.inr ⟨rfl, ?_⟩, trivial⟩
        change 1 + rest.barLen < 1 + (1 + rest.barLen)
        exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left (Nat.succ_pos 0)) 1
    have h2 : prependGenLin M hik g₁ (dBarCell M c₂) p = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p' _
      cases p' with
      | nil _ => exact ring_mul_zero R _
      | @cons _ m _ cc rr =>
        dsimp only [prependGenBasis]; unfold basisPath
        cases decEqCellPath M p (.cons (.cons hik g₁ cc) rr) with
        | isFalse _ => exact ring_mul_zero R _
        | isTrue hp =>
          subst hp
          have hnot_rest : ¬ (CellPath.cons cc rr).allCellsBelow c₂.weight := by
            intro hIH; apply hnot
            refine ⟨?_, ?_⟩
            · rcases hIH.1 with hspan | ⟨hspan, hlen⟩
              · left
                change m.val - i.val < j.val - i.val
                have hm : m.val < j.val := by
                  have hmj : m.val ≤ j.val := cellPath_le rr
                  exact Nat.lt_of_le_of_ne hmj (fun heq => by
                    change m.val - k.val < j.val - k.val at hspan
                    rw [heq] at hspan; exact Nat.lt_irrefl _ hspan)
                exact Nat.sub_lt_sub_right (Nat.le_of_lt (Nat.lt_trans hik (barCell_lt cc))) hm
              · have hm : m.val = j.val := by
                  have hkm : k.val < m.val := barCell_lt cc
                  have h1' : m.val - k.val + k.val = j.val - k.val + k.val := congrArg (· + k.val) hspan
                  rw [Nat.sub_add_cancel (Nat.le_of_lt hkm), Nat.sub_add_cancel (Nat.le_of_lt hkj)] at h1'
                  exact h1'
                right
                refine ⟨?_, ?_⟩
                · change m.val - i.val = j.val - i.val; rw [hm]
                · change 1 + cc.barLen < 1 + c₂.barLen
                  exact Nat.add_lt_add_left hlen 1
            · exact allCellsBelow_of_span_lt rr (BarCell.cons hik g₁ c₂).weight
                (Nat.sub_lt_sub_left (Nat.lt_trans hik hkj) (Nat.lt_trans hik (barCell_lt cc)))
          rw [dBarCell_eq_zero_of_not_below M c₂ (.cons cc rr) hnot_rest, ring_zero_mul]
    rw [h1, h2, R.zero_add]

private theorem barCobarDG_isFiniteCellBarCobar {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    IsFiniteCellBarCobar M (barCobarDG M) (rfl : (barCobarDG M).Ob = Fin n) (fun _ _ _ => rfl) := by
  refine ⟨?_, ?_⟩
  · refine ⟨(allFin n).flatMap (fun i => (allFin n).flatMap (fun j =>
      (allBarCells M i j).map (fun c => ⟨i, j, c⟩))), ?_⟩
    intro i j c
    rw [List.mem_flatMap]
    refine ⟨i, mem_allFin i, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨j, mem_allFin j, ?_⟩
    rw [List.mem_map]
    exact ⟨c, mem_allBarCells M c, rfl⟩
  · intro i j c p
    dsimp only
    intro hne
    cases decAllCellsBelow p c.weight with
    | isTrue h => exact h
    | isFalse hnot =>
      exfalso; apply hne
      have hcoeff : extLin M (dLeib M (dTotalCell M)) (basisPath M (.cons c (.nil j))) p = dTotalCell M c p := by
        rw [extLin_basis, dLeib_single_cell]
      exact hcoeff.trans (by
        unfold dTotalCell
        rw [dCobarCell_eq_zero_of_not_below M c p hnot, dBarCell_eq_zero_of_not_below M c p hnot, R.zero_add])

/-! ## Section 8: Bar-Cobar Counit, 6-Line HPL Homotopy, and Part 2 -/

private theorem extLin_neg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (F : CellPath M i j → CellPath M i j → R.Carrier)
    (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M F (fun p => R.neg (f p)) q = R.neg (extLin M F f q) := by
  unfold extLin
  rw [← sumList_neg]
  apply sumList_congr; intro p _
  exact ring_neg_mul R _ _

private def counitPathCoeff {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    {i j : Fin n} → CellPath M i j → i.val < j.val → M.Gen i j → R.Carrier
  | _, _, .nil _, hij, _ => absurd hij (Nat.lt_irrefl _)
  | _, _, .cons (.single _ g) (.nil _), _, h =>
    match M.genDecEq _ _ h g with
    | isTrue _ => R.one
    | isFalse _ => R.zero
  | _, j, .cons (k := k) (.single _ g) (.cons c₂ rest), _, h =>
    sumList R (M.genList k j) (fun u =>
      R.mul (counitPathCoeff M (.cons c₂ rest) (Nat.lt_of_lt_of_le (barCell_lt c₂) (cellPath_le rest)) u)
            (M.compCoeff g u h))
  | _, _, .cons (.cons _ _ _) _, _, _ => R.zero

private theorem counitPathCoeff_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (p : CellPath M i j) (hij : i.val < j.val) (h : M.Gen i j),
      M.genDeg h ≠ p.deg → counitPathCoeff M p hij h = R.zero
  | _, _, .nil _, hij, _, _ => absurd hij (Nat.lt_irrefl _)
  | _, _, .cons (.single _ g) (.nil _), _, h, hne => by
    unfold counitPathCoeff
    cases M.genDecEq _ _ h g with
    | isTrue heq =>
      subst heq
      have hd : M.genDeg h = M.genDeg h + 0 := (Int.add_zero _).symm
      exact absurd hd hne
    | isFalse _ => rfl
  | _, j, .cons (k := k) (.single _ g) (.cons c₂ rest), _, h, hne => by
    unfold counitPathCoeff
    apply sumList_eq_zero_of_all; intro u _
    by_cases hu : M.genDeg u = (CellPath.cons c₂ rest).deg
    · have hh : M.genDeg h ≠ M.genDeg g + M.genDeg u := by
        intro heq; apply hne; rw [heq, hu]; rfl
      rw [M.compCoeff_deg g u h hh, ring_mul_zero]
    · rw [counitPathCoeff_deg M (.cons c₂ rest) _ u hu, ring_zero_mul]
  | _, _, .cons (.cons _ _ _) _, _, _, _ => rfl

private theorem counitPathCoeff_append {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i k j : Fin n} (p₁ : CellPath M i k) (p₂ : CellPath M k j)
      (hik : i.val < k.val) (hkj : k.val < j.val) (h : M.Gen i j),
      counitPathCoeff M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h =
        sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (counitPathCoeff M p₁ hik g₁) (counitPathCoeff M p₂ hkj g₂))
                  (M.compCoeff g₁ g₂ h)))
  | _, _, _, .nil _, _, hik, _, _ => absurd hik (Nat.lt_irrefl _)
  | i, k, j, .cons (.single _ g) (.nil _), p₂, hik, hkj, h => by
    cases p₂ with
    | nil _ => exact absurd hkj (Nat.lt_irrefl _)
    | cons c₂ rest =>
      change sumList R (M.genList k j) (fun u =>
          R.mul (counitPathCoeff M (.cons c₂ rest) _ u) (M.compCoeff g u h)) =
        sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (counitPathCoeff M (.cons (.single _ g) (.nil _)) hik g₁)
                         (counitPathCoeff M (.cons c₂ rest) hkj g₂))
                  (M.compCoeff g₁ g₂ h)))
      symm
      rw [sumList_eq_of_mem_nodup R (M.nodup_genList i k) (M.mem_genList g)]
      · apply sumList_congr; intro g₂ _
        unfold counitPathCoeff
        cases M.genDecEq i k g g with
        | isTrue _ => rw [R.one_mul]
        | isFalse hf => exact absurd rfl hf
      · intro g₁ _ hne
        apply sumList_eq_zero_of_all; intro g₂ _
        unfold counitPathCoeff
        cases M.genDecEq i k g₁ g with
        | isTrue heq => exact absurd heq hne
        | isFalse _ => rw [ring_zero_mul, ring_zero_mul]
  | i, k, j, .cons (k := m) (.single him g) (.cons c₁ r₁), p₂, hik, hkj, h => by
    have hmk : m.val < k.val := Nat.lt_of_lt_of_le (barCell_lt c₁) (cellPath_le r₁)
    have hmj : m.val < j.val := Nat.lt_trans hmk hkj
    change sumList R (M.genList m j) (fun w =>
        R.mul (counitPathCoeff M (cellPathAppend (.cons c₁ r₁) p₂) hmj w) (M.compCoeff g w h)) = _
    have hIH := fun w => counitPathCoeff_append M (.cons c₁ r₁) p₂ hmk hkj w
    have hL : sumList R (M.genList m j) (fun w =>
        R.mul (counitPathCoeff M (cellPathAppend (.cons c₁ r₁) p₂) hmj w) (M.compCoeff g w h)) =
        sumList R (M.genList m k) (fun u =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (counitPathCoeff M p₂ hkj g₂))
              (sumList R (M.genList m j) (fun w => R.mul (M.compCoeff u g₂ w) (M.compCoeff g w h))))) := by
      have s1 : sumList R (M.genList m j) (fun w =>
          R.mul (counitPathCoeff M (cellPathAppend (.cons c₁ r₁) p₂) hmj w) (M.compCoeff g w h)) =
          sumList R (M.genList m j) (fun w =>
            sumList R (M.genList m k) (fun u =>
              sumList R (M.genList k j) (fun g₂ =>
                R.mul (R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (counitPathCoeff M p₂ hkj g₂))
                  (R.mul (M.compCoeff u g₂ w) (M.compCoeff g w h))))) := by
        apply sumList_congr; intro w _
        rw [hIH w, ← sumList_mul_right]
        apply sumList_congr; intro u _
        rw [← sumList_mul_right]
        apply sumList_congr; intro g₂ _; exact R.mul_assoc _ _ _
      rw [s1, sumList_swap]
      apply sumList_congr; intro u _
      rw [sumList_swap]
      apply sumList_congr; intro g₂ _
      rw [sumList_mul_left]
    rw [hL]
    have hR : sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (counitPathCoeff M (.cons (.single him g) (.cons c₁ r₁)) hik g₁) (counitPathCoeff M p₂ hkj g₂))
                (M.compCoeff g₁ g₂ h))) =
        sumList R (M.genList m k) (fun u =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (counitPathCoeff M p₂ hkj g₂))
              (sumList R (M.genList i k) (fun g₁ => R.mul (M.compCoeff g u g₁) (M.compCoeff g₁ g₂ h))))) := by
      have s1 : sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (counitPathCoeff M (.cons (.single him g) (.cons c₁ r₁)) hik g₁) (counitPathCoeff M p₂ hkj g₂))
              (M.compCoeff g₁ g₂ h))) =
          sumList R (M.genList i k) (fun g₁ =>
            sumList R (M.genList m k) (fun u =>
              sumList R (M.genList k j) (fun g₂ =>
                R.mul (R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (counitPathCoeff M p₂ hkj g₂))
                  (R.mul (M.compCoeff g u g₁) (M.compCoeff g₁ g₂ h))))) := by
        apply sumList_congr; intro g₁ _
        have s2 : sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (sumList R (M.genList m k) (fun u =>
              R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (M.compCoeff g u g₁))) (counitPathCoeff M p₂ hkj g₂))
              (M.compCoeff g₁ g₂ h)) =
            sumList R (M.genList k j) (fun g₂ =>
              sumList R (M.genList m k) (fun u =>
                R.mul (R.mul (counitPathCoeff M (.cons c₁ r₁) hmk u) (counitPathCoeff M p₂ hkj g₂))
                  (R.mul (M.compCoeff g u g₁) (M.compCoeff g₁ g₂ h)))) := by
          apply sumList_congr; intro g₂ _
          rw [← sumList_mul_right, ← sumList_mul_right]
          apply sumList_congr; intro u _
          rw [R.mul_assoc (counitPathCoeff M (.cons c₁ r₁) hmk u),
            R.mul_comm (M.compCoeff g u g₁) (counitPathCoeff M p₂ hkj g₂),
            ← R.mul_assoc (counitPathCoeff M (.cons c₁ r₁) hmk u), R.mul_assoc]
        exact s2.trans (sumList_swap R _ _ _)
      rw [s1, sumList_swap]
      apply sumList_congr; intro u _
      rw [sumList_swap]
      apply sumList_congr; intro g₂ _
      rw [sumList_mul_left]
    rw [hR]
    apply sumList_congr; intro u _
    apply sumList_congr; intro g₂ _
    rw [M.compCoeff_assoc g u g₂ h]
  | _, _, _, .cons (.cons _ _ _) _, _, _, _, _ => by
    symm
    apply sumList_eq_zero_of_all; intro g₁ _
    apply sumList_eq_zero_of_all; intro g₂ _
    change R.mul (R.mul R.zero _) _ = R.zero
    rw [ring_zero_mul, ring_zero_mul]

private def counitLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (hij : i.val < j.val) (h : M.Gen i j) : R.Carrier :=
  sumList R (allCellPaths M i j) (fun p => R.mul (f p) (counitPathCoeff M p hij h))

private theorem counitLin_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M linZero hij h = R.zero := by
  unfold counitLin linZero
  apply sumList_eq_zero_of_all; intro p _; exact ring_zero_mul R _

private theorem counitLin_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f g : CellPath M i j → R.Carrier) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (linAdd f g) hij h = R.add (counitLin M f hij h) (counitLin M g hij h) := by
  unfold counitLin linAdd
  rw [← sumList_add]
  apply sumList_congr; intro p _; exact R.right_distrib _ _ _

private theorem counitLin_smul {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (r : R.Carrier) (f : CellPath M i j → R.Carrier) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (linSmul r f) hij h = R.mul r (counitLin M f hij h) := by
  unfold counitLin linSmul
  rw [← sumList_mul_left]
  apply sumList_congr; intro p _; exact R.mul_assoc _ _ _

private theorem counitLin_neg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (fun p => R.neg (f p)) hij h = R.neg (counitLin M f hij h) := by
  unfold counitLin
  rw [← sumList_neg]
  apply sumList_congr; intro p _; exact ring_neg_mul R _ _

private theorem counitLin_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p : CellPath M i j) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (basisPath M p) hij h = counitPathCoeff M p hij h := by
  unfold counitLin
  rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M p)]
  · unfold basisPath
    cases decEqCellPath M p p with
    | isTrue _ => exact R.one_mul _
    | isFalse hf => exact absurd rfl hf
  · intro y _ hne
    unfold basisPath
    cases decEqCellPath M y p with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => exact ring_zero_mul R _

private theorem counitLin_prependGenLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (hik : i.val < k.val) (g : M.Gen i k)
    (f : CellPath M k j → R.Carrier) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (prependGenLin M hik g f) hij h = R.zero := by
  unfold counitLin prependGenLin
  apply sumList_eq_zero_of_all; intro p _
  cases p with
  | nil _ => exact absurd hij (Nat.lt_irrefl _)
  | cons c r =>
    cases c with
    | cons _ _ _ => exact ring_mul_zero R _
    | single hij' g' =>
      have hz : sumList R (allCellPaths M k j) (fun p' => R.mul (f p') (prependGenBasis M hik g p' (.cons (.single hij' g') r))) = R.zero := by
        apply sumList_eq_zero_of_all; intro p' _
        cases p' with
        | nil _ => exact ring_mul_zero R _
        | cons _ _ =>
          dsimp only [prependGenBasis]; unfold basisPath
          cases decEqCellPath M _ _ with
          | isTrue heq => cases heq
          | isFalse _ => exact ring_mul_zero R _
      rw [hz, ring_zero_mul]

private theorem counitLin_dTotalCell {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (c : BarCell M i j) (hij : i.val < j.val) (h : M.Gen i j) :
    counitLin M (dTotalCell M c) hij h = R.zero := by
  change counitLin M (linAdd (dCobarCell M c) (dBarCell M c)) hij h = R.zero
  rw [counitLin_add]
  cases c with
  | single _ _ =>
    change R.add (counitLin M linZero hij h) (counitLin M linZero hij h) = R.zero
    rw [counitLin_zero, R.zero_add]
  | @cons _ k _ hik g₁ rest =>
    cases rest with
    | single hkj g₂ =>
      have h1 : counitLin M (dCobarCell M (.cons hik g₁ (.single hkj g₂))) hij h =
          R.mul (signUnit R (M.genDeg g₂)) (M.compCoeff g₁ g₂ h) := by
        change counitLin M (linAdd
          (linSmul (signUnit R (M.genDeg g₂)) (basisPath M (.cons (.single hik g₁) (.cons (.single hkj g₂) (.nil j)))))
          (prependGenLin M hik g₁ linZero)) hij h = _
        rw [counitLin_add, counitLin_smul, counitLin_basis, counitLin_prependGenLin, R.add_zero]
        congr 1
        unfold counitPathCoeff
        rw [sumList_eq_of_mem_nodup R (M.nodup_genList k j) (M.mem_genList g₂)]
        · unfold counitPathCoeff
          cases M.genDecEq k j g₂ g₂ with
          | isTrue _ => exact R.one_mul _
          | isFalse hf => exact absurd rfl hf
        · intro u _ hne
          unfold counitPathCoeff
          cases M.genDecEq k j u g₂ with
          | isTrue heq => exact absurd heq hne
          | isFalse _ => exact ring_zero_mul R _
      have h2 : counitLin M (dBarCell M (.cons hik g₁ (.single hkj g₂))) hij h =
          R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ h) := by
        unfold counitLin
        have s1 : sumList R (allCellPaths M i j) (fun p =>
            R.mul (dBarCell M (.cons hik g₁ (.single hkj g₂)) p) (counitPathCoeff M p hij h)) =
            sumList R (allCellPaths M i j) (fun p =>
              sumList R (M.genList i j) (fun u =>
                R.mul (R.mul (signUnit R (M.genDeg g₂ - 1)) (M.compCoeff g₁ g₂ u))
                  (R.mul (basisPath M (.cons (.single (Nat.lt_trans hik hkj) u) (.nil j)) p)
                    (counitPathCoeff M p hij h)))) := by
          apply sumList_congr; intro p _
          dsimp only [dBarCell]
          rw [← sumList_mul_right]
          apply sumList_congr; intro u _; exact R.mul_assoc _ _ _
        rw [s1, sumList_swap]
        rw [sumList_eq_of_mem_nodup R (M.nodup_genList i j) (M.mem_genList h)]
        · rw [sumList_mul_left]
          have hb := counitLin_basis M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) hij h
          unfold counitLin at hb
          rw [hb]
          unfold counitPathCoeff
          cases M.genDecEq i j h h with
          | isTrue _ => exact R.mul_one _
          | isFalse hf => exact absurd rfl hf
        · intro u _ hne
          rw [sumList_mul_left]
          have hb := counitLin_basis M (.cons (.single (Nat.lt_trans hik hkj) u) (.nil j)) hij h
          unfold counitLin at hb
          rw [hb]
          unfold counitPathCoeff
          cases M.genDecEq i j h u with
          | isTrue heq => exact absurd heq.symm hne
          | isFalse _ => exact ring_mul_zero R _
      rw [h1, h2, ← R.right_distrib, signUnit_sub_one, R.add_comm, R.add_left_neg, ring_zero_mul]
    | @cons _ l _ hkl g₂ rest' =>
      have h1 : counitLin M (dCobarCell M (.cons hik g₁ (.cons hkl g₂ rest'))) hij h = R.zero := by
        change counitLin M (linAdd
          (linSmul _ (basisPath M (.cons (.single hik g₁) (.cons (.cons hkl g₂ rest') (.nil j)))))
          (prependGenLin M hik g₁ (dCobarCell M (.cons hkl g₂ rest')))) hij h = R.zero
        rw [counitLin_add, counitLin_smul, counitLin_basis, counitLin_prependGenLin, R.add_zero]
        have hz : counitPathCoeff M (.cons (.single hik g₁) (.cons (.cons hkl g₂ rest') (.nil j))) hij h = R.zero := by
          unfold counitPathCoeff
          apply sumList_eq_zero_of_all; intro u _; exact ring_zero_mul R _
        rw [hz, ring_mul_zero]
      have h2 : counitLin M (dBarCell M (.cons hik g₁ (.cons hkl g₂ rest'))) hij h = R.zero := by
        change counitLin M (linAdd (mergeHeadCell M hik g₁ (.cons hkl g₂ rest'))
          (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest')))) hij h = R.zero
        rw [counitLin_add, counitLin_prependGenLin, R.add_zero]
        unfold counitLin
        apply sumList_eq_zero_of_all; intro p _
        cases p with
        | nil _ => exact absurd hij (Nat.lt_irrefl _)
        | cons c' r' =>
          cases c' with
          | cons _ _ _ => exact ring_mul_zero R _
          | single h' g' =>
            have hz : mergeHeadCell M hik g₁ (.cons hkl g₂ rest') (.cons (.single h' g') r') = R.zero := by
              unfold mergeHeadCell
              apply sumList_eq_zero_of_all; intro u _
              unfold basisPath
              cases decEqCellPath M _ _ with
              | isTrue heq => cases heq
              | isFalse _ => exact ring_mul_zero R _
            rw [hz, ring_zero_mul]
      rw [h1, h2, R.zero_add]

private theorem counitLin_appendLeftLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (p₁ : CellPath M i k) (f : CellPath M k j → R.Carrier)
    (hik : i.val < k.val) (hkj : k.val < j.val) (h : M.Gen i j) :
    counitLin M (appendLeftLin M p₁ f) (Nat.lt_trans hik hkj) h =
      sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (counitPathCoeff M p₁ hik g₁) (counitLin M f hkj g₂)) (M.compCoeff g₁ g₂ h))) := by
  unfold counitLin appendLeftLin
  have s1 : sumList R (allCellPaths M i j) (fun p =>
      R.mul (sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) p)))
        (counitPathCoeff M p (Nat.lt_trans hik hkj) h)) =
      sumList R (allCellPaths M k j) (fun p₂ =>
        R.mul (f p₂) (counitPathCoeff M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h)) := by
    have s2 : sumList R (allCellPaths M i j) (fun p =>
        R.mul (sumList R (allCellPaths M k j) (fun p₂ => R.mul (f p₂) (basisPath M (cellPathAppend p₁ p₂) p)))
          (counitPathCoeff M p (Nat.lt_trans hik hkj) h)) =
        sumList R (allCellPaths M i j) (fun p =>
          sumList R (allCellPaths M k j) (fun p₂ =>
            R.mul (f p₂) (R.mul (basisPath M (cellPathAppend p₁ p₂) p) (counitPathCoeff M p (Nat.lt_trans hik hkj) h)))) := by
      apply sumList_congr; intro p _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₂ _; exact R.mul_assoc _ _ _
    rw [s2, sumList_swap]
    apply sumList_congr; intro p₂ _
    rw [sumList_mul_left]
    have hb := counitLin_basis M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h
    unfold counitLin at hb; rw [hb]
  rw [s1]
  have s3 : sumList R (allCellPaths M k j) (fun p₂ =>
      R.mul (f p₂) (counitPathCoeff M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h)) =
      sumList R (allCellPaths M k j) (fun p₂ =>
        sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (counitPathCoeff M p₁ hik g₁)
              (R.mul (R.mul (f p₂) (counitPathCoeff M p₂ hkj g₂)) (M.compCoeff g₁ g₂ h))))) := by
    apply sumList_congr; intro p₂ _
    rw [counitPathCoeff_append M p₁ p₂ hik hkj h, ← sumList_mul_left]
    apply sumList_congr; intro g₁ _
    rw [← sumList_mul_left]
    apply sumList_congr; intro g₂ _
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (f p₂) (counitPathCoeff M p₁ hik g₁),
      R.mul_assoc (counitPathCoeff M p₁ hik g₁), R.mul_assoc (counitPathCoeff M p₁ hik g₁)]
  rw [s3, sumList_swap]
  apply sumList_congr; intro g₁ _
  rw [sumList_swap]
  apply sumList_congr; intro g₂ _
  rw [sumList_mul_left, sumList_mul_right, ← R.mul_assoc]

private theorem counitLin_appendRightLin {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (f : CellPath M i k → R.Carrier) (p₂ : CellPath M k j)
    (hik : i.val < k.val) (hkj : k.val < j.val) (h : M.Gen i j) :
    counitLin M (appendRightLin M f p₂) (Nat.lt_trans hik hkj) h =
      sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (counitLin M f hik g₁) (counitPathCoeff M p₂ hkj g₂)) (M.compCoeff g₁ g₂ h))) := by
  unfold counitLin appendRightLin
  have s1 : sumList R (allCellPaths M i j) (fun p =>
      R.mul (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) p)))
        (counitPathCoeff M p (Nat.lt_trans hik hkj) h)) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (counitPathCoeff M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h)) := by
    have s2 : sumList R (allCellPaths M i j) (fun p =>
        R.mul (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (basisPath M (cellPathAppend p₁ p₂) p)))
          (counitPathCoeff M p (Nat.lt_trans hik hkj) h)) =
        sumList R (allCellPaths M i j) (fun p =>
          sumList R (allCellPaths M i k) (fun p₁ =>
            R.mul (f p₁) (R.mul (basisPath M (cellPathAppend p₁ p₂) p) (counitPathCoeff M p (Nat.lt_trans hik hkj) h)))) := by
      apply sumList_congr; intro p _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
    rw [s2, sumList_swap]
    apply sumList_congr; intro p₁ _
    rw [sumList_mul_left]
    have hb := counitLin_basis M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h
    unfold counitLin at hb; rw [hb]
  rw [s1]
  have s3 : sumList R (allCellPaths M i k) (fun p₁ =>
      R.mul (f p₁) (counitPathCoeff M (cellPathAppend p₁ p₂) (Nat.lt_trans hik hkj) h)) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (R.mul (f p₁) (counitPathCoeff M p₁ hik g₁)) (counitPathCoeff M p₂ hkj g₂))
              (M.compCoeff g₁ g₂ h)))) := by
    apply sumList_congr; intro p₁ _
    rw [counitPathCoeff_append M p₁ p₂ hik hkj h, ← sumList_mul_left]
    apply sumList_congr; intro g₁ _
    rw [← sumList_mul_left]
    apply sumList_congr; intro g₂ _
    rw [← R.mul_assoc, ← R.mul_assoc]
  rw [s3, sumList_swap]
  apply sumList_congr; intro g₁ _
  rw [sumList_swap]
  apply sumList_congr; intro g₂ _
  rw [sumList_mul_right, sumList_mul_right]

private theorem counitLin_dTotalPath {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (p : CellPath M i j) (hij : i.val < j.val) (h : M.Gen i j),
      counitLin M (dLeib M (dTotalCell M) p) hij h = R.zero
  | _, _, .nil _, hij, _ => absurd hij (Nat.lt_irrefl _)
  | i, j, .cons (k := k) c rest, hij, h => by
    change counitLin M (linAdd
      (appendLeftLin M (.cons c (.nil k)) (dLeib M (dTotalCell M) rest))
      (linSmul (signUnit R rest.deg) (appendRightLin M (dTotalCell M c) rest))) hij h = R.zero
    rw [counitLin_add, counitLin_smul]
    have hik : i.val < k.val := barCell_lt c
    cases rest with
    | nil _ =>
      have h1 : appendLeftLin M (.cons c (.nil j)) (dLeib M (dTotalCell M) (.nil j)) = linZero :=
        funext (appendLeftLin_zero M (.cons c (.nil j)))
      have h2 : appendRightLin M (dTotalCell M c) (.nil j) = dTotalCell M c :=
        funext (appendRightLin_nil M (dTotalCell M c))
      rw [h1, counitLin_zero, R.zero_add, h2, counitLin_dTotalCell M c hij h, ring_mul_zero]
    | cons c₂ r₂ =>
      have hkj : k.val < j.val := Nat.lt_of_lt_of_le (barCell_lt c₂) (cellPath_le r₂)
      have h1 : counitLin M (appendLeftLin M (.cons c (.nil k)) (dLeib M (dTotalCell M) (.cons c₂ r₂))) hij h = R.zero := by
        rw [counitLin_appendLeftLin M (.cons c (.nil k)) (dLeib M (dTotalCell M) (.cons c₂ r₂)) hik hkj h]
        apply sumList_eq_zero_of_all; intro g₁ _
        apply sumList_eq_zero_of_all; intro g₂ _
        rw [counitLin_dTotalPath M (.cons c₂ r₂) hkj g₂, ring_mul_zero, ring_zero_mul]
      have h2 : counitLin M (appendRightLin M (dTotalCell M c) (.cons c₂ r₂)) hij h = R.zero := by
        rw [counitLin_appendRightLin M (dTotalCell M c) (.cons c₂ r₂) hik hkj h]
        apply sumList_eq_zero_of_all; intro g₁ _
        apply sumList_eq_zero_of_all; intro g₂ _
        rw [counitLin_dTotalCell M c hik g₁, ring_zero_mul, ring_zero_mul]
      rw [h1, h2, ring_mul_zero, R.zero_add]

private theorem counitLin_comp {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} (f : CellPath M i k → R.Carrier) (g : CellPath M k j → R.Carrier)
    (hik : i.val < k.val) (hkj : k.val < j.val) (h : M.Gen i j) :
    counitLin M (barCobarComp M f g) (Nat.lt_trans hik hkj) h =
      sumList R (M.genList i k) (fun g₁ =>
        sumList R (M.genList k j) (fun g₂ =>
          R.mul (R.mul (counitLin M f hik g₁) (counitLin M g hkj g₂)) (M.compCoeff g₁ g₂ h))) := by
  unfold barCobarComp
  have hL : counitLin M (fun q => sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (appendLeftLin M p₁ g q)))
      (Nat.lt_trans hik hkj) h =
      sumList R (allCellPaths M i k) (fun p₁ =>
        R.mul (f p₁) (counitLin M (appendLeftLin M p₁ g) (Nat.lt_trans hik hkj) h)) := by
    unfold counitLin
    have s1 : sumList R (allCellPaths M i j) (fun q =>
        R.mul (sumList R (allCellPaths M i k) (fun p₁ => R.mul (f p₁) (appendLeftLin M p₁ g q)))
          (counitPathCoeff M q (Nat.lt_trans hik hkj) h)) =
        sumList R (allCellPaths M i j) (fun q =>
          sumList R (allCellPaths M i k) (fun p₁ =>
            R.mul (f p₁) (R.mul (appendLeftLin M p₁ g q) (counitPathCoeff M q (Nat.lt_trans hik hkj) h)))) := by
      apply sumList_congr; intro q _
      rw [← sumList_mul_right]
      apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
    rw [s1, sumList_swap]
    apply sumList_congr; intro p₁ _
    rw [sumList_mul_left]
  rw [hL]
  have s2 : sumList R (allCellPaths M i k) (fun p₁ =>
      R.mul (f p₁) (counitLin M (appendLeftLin M p₁ g) (Nat.lt_trans hik hkj) h)) =
      sumList R (allCellPaths M i k) (fun p₁ =>
        sumList R (M.genList i k) (fun g₁ =>
          sumList R (M.genList k j) (fun g₂ =>
            R.mul (R.mul (R.mul (f p₁) (counitPathCoeff M p₁ hik g₁)) (counitLin M g hkj g₂))
              (M.compCoeff g₁ g₂ h)))) := by
    apply sumList_congr; intro p₁ _
    rw [counitLin_appendLeftLin M p₁ g hik hkj h, ← sumList_mul_left]
    apply sumList_congr; intro g₁ _
    rw [← sumList_mul_left]
    apply sumList_congr; intro g₂ _
    rw [← R.mul_assoc, ← R.mul_assoc]
  rw [s2, sumList_swap]
  apply sumList_congr; intro g₁ _
  rw [sumList_swap]
  apply sumList_congr; intro g₂ _
  rw [sumList_mul_right, sumList_mul_right]; rfl

private def barCobarCounitMap {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : CochainMap ((barCobarDG M).Hom i j) ((minCatDG M).Hom i j) where
  fn {d} x :=
    { scalar := fun heq _ => x.coeff (heq ▸ CellPath.nil i)
      coeff := fun hij h => counitLin M x.coeff hij h
      deg_ok := fun hij h hne => by
        unfold counitLin
        apply sumList_eq_zero_of_all; intro p _
        by_cases hp : p.deg = d
        · rw [counitPathCoeff_deg M p hij h (by rw [hp]; exact hne), ring_mul_zero]
        · rw [x.deg_ok p hp, ring_zero_mul] }
  map_add x y := minCatHom_ext
    (fun _ _ => rfl)
    (fun hij h => counitLin_add M x.coeff y.coeff hij h)
  map_smul r x := minCatHom_ext
    (fun _ _ => rfl)
    (fun hij h => counitLin_smul M r x.coeff hij h)
  map_d {d} x := minCatHom_ext
    (fun heq _ => by
      subst heq
      change extLin M (dLeib M (dTotalCell M)) x.coeff (.nil i) = R.zero
      unfold extLin
      apply sumList_eq_zero_of_all; intro p _
      cases p with
      | nil _ => exact ring_mul_zero R _
      | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _))
    (fun hij h => by
      change counitLin M (extLin M (dLeib M (dTotalCell M)) x.coeff) hij h = R.zero
      unfold counitLin extLin
      have s1 : sumList R (allCellPaths M i j) (fun q =>
          R.mul (sumList R (allCellPaths M i j) (fun p => R.mul (x.coeff p) (dLeib M (dTotalCell M) p q)))
            (counitPathCoeff M q hij h)) =
          sumList R (allCellPaths M i j) (fun q =>
            sumList R (allCellPaths M i j) (fun p =>
              R.mul (x.coeff p) (R.mul (dLeib M (dTotalCell M) p q) (counitPathCoeff M q hij h)))) := by
        apply sumList_congr; intro q _
        rw [← sumList_mul_right]
        apply sumList_congr; intro p _; exact R.mul_assoc _ _ _
      rw [s1, sumList_swap]
      apply sumList_eq_zero_of_all; intro p _
      rw [sumList_mul_left]
      have hd := counitLin_dTotalPath M p hij h
      unfold counitLin at hd; rw [hd, ring_mul_zero])

private theorem barCobarCounit_map_comp {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i k j : Fin n} {m l : Int}
    (g : BarCobarHom M k j m) (f : BarCobarHom M i k l) :
    (barCobarCounitMap M i j).fn ((barCobarDG M).comp g f) =
      (minCatDG M).comp ((barCobarCounitMap M k j).fn g) ((barCobarCounitMap M i k).fn f) := by
  apply minCatHom_ext
  · intro heq hd
    cases heq
    change barCobarComp M f.coeff g.coeff (.nil i) = _
    by_cases hik : i = k
    · subst hik
      have hcomp : barCobarComp M f.coeff g.coeff (.nil i) = R.mul (f.coeff (.nil i)) (g.coeff (.nil i)) := by
        unfold barCobarComp appendLeftLin
        rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i i) (mem_allCellPaths M (.nil i))]
        · rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i i) (mem_allCellPaths M (.nil i))]
          · dsimp only [cellPathAppend]; unfold basisPath
            cases decEqCellPath M (.nil i) (.nil i) with
            | isTrue _ => rw [R.mul_one]
            | isFalse hf => exact absurd rfl hf
          · intro y _ hne
            cases y with
            | nil _ => exact absurd rfl hne
            | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
        · intro y _ hne
          cases y with
          | nil _ => exact absurd rfl hne
          | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
      rw [hcomp]
      change R.mul (f.coeff (.nil i)) (g.coeff (.nil i)) =
        (minCatComp M ((barCobarCounitMap M i i).fn g) ((barCobarCounitMap M i i).fn f)).scalar rfl hd
      unfold minCatComp; dsimp only
      rw [dif_pos rfl]
      by_cases hm : m = 0
      · subst hm
        have hl : l = 0 := by rw [Int.zero_add] at hd; exact hd
        subst hl
        rw [dif_pos rfl, dif_pos rfl, R.mul_comm]; rfl
      · rw [dif_neg hm, g.deg_ok (.nil i) (fun h => hm h.symm), ring_mul_zero]
    · have hz : barCobarComp M f.coeff g.coeff (.nil i) = R.zero := by
        unfold barCobarComp
        apply sumList_eq_zero_of_all; intro p₁ _
        have h1 : i.val ≤ k.val := cellPath_le p₁
        unfold appendLeftLin
        have h2 : sumList R (allCellPaths M k i) (fun p₂ => R.mul (g.coeff p₂) (basisPath M (cellPathAppend p₁ p₂) (.nil i))) = R.zero := by
          apply sumList_eq_zero_of_all; intro p₂ _
          have h3 : k.val ≤ i.val := cellPath_le p₂
          exact absurd (Fin.ext (Nat.le_antisymm h1 h3)) hik
        rw [h2, ring_mul_zero]
      rw [hz]
      change R.zero = (minCatComp M ((barCobarCounitMap M k i).fn g) ((barCobarCounitMap M i k).fn f)).scalar rfl hd
      unfold minCatComp; dsimp only
      rw [dif_neg hik]
  · intro hij h
    change counitLin M (barCobarComp M f.coeff g.coeff) hij h =
      (minCatComp M ((barCobarCounitMap M k j).fn g) ((barCobarCounitMap M i k).fn f)).coeff hij h
    by_cases hlt1 : i.val < k.val
    · by_cases hlt2 : k.val < j.val
      · rw [counitLin_comp M f.coeff g.coeff hlt1 hlt2 h]
        unfold minCatComp; dsimp only
        rw [dif_neg (fun heq => Nat.ne_of_lt hlt1 (congrArg Fin.val heq)),
            dif_neg (fun heq => Nat.ne_of_lt hlt2 (congrArg Fin.val heq)),
            dif_pos ⟨hlt1, hlt2⟩]
        rfl
      · have hk : k = j ∨ j.val < k.val := by
          rcases Nat.lt_or_ge k.val j.val with h1 | h2
          · exact absurd h1 hlt2
          · rcases Nat.eq_or_lt_of_le h2 with h3 | h4
            · exact Or.inl (Fin.ext h3.symm)
            · exact Or.inr h4
        rcases hk with rfl | hjk
        · have hcomp : barCobarComp M f.coeff g.coeff = linSmul (g.coeff (.nil k)) f.coeff := by
            funext q
            have hg : g.coeff = linSmul (g.coeff (.nil k)) (basisPath M (.nil k)) := by
              funext p
              cases p with
              | nil _ =>
                change g.coeff (.nil k) = R.mul (g.coeff (.nil k)) (basisPath M (.nil k) (.nil k))
                unfold basisPath
                cases decEqCellPath M (.nil k) (.nil k) with
                | isTrue _ => exact (R.mul_one _).symm
                | isFalse hf => exact absurd rfl hf
              | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
            have hsm : barCobarComp M f.coeff (linSmul (g.coeff (.nil k)) (basisPath M (.nil k))) q =
                R.mul (g.coeff (.nil k)) (barCobarComp M f.coeff (basisPath M (.nil k)) q) := by
              unfold barCobarComp
              rw [← sumList_mul_left]
              apply sumList_congr; intro p₁ _
              rw [appendLeftLin_smul, ← R.mul_assoc, R.mul_comm (f.coeff p₁), R.mul_assoc]
            have h1 := hsm; rw [← hg] at h1; rw [h1, barCobarComp_id_left]
          rw [hcomp, counitLin_smul]
          unfold minCatComp; dsimp only
          rw [dif_neg (fun heq => Nat.ne_of_lt hlt1 (congrArg Fin.val heq)), dif_pos rfl]
          by_cases hm : m = 0
          · subst hm; rw [dif_pos rfl]; rfl
          · rw [dif_neg hm, g.deg_ok (.nil k) (fun h => hm h.symm), ring_zero_mul]
        · have hz : barCobarComp M f.coeff g.coeff = linZero := by
            funext q; unfold barCobarComp
            apply sumList_eq_zero_of_all; intro p₁ _
            unfold appendLeftLin
            have hz2 : sumList R (allCellPaths M k j) (fun p₂ => R.mul (g.coeff p₂) (basisPath M (cellPathAppend p₁ p₂) q)) = R.zero := by
              apply sumList_eq_zero_of_all; intro p₂ _
              exact absurd (cellPath_le p₂) (Nat.not_le_of_gt hjk)
            rw [hz2, ring_mul_zero]
          rw [hz, counitLin_zero]
          unfold minCatComp; dsimp only
          rw [dif_neg (fun heq => Nat.ne_of_lt hlt1 (congrArg Fin.val heq)),
              dif_neg (fun heq => Nat.ne_of_gt hjk (congrArg Fin.val heq)),
              dif_neg (fun hpair => hlt2 hpair.2)]
    · have hi : i = k ∨ k.val < i.val := by
        rcases Nat.lt_or_ge i.val k.val with h1 | h2
        · exact absurd h1 hlt1
        · rcases Nat.eq_or_lt_of_le h2 with h3 | h4
          · exact Or.inl (Fin.ext h3.symm)
          · exact Or.inr h4
      rcases hi with rfl | hki
      · have hcomp : barCobarComp M f.coeff g.coeff = linSmul (f.coeff (.nil i)) g.coeff := by
          funext q
          have hf : f.coeff = linSmul (f.coeff (.nil i)) (basisPath M (.nil i)) := by
            funext p
            cases p with
            | nil _ =>
              change f.coeff (.nil i) = R.mul (f.coeff (.nil i)) (basisPath M (.nil i) (.nil i))
              unfold basisPath
              cases decEqCellPath M (.nil i) (.nil i) with
              | isTrue _ => exact (R.mul_one _).symm
              | isFalse hf => exact absurd rfl hf
            | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
          have hsm : barCobarComp M (linSmul (f.coeff (.nil i)) (basisPath M (.nil i))) g.coeff q =
              R.mul (f.coeff (.nil i)) (barCobarComp M (basisPath M (.nil i)) g.coeff q) := by
            unfold barCobarComp
            rw [← sumList_mul_left]
            apply sumList_congr; intro p₁ _; exact R.mul_assoc _ _ _
          have h1 := hsm; rw [← hf] at h1; rw [h1, barCobarComp_id_right]
        rw [hcomp, counitLin_smul]
        unfold minCatComp; dsimp only
        rw [dif_pos rfl]
        by_cases hl : l = 0
        · subst hl; rw [dif_pos rfl, R.mul_comm]; rfl
        · rw [dif_neg hl, f.deg_ok (.nil i) (fun h => hl h.symm), ring_zero_mul]
      · have hz : barCobarComp M f.coeff g.coeff = linZero := by
          funext q; unfold barCobarComp
          apply sumList_eq_zero_of_all; intro p₁ _
          exact absurd (cellPath_le p₁) (Nat.not_le_of_gt hki)
        rw [hz, counitLin_zero]
        unfold minCatComp; dsimp only
        rw [dif_neg (fun heq => Nat.ne_of_gt hki (congrArg Fin.val heq)),
            dif_neg (fun heq => Nat.ne_of_lt (Nat.lt_trans hki hij) (congrArg Fin.val heq)),
            dif_neg (fun hpair => hlt1 hpair.1)]

private def barCobarCounit {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    DGFunctor (barCobarDG M) (minCatDG M) where
  obj i := i
  map i j := barCobarCounitMap M i j
  map_id i := minCatHom_ext
    (fun _ _ => by
      change basisPath M (.nil i) (.nil i) = R.one
      unfold basisPath
      cases decEqCellPath M (.nil i) (.nil i) with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h)
    (fun hij _ => absurd hij (Nat.lt_irrefl _))
  map_comp g f := barCobarCounit_map_comp M g f

/-! ### Section 8b: HPL Contracting Homotopy & Quasi-Isomorphism of `barCobarCounit` -/

private def h0Basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : CellPath M i j → CellPath M i j → R.Carrier
  | .cons (.single hik g) (.cons c₂ rest) =>
    linSmul (signUnit R (CellPath.cons c₂ rest).deg) (basisPath M (.cons (.cons hik g c₂) rest))
  | _ => linZero

private def piBasis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : CellPath M i j → CellPath M i j → R.Carrier
  | .nil i => basisPath M (.nil i)
  | .cons (.single hij g) (.nil _) => basisPath M (.cons (.single hij g) (.nil _))
  | _ => linZero

private def etaEpsBasis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : CellPath M i j → CellPath M i j → R.Carrier
  | .nil i => basisPath M (.nil i)
  | p =>
    fun q =>
      if hij : i.val < j.val then
        sumList R (M.genList i j) (fun h =>
          R.mul (counitPathCoeff M p hij h) (basisPath M (.cons (.single hij h) (.nil j)) q))
      else R.zero

private theorem h0Basis_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) (hq : q.deg ≠ p.deg - 1) :
    h0Basis M p q = R.zero := by
  cases p with
  | nil _ => rfl
  | cons c₁ r₁ =>
    cases c₁ with
    | cons _ _ _ => rfl
    | single hik g =>
      cases r₁ with
      | nil _ => rfl
      | cons c₂ rest =>
        change R.mul (signUnit R _) (basisPath M (.cons (.cons hik g c₂) rest) q) = R.zero
        unfold basisPath
        cases decEqCellPath M q (.cons (.cons hik g c₂) rest) with
        | isTrue heq =>
          subst heq
          have hd : (CellPath.cons (.cons hik g c₂) rest).deg =
              (CellPath.cons (.single hik g) (.cons c₂ rest)).deg - 1 := by
            change ((M.genDeg g - 1) + c₂.deg) + rest.deg = (M.genDeg g + (c₂.deg + rest.deg)) - 1
            rw [Int.add_assoc, Int.add_comm (M.genDeg g - 1), ← Int.add_sub_assoc, Int.add_comm]
          exact absurd hd hq
        | isFalse _ => exact ring_mul_zero R _

private theorem Dh0_plus_h0D_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (p q : CellPath M i j),
      R.add (extLin M (dLeib M (dCobarCell M)) (h0Basis M p) q)
            (extLin M (h0Basis M) (dLeib M (dCobarCell M) p) q) =
      R.add (basisPath M p q) (R.neg (piBasis M p q))
  | i, _, .nil _, q => by
    change R.add (extLin M _ linZero q) (extLin M _ linZero q) =
      R.add (basisPath M (.nil i) q) (R.neg (basisPath M (.nil i) q))
    rw [extLin_zero, extLin_zero, R.zero_add, R.add_comm, R.add_left_neg]
  | i, j, .cons (.single hij g) (.nil _), q => by
    have hd : dLeib M (dCobarCell M) (.cons (.single hij g) (.nil j)) = linZero :=
      funext (dLeib_single_cell M (dCobarCell M) (.single hij g))
    change R.add (extLin M _ linZero q) (extLin M _ (dLeib M (dCobarCell M) (.cons (.single hij g) (.nil j))) q) =
      R.add (basisPath M (.cons (.single hij g) (.nil j)) q)
            (R.neg (basisPath M (.cons (.single hij g) (.nil j)) q))
    rw [hd, extLin_zero, extLin_zero, R.zero_add, R.add_comm, R.add_left_neg]
  | i, j, .cons (k := k) (.single hik g) (.cons c₂ rest), q => by
    have hD_h0 : extLin M (dLeib M (dCobarCell M)) (h0Basis M (.cons (.single hik g) (.cons c₂ rest))) q =
        R.add (basisPath M (.cons (.single hik g) (.cons c₂ rest)) q)
              (R.mul (signUnit R (CellPath.cons c₂ rest).deg)
                (prependGenLin M hik g (dLeib M (dCobarCell M) (.cons c₂ rest)) q)) := by
      change extLin M (dLeib M (dCobarCell M))
        (linSmul (signUnit R (CellPath.cons c₂ rest).deg) (basisPath M (.cons (.cons hik g c₂) rest))) q = _
      rw [extLin_smul, extLin_basis]
      have hstep : dLeib M (dCobarCell M) (.cons (.cons hik g c₂) rest) q =
          R.add (prependGenLin M hik g (dLeib M (dCobarCell M) (.cons c₂ rest)) q)
                (R.mul (signUnit R (CellPath.cons c₂ rest).deg) (basisPath M (.cons (.single hik g) (.cons c₂ rest)) q)) := by
        change R.add
            (appendLeftLin M (.cons (.cons hik g c₂) (.nil _)) (dLeib M (dCobarCell M) rest) q)
            (R.mul (signUnit R rest.deg)
              (appendRightLin M (linAdd
                (linSmul (signUnit R c₂.deg) (basisPath M (.cons (.single hik g) (.cons c₂ (.nil _)))))
                (prependGenLin M hik g (dCobarCell M c₂))) rest q)) =
          R.add
            (prependGenLin M hik g (linAdd
              (appendLeftLin M (.cons c₂ (.nil _)) (dLeib M (dCobarCell M) rest))
              (linSmul (signUnit R rest.deg) (appendRightLin M (dCobarCell M c₂) rest))) q)
            (R.mul (signUnit R (c₂.deg + rest.deg)) (basisPath M (.cons (.single hik g) (.cons c₂ rest)) q))
        rw [appendRightLin_add, appendRightLin_smul, appendRightLin_basis,
          prependGenLin_add, prependGenLin_smul, prependGenLin_appendLeftLin_cons,
          prependGenLin_appendRightLin M hik g (dCobarCell M c₂) rest (dCobarCell_nil M c₂),
          R.left_distrib, ← R.mul_assoc, R.mul_comm (signUnit R rest.deg) (signUnit R c₂.deg),
          ← signUnit_add, R.add_comm (R.mul (signUnit R (c₂.deg + rest.deg)) _) _,
          ← R.add_assoc]
        rfl
      rw [hstep, R.left_distrib, ← R.mul_assoc, signUnit_mul_self, R.one_mul, R.add_comm]
    have hh0_D : extLin M (h0Basis M) (dLeib M (dCobarCell M) (.cons (.single hik g) (.cons c₂ rest))) q =
        R.neg (R.mul (signUnit R (CellPath.cons c₂ rest).deg)
          (prependGenLin M hik g (dLeib M (dCobarCell M) (.cons c₂ rest)) q)) := by
      have hd : dLeib M (dCobarCell M) (.cons (.single hik g) (.cons c₂ rest)) =
          appendLeftLin M (.cons (.single hik g) (.nil k)) (dLeib M (dCobarCell M) (.cons c₂ rest)) := by
        funext r
        change R.add (appendLeftLin M (.cons (.single hik g) (.nil k)) (dLeib M (dCobarCell M) (.cons c₂ rest)) r)
          (R.mul _ (appendRightLin M linZero (.cons c₂ rest) r)) = _
        rw [appendRightLin_zero, ring_mul_zero, R.add_zero]
      rw [hd]
      unfold extLin appendLeftLin
      dsimp only [cellPathAppend]
      have s1 : sumList R (allCellPaths M i j) (fun r =>
          R.mul (sumList R (allCellPaths M k j) (fun p' =>
            R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) p')
              (basisPath M (.cons (.single hik g) p') r))) (h0Basis M r q)) =
          sumList R (allCellPaths M k j) (fun p' =>
            R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) p') (h0Basis M (.cons (.single hik g) p') q)) := by
        have s2 : sumList R (allCellPaths M i j) (fun r =>
            R.mul (sumList R (allCellPaths M k j) (fun p' =>
              R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) p')
                (basisPath M (.cons (.single hik g) p') r))) (h0Basis M r q)) =
            sumList R (allCellPaths M i j) (fun r =>
              sumList R (allCellPaths M k j) (fun p' =>
                R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) p')
                  (R.mul (basisPath M (.cons (.single hik g) p') r) (h0Basis M r q)))) := by
          apply sumList_congr; intro r _
          rw [← sumList_mul_right]
          apply sumList_congr; intro p' _; exact R.mul_assoc _ _ _
        rw [s2, sumList_swap]
        apply sumList_congr; intro p' _
        rw [sumList_mul_left]
        have hb := extLin_basis M (h0Basis M) (.cons (.single hik g) p') q
        unfold extLin at hb; rw [hb]
      rw [s1]
      unfold prependGenLin
      rw [← ring_neg_mul, ← sumList_mul_left]
      apply sumList_congr; intro p' _
      cases p' with
      | nil _ =>
        change R.mul _ R.zero = R.mul _ (R.mul _ R.zero)
        rw [ring_mul_zero, ring_mul_zero]
      | cons cc rr =>
        by_cases hp' : (CellPath.cons cc rr).deg = (CellPath.cons c₂ rest).deg + 1
        · change R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) (.cons cc rr))
              (R.mul (signUnit R (CellPath.cons cc rr).deg) (basisPath M (.cons (.cons hik g cc) rr) q)) =
            R.mul (R.neg (signUnit R (CellPath.cons c₂ rest).deg))
              (R.mul (dLeib M (dCobarCell M) (.cons c₂ rest) (.cons cc rr)) (basisPath M (.cons (.cons hik g cc) rr) q))
          rw [hp', signUnit_add_one, ← R.mul_assoc,
            R.mul_comm (dLeib M (dCobarCell M) (.cons c₂ rest) (.cons cc rr)) (R.neg _), R.mul_assoc]
        · rw [dLeib_deg_ok M (dCobarCell M) (dCobarCell_deg M) (.cons c₂ rest) (.cons cc rr) hp',
            ring_zero_mul, ring_zero_mul, ring_mul_zero]
    rw [hD_h0, hh0_D, R.add_assoc, R.add_comm (R.mul _ _) (R.neg _), R.add_left_neg, R.add_zero]
    change basisPath M (.cons (.single hik g) (.cons c₂ rest)) q =
      R.add (basisPath M (.cons (.single hik g) (.cons c₂ rest)) q) (R.neg R.zero)
    rw [ring_neg_zero, R.add_zero]
  | i, j, .cons (k := k) (.cons (k := m) him g c₁) rest, q => by
    change R.add (extLin M _ linZero q) (extLin M (h0Basis M) (dLeib M (dCobarCell M) (.cons (.cons him g c₁) rest)) q) =
      R.add (basisPath M (.cons (.cons him g c₁) rest) q) (R.neg R.zero)
    rw [extLin_zero, R.zero_add, ring_neg_zero, R.add_zero]
    change extLin M (h0Basis M) (linAdd
      (appendLeftLin M (.cons (.cons him g c₁) (.nil k)) (dLeib M (dCobarCell M) rest))
      (linSmul (signUnit R rest.deg) (appendRightLin M (linAdd
        (linSmul (signUnit R c₁.deg) (basisPath M (.cons (.single him g) (.cons c₁ (.nil k)))))
        (prependGenLin M him g (dCobarCell M c₁))) rest))) q = _
    rw [extLin_add, extLin_smul,
      show appendRightLin M (linAdd
        (linSmul (signUnit R c₁.deg) (basisPath M (.cons (.single him g) (.cons c₁ (.nil k)))))
        (prependGenLin M him g (dCobarCell M c₁))) rest =
        linAdd (linSmul (signUnit R c₁.deg) (basisPath M (cellPathAppend (.cons (.single him g) (.cons c₁ (.nil k))) rest)))
          (appendRightLin M (prependGenLin M him g (dCobarCell M c₁)) rest) from funext (fun r => by
            rw [appendRightLin_add, appendRightLin_smul, appendRightLin_basis]),
      extLin_add, extLin_smul, extLin_basis]
    have hK1 : extLin M (h0Basis M) (appendLeftLin M (.cons (.cons him g c₁) (.nil k)) (dLeib M (dCobarCell M) rest)) q = R.zero := by
      unfold extLin
      apply sumList_eq_zero_of_all; intro r _
      cases r with
      | nil _ => exact ring_mul_zero R _
      | cons cc rr =>
        cases cc with
        | cons _ _ _ => exact ring_mul_zero R _
        | single h' g' =>
          have hz : appendLeftLin M (.cons (.cons him g c₁) (.nil k)) (dLeib M (dCobarCell M) rest) (.cons (.single h' g') rr) = R.zero := by
            unfold appendLeftLin
            apply sumList_eq_zero_of_all; intro p₂ _
            unfold basisPath
            cases decEqCellPath M _ _ with
            | isTrue heq => cases heq
            | isFalse _ => exact ring_mul_zero R _
          rw [hz, ring_zero_mul]
    have hK2 : extLin M (h0Basis M) (appendRightLin M (prependGenLin M him g (dCobarCell M c₁)) rest) q = R.zero := by
      rw [show appendRightLin M (prependGenLin M him g (dCobarCell M c₁)) rest =
        prependGenLin M him g (appendRightLin M (dCobarCell M c₁) rest) from
          funext (fun r => (prependGenLin_appendRightLin M him g (dCobarCell M c₁) rest (dCobarCell_nil M c₁) r).symm)]
      unfold extLin prependGenLin
      apply sumList_eq_zero_of_all; intro r _
      cases r with
      | nil _ => exact ring_mul_zero R _
      | cons cc rr =>
        cases cc with
        | cons _ _ _ => exact ring_mul_zero R _
        | single h' g' =>
          have hz : sumList R (allCellPaths M m j) (fun p' =>
              R.mul (appendRightLin M (dCobarCell M c₁) rest p') (prependGenBasis M him g p' (.cons (.single h' g') rr))) = R.zero := by
            apply sumList_eq_zero_of_all; intro p' _
            cases p' with
            | nil _ => exact ring_mul_zero R _
            | cons _ _ =>
              dsimp only [prependGenBasis]; unfold basisPath
              cases decEqCellPath M _ _ with
              | isTrue heq => cases heq
              | isFalse _ => exact ring_mul_zero R _
          rw [hz, ring_zero_mul]
    rw [hK1, hK2, R.zero_add, R.add_zero]
    change R.mul (signUnit R rest.deg) (R.mul (signUnit R c₁.deg)
      (R.mul (signUnit R (c₁.deg + rest.deg)) (basisPath M (.cons (.cons him g c₁) rest) q))) = _
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (signUnit R rest.deg) (signUnit R c₁.deg),
      ← signUnit_add, signUnit_mul_self, R.one_mul]

private theorem P_pi_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) :
    extLin M (dLeib M (dBarCell M)) (piBasis M p) q = R.zero := by
  cases p with
  | nil _ =>
    change extLin M (dLeib M (dBarCell M)) (basisPath M (.nil _)) q = R.zero
    rw [extLin_basis]; rfl
  | cons c r =>
    cases c with
    | cons _ _ _ => exact extLin_zero M _ q
    | single hij g =>
      cases r with
      | cons _ _ => exact extLin_zero M _ q
      | nil _ =>
        change extLin M (dLeib M (dBarCell M)) (basisPath M (.cons (.single hij g) (.nil _))) q = R.zero
        rw [extLin_basis, dLeib_single_cell]; rfl

private theorem etaEps_h0_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) :
    extLin M (etaEpsBasis M) (h0Basis M p) q = R.zero := by
  cases p with
  | nil _ => exact extLin_zero M _ q
  | cons c₁ r₁ =>
    cases c₁ with
    | cons _ _ _ => exact extLin_zero M _ q
    | single hik g =>
      cases r₁ with
      | nil _ => exact extLin_zero M _ q
      | cons c₂ rest =>
        change extLin M (etaEpsBasis M)
          (linSmul (signUnit R _) (basisPath M (.cons (.cons hik g c₂) rest))) q = R.zero
        rw [extLin_smul, extLin_basis]
        unfold etaEpsBasis
        dsimp only
        split
        · rename_i hij
          have hz : sumList R (M.genList i j) (fun h =>
              R.mul (counitPathCoeff M (.cons (.cons hik g c₂) rest) hij h)
                (basisPath M (.cons (.single hij h) (.nil j)) q)) = R.zero := by
            apply sumList_eq_zero_of_all; intro h _
            exact ring_zero_mul R _
          rw [hz, ring_mul_zero]
        · exact ring_mul_zero R _

private theorem etaEps_pi_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) :
    extLin M (etaEpsBasis M) (piBasis M p) q = piBasis M p q := by
  cases p with
  | nil _ =>
    change extLin M (etaEpsBasis M) (basisPath M (.nil _)) q = basisPath M (.nil _) q
    rw [extLin_basis]; rfl
  | cons c r =>
    cases c with
    | cons _ _ _ => exact extLin_zero M _ q
    | single hij g =>
      cases r with
      | cons _ _ => exact extLin_zero M _ q
      | nil _ =>
        change extLin M (etaEpsBasis M) (basisPath M (.cons (.single hij g) (.nil j))) q =
          basisPath M (.cons (.single hij g) (.nil j)) q
        rw [extLin_basis]
        unfold etaEpsBasis
        dsimp only
        rw [dif_pos hij]
        rw [sumList_eq_of_mem_nodup R (M.nodup_genList i j) (M.mem_genList g)]
        · unfold counitPathCoeff
          cases M.genDecEq i j g g with
          | isTrue _ => exact R.one_mul _
          | isFalse hf => exact absurd rfl hf
        · intro u _ hne
          unfold counitPathCoeff
          cases M.genDecEq i j u g with
          | isTrue heq => exact absurd heq hne
          | isFalse _ => exact ring_zero_mul R _

private theorem etaEps_dTotal_basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) :
    extLin M (etaEpsBasis M) (dLeib M (dTotalCell M) p) q = R.zero := by
  by_cases hij : i.val < j.val
  · unfold extLin
    have s1 : sumList R (allCellPaths M i j) (fun r => R.mul (dLeib M (dTotalCell M) p r) (etaEpsBasis M r q)) =
        sumList R (allCellPaths M i j) (fun r =>
          sumList R (M.genList i j) (fun h =>
            R.mul (R.mul (dLeib M (dTotalCell M) p r) (counitPathCoeff M r hij h))
              (basisPath M (.cons (.single hij h) (.nil j)) q))) := by
      apply sumList_congr; intro r _
      cases r with
      | nil _ => exact absurd hij (Nat.lt_irrefl _)
      | cons cc rr =>
        unfold etaEpsBasis; dsimp only; rw [dif_pos hij, ← sumList_mul_left]
        apply sumList_congr; intro h _; exact (R.mul_assoc _ _ _).symm
    rw [s1, sumList_swap]
    apply sumList_eq_zero_of_all; intro h _
    rw [sumList_mul_right]
    have hd := counitLin_dTotalPath M p hij h
    unfold counitLin at hd; rw [hd, ring_zero_mul]
  · cases p with
    | nil _ => exact extLin_zero M _ q
    | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) hij

private theorem dBarCell_len_one {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (c : BarCell M i j) (q : CellPath M i j),
      cellPathLen q ≠ 1 → dBarCell M c q = R.zero
  | _, _, .single _ _, _, _ => rfl
  | i, j, .cons hik g₁ (.single hkj g₂), q, hne => by
    change sumList R (M.genList i j) (fun h =>
      R.mul _ (basisPath M (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) q)) = R.zero
    apply sumList_eq_zero_of_all; intro h _
    unfold basisPath
    cases decEqCellPath M q (.cons (.single (Nat.lt_trans hik hkj) h) (.nil j)) with
    | isTrue heq => subst heq; exact absurd rfl hne
    | isFalse _ => exact ring_mul_zero R _
  | i, j, .cons hik g₁ (.cons (k := l) hkl g₂ rest), q, hne => by
    change R.add (mergeHeadCell M hik g₁ (.cons hkl g₂ rest) q)
      (prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)) q) = R.zero
    have h1 : mergeHeadCell M hik g₁ (.cons hkl g₂ rest) q = R.zero := by
      unfold mergeHeadCell
      apply sumList_eq_zero_of_all; intro h _
      unfold basisPath
      cases decEqCellPath M q (.cons (.cons (Nat.lt_trans hik hkl) h rest) (.nil j)) with
      | isTrue heq => subst heq; exact absurd rfl hne
      | isFalse _ => exact ring_mul_zero R _
    have h2 : prependGenLin M hik g₁ (dBarCell M (.cons hkl g₂ rest)) q = R.zero := by
      unfold prependGenLin
      apply sumList_eq_zero_of_all; intro p _
      by_cases hp : cellPathLen p = 1
      · cases p with
        | nil _ => exact ring_mul_zero R _
        | cons cc rr =>
          dsimp only [prependGenBasis]; unfold basisPath
          cases decEqCellPath M q (.cons (.cons hik g₁ cc) rr) with
          | isTrue heq => subst heq; exact absurd hp hne
          | isFalse _ => exact ring_mul_zero R _
      · rw [dBarCell_len_one M (.cons hkl g₂ rest) p hp, ring_zero_mul]
    rw [h1, h2, R.zero_add]

private theorem dBarPath_preserves_len {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    ∀ {i j : Fin n} (p q : CellPath M i j),
      cellPathLen q ≠ cellPathLen p → dLeib M (dBarCell M) p q = R.zero
  | _, _, .nil _, _, _ => rfl
  | i, j, .cons (k := k) c rest, q, hne => by
    change R.add
      (appendLeftLin M (.cons c (.nil k)) (dLeib M (dBarCell M) rest) q)
      (R.mul (signUnit R rest.deg) (appendRightLin M (dBarCell M c) rest q)) = R.zero
    have h1 : appendLeftLin M (.cons c (.nil k)) (dLeib M (dBarCell M) rest) q = R.zero := by
      unfold appendLeftLin
      dsimp only [cellPathAppend]
      apply sumList_eq_zero_of_all; intro p₂ _
      by_cases hp₂ : cellPathLen p₂ = cellPathLen rest
      · unfold basisPath
        cases decEqCellPath M q (.cons c p₂) with
        | isTrue heq =>
          subst heq
          exact absurd (congrArg (1 + ·) hp₂) hne
        | isFalse _ => exact ring_mul_zero R _
      · rw [dBarPath_preserves_len M rest p₂ hp₂, ring_zero_mul]
    have h2 : appendRightLin M (dBarCell M c) rest q = R.zero := by
      unfold appendRightLin
      apply sumList_eq_zero_of_all; intro p₁ _
      by_cases hp₁ : cellPathLen p₁ = 1
      · cases p₁ with
        | nil _ =>
          change 0 = 1 at hp₁; exact absurd hp₁ (by decide)
        | cons cc rr =>
          cases rr with
          | cons cc2 rr2 =>
            have hge : 2 ≤ 1 + (1 + cellPathLen rr2) := Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) 1) 1
            change 1 + (1 + cellPathLen rr2) = 1 at hp₁
            rw [hp₁] at hge; exact absurd hge (by decide)
          | nil _ =>
            dsimp only [cellPathAppend]; unfold basisPath
            cases decEqCellPath M q (.cons cc rest) with
            | isTrue heq => subst heq; exact absurd rfl hne
            | isFalse _ => exact ring_mul_zero R _
      · rw [dBarCell_len_one M c p₁ hp₁, ring_zero_mul]
    rw [h1, h2, ring_mul_zero, R.zero_add]

private def Ph0Basis {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) : R.Carrier :=
  extLin M (dLeib M (dBarCell M)) (h0Basis M p) q

private theorem Ph0Basis_len_drop {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) (h : cellPathLen p ≤ cellPathLen q) :
    Ph0Basis M p q = R.zero := by
  unfold Ph0Basis
  cases p with
  | nil _ => exact extLin_zero M _ q
  | cons c₁ r₁ =>
    cases c₁ with
    | cons _ _ _ => exact extLin_zero M _ q
    | single hik g =>
      cases r₁ with
      | nil _ => exact extLin_zero M _ q
      | cons c₂ rest =>
        change extLin M (dLeib M (dBarCell M))
          (linSmul (signUnit R _) (basisPath M (.cons (.cons hik g c₂) rest))) q = R.zero
        rw [extLin_smul, extLin_basis]
        have hne : cellPathLen q ≠ cellPathLen (.cons (.cons hik g c₂) rest) := by
          intro heq
          have hlt : 1 + cellPathLen rest < 1 + (1 + cellPathLen rest) :=
            Nat.add_lt_add_left (Nat.lt_add_of_pos_left (Nat.succ_pos 0)) 1
          change cellPathLen (.cons (.cons hik g c₂) rest) <
            cellPathLen (.cons (.single hik g) (.cons c₂ rest)) at hlt
          rw [← heq] at hlt
          exact Nat.not_lt_of_ge h hlt
        rw [dBarPath_preserves_len M _ q hne, ring_mul_zero]

private theorem Ph0Basis_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (p q : CellPath M i j) (hq : q.deg ≠ p.deg) :
    Ph0Basis M p q = R.zero := by
  unfold Ph0Basis extLin
  apply sumList_eq_zero_of_all; intro r _
  by_cases hr : r.deg = p.deg - 1
  · have hq' : q.deg ≠ r.deg + 1 := by
      rw [hr, Int.sub_add_cancel]; exact hq
    rw [dLeib_deg_ok M (dBarCell M) (dBarCell_deg M) r q hq', ring_mul_zero]
  · rw [h0Basis_deg M p r hr, ring_zero_mul]

private def iterNegPh0 {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : Nat → (CellPath M i j → R.Carrier) → (CellPath M i j → R.Carrier)
  | 0, f => f
  | k + 1, f => fun q => R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) q)

private theorem iterNegPh0_len_bound {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : ∀ (k : Nat) (f : CellPath M i j → R.Carrier) (q : CellPath M i j),
      (∀ p, cellPathLen q + k ≤ cellPathLen p → f p = R.zero) →
      iterNegPh0 M k f q = R.zero
  | 0, f, q, hge => hge q (Nat.le_refl _)
  | k + 1, f, q, hge => by
    change R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) q) = R.zero
    have hz : extLin M (Ph0Basis M) (iterNegPh0 M k f) q = R.zero := by
      unfold extLin
      apply sumList_eq_zero_of_all; intro r _
      by_cases hr : cellPathLen r ≤ cellPathLen q
      · rw [Ph0Basis_len_drop M r q hr, ring_mul_zero]
      · have hr' : cellPathLen q + 1 ≤ cellPathLen r := Nat.lt_of_not_ge hr
        have hrec := iterNegPh0_len_bound M k f r (fun p hp => hge p (by
          have h1 : cellPathLen q + (k + 1) ≤ cellPathLen r + k := by
            have := Nat.add_le_add_right hr' k
            rw [Nat.add_assoc, Nat.add_comm 1 k] at this
            exact this
          exact Nat.le_trans h1 hp))
        rw [hrec, ring_zero_mul]
    rw [hz, ring_neg_zero]

private theorem iterNegPh0_vanish {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    iterNegPh0 M (n + 1) f q = R.zero := by
  apply iterNegPh0_len_bound M (n + 1) f q
  intro p hp
  have hle : cellPathLen p ≤ n := Nat.le_trans (cellPathLen_le_span p) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt j.isLt))
  have hge : n + 1 ≤ cellPathLen p := Nat.le_trans (Nat.le_add_left (n + 1) (cellPathLen q)) hp
  exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hge) (Nat.not_lt_of_ge hle)

private def sumIterNegPh0 {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : Nat → (CellPath M i j → R.Carrier) → (CellPath M i j → R.Carrier)
  | 0, _ => linZero
  | k + 1, f => linAdd (sumIterNegPh0 M k f) (iterNegPh0 M k f)

private def T_op {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) : CellPath M i j → R.Carrier :=
  sumIterNegPh0 M (n + 1) f

private theorem iterNegPh0_add {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : ∀ (k : Nat) (f g : CellPath M i j → R.Carrier) (q : CellPath M i j),
      iterNegPh0 M k (linAdd f g) q = R.add (iterNegPh0 M k f q) (iterNegPh0 M k g q)
  | 0, _, _, _ => rfl
  | k + 1, f, g, q => by
    change R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k (linAdd f g)) q) =
      R.add (R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) q))
            (R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k g) q))
    rw [show iterNegPh0 M k (linAdd f g) = linAdd (iterNegPh0 M k f) (iterNegPh0 M k g) from
      funext (iterNegPh0_add M k f g), extLin_add, ring_neg_add]

private theorem iterNegPh0_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : ∀ (k : Nat) (q : CellPath M i j), iterNegPh0 M k linZero q = R.zero
  | 0, _ => rfl
  | k + 1, q => by
    change R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k linZero) q) = R.zero
    rw [show iterNegPh0 M k linZero = linZero from funext (iterNegPh0_zero M k), extLin_zero, ring_neg_zero]

private theorem iterNegPh0_comm_Ph0 {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : ∀ (k : Nat) (f : CellPath M i j → R.Carrier) (q : CellPath M i j),
      iterNegPh0 M k (extLin M (Ph0Basis M) f) q = extLin M (Ph0Basis M) (iterNegPh0 M k f) q
  | 0, _, _ => rfl
  | k + 1, f, q => by
    change R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k (extLin M (Ph0Basis M) f)) q) =
      extLin M (Ph0Basis M) (fun r => R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) r)) q
    rw [show iterNegPh0 M k (extLin M (Ph0Basis M) f) = extLin M (Ph0Basis M) (iterNegPh0 M k f) from
      funext (iterNegPh0_comm_Ph0 M k f), extLin_neg]

private theorem sumIterNegPh0_telescope {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} : ∀ (k : Nat) (f : CellPath M i j → R.Carrier) (q : CellPath M i j),
      R.add (sumIterNegPh0 M k f q) (extLin M (Ph0Basis M) (sumIterNegPh0 M k f) q) =
        R.add (f q) (R.neg (iterNegPh0 M k f q))
  | 0, f, q => by
    change R.add R.zero (extLin M (Ph0Basis M) linZero q) = R.add (f q) (R.neg (f q))
    rw [extLin_zero, R.zero_add, R.add_comm, R.add_left_neg]
  | k + 1, f, q => by
    change R.add (R.add (sumIterNegPh0 M k f q) (iterNegPh0 M k f q))
      (extLin M (Ph0Basis M) (linAdd (sumIterNegPh0 M k f) (iterNegPh0 M k f)) q) =
      R.add (f q) (R.neg (R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) q)))
    rw [extLin_add, ring_neg_neg]
    have hIH := sumIterNegPh0_telescope M k f q
    have hre : ∀ (a b c d : R.Carrier),
        R.add (R.add a b) (R.add c d) = R.add (R.add (R.add a c) b) d := by
      intro a b c d
      rw [R.add_assoc a b _, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d,
        ← R.add_assoc a c _, ← R.add_assoc (R.add a c) b d]
    rw [hre, hIH, R.add_assoc (f q), R.add_left_neg, R.add_zero]

private theorem T_left_inv {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    R.add (T_op M f q) (extLin M (Ph0Basis M) (T_op M f) q) = f q := by
  unfold T_op
  rw [sumIterNegPh0_telescope, iterNegPh0_vanish, ring_neg_zero, R.add_zero]

private theorem T_right_inv {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    T_op M (linAdd f (extLin M (Ph0Basis M) f)) q = f q := by
  have hcomm : ∀ (k : Nat) (q : CellPath M i j),
      sumIterNegPh0 M k (extLin M (Ph0Basis M) f) q = extLin M (Ph0Basis M) (sumIterNegPh0 M k f) q := by
    intro k; induction k with
    | zero => intro q; exact (extLin_zero M _ q).symm
    | succ k ih =>
      intro q
      change R.add (sumIterNegPh0 M k (extLin M (Ph0Basis M) f) q) (iterNegPh0 M k (extLin M (Ph0Basis M) f) q) =
        extLin M (Ph0Basis M) (linAdd (sumIterNegPh0 M k f) (iterNegPh0 M k f)) q
      rw [ih q, iterNegPh0_comm_Ph0, extLin_add]
  have hadd : ∀ (k : Nat) (g₁ g₂ : CellPath M i j → R.Carrier) (q : CellPath M i j),
      sumIterNegPh0 M k (linAdd g₁ g₂) q = R.add (sumIterNegPh0 M k g₁ q) (sumIterNegPh0 M k g₂ q) := by
    intro k g₁ g₂; induction k with
    | zero => intro _; exact (R.zero_add R.zero).symm
    | succ k ih =>
      intro q
      change R.add (sumIterNegPh0 M k (linAdd g₁ g₂) q) (iterNegPh0 M k (linAdd g₁ g₂) q) =
        R.add (R.add (sumIterNegPh0 M k g₁ q) (iterNegPh0 M k g₁ q))
              (R.add (sumIterNegPh0 M k g₂ q) (iterNegPh0 M k g₂ q))
      rw [ih q, iterNegPh0_add]
      rw [R.add_assoc (sumIterNegPh0 M k g₁ q), ← R.add_assoc (sumIterNegPh0 M k g₂ q),
        R.add_comm (sumIterNegPh0 M k g₂ q) (iterNegPh0 M k g₁ q),
        R.add_assoc (iterNegPh0 M k g₁ q), ← R.add_assoc (sumIterNegPh0 M k g₁ q)]
  unfold T_op
  rw [hadd, hcomm]
  exact T_left_inv M f q

private theorem T_op_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (d : Int)
    (hf : ∀ p, p.deg ≠ d → f p = R.zero) (q : CellPath M i j) (hq : q.deg ≠ d) :
    T_op M f q = R.zero := by
  have hiter : ∀ (k : Nat) (q : CellPath M i j), q.deg ≠ d → iterNegPh0 M k f q = R.zero := by
    intro k; induction k with
    | zero => intro q hq; exact hf q hq
    | succ k ih =>
      intro q hq
      change R.neg (extLin M (Ph0Basis M) (iterNegPh0 M k f) q) = R.zero
      have hz : extLin M (Ph0Basis M) (iterNegPh0 M k f) q = R.zero := by
        unfold extLin
        apply sumList_eq_zero_of_all; intro p _
        by_cases hp : p.deg = d
        · rw [Ph0Basis_deg M p q (by rw [hp]; exact hq), ring_mul_zero]
        · rw [ih p hp, ring_zero_mul]
      rw [hz, ring_neg_zero]
  have hsum : ∀ (k : Nat), sumIterNegPh0 M k f q = R.zero := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change R.add (sumIterNegPh0 M k f q) (iterNegPh0 M k f q) = R.zero
      rw [ih, hiter k q hq, R.zero_add]
  exact hsum (n + 1)

private theorem T_op_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (q : CellPath M i j) : T_op M linZero q = R.zero := by
  have hsum : ∀ (k : Nat), sumIterNegPh0 M k linZero q = R.zero := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change R.add (sumIterNegPh0 M k linZero q) (iterNegPh0 M k linZero q) = R.zero
      rw [ih, iterNegPh0_zero, R.zero_add]
  exact hsum (n + 1)

private theorem extLin_P_sq_zero {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M (dLeib M (dBarCell M)) (extLin M (dLeib M (dBarCell M)) f) q = R.zero := by
  rw [extLin_comp]; unfold extLin
  apply sumList_eq_zero_of_all; intro p _
  dsimp only
  have hsq := dLeib_sq_zero_of_cell M (dBarCell M) (dBarCell_deg M) (dBar_dBar_cell M) p q
  unfold extLin at hsq; rw [hsq, ring_mul_zero]

private theorem extLin_DP_plus_PD {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    R.add (extLin M (dLeib M (dCobarCell M)) (extLin M (dLeib M (dBarCell M)) f) q)
          (extLin M (dLeib M (dBarCell M)) (extLin M (dLeib M (dCobarCell M)) f) q) = R.zero := by
  rw [extLin_comp, extLin_comp]; unfold extLin
  rw [← sumList_add]
  apply sumList_eq_zero_of_all; intro p _
  dsimp only
  rw [← R.left_distrib]
  have ha := dLeib_anticomm_of_cell M (dCobarCell M) (dBarCell M) (dCobarCell_deg M) (dBarCell_deg M)
    (dCobar_dBar_anticomm_cell M) p q
  unfold extLin at ha; rw [ha, ring_mul_zero]

private theorem extLin_Dh0_plus_h0D {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    R.add (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) f) q)
          (extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) f) q) =
      R.add (f q) (R.neg (extLin M (piBasis M) f q)) := by
  rw [extLin_comp, extLin_comp]
  have hLHS : R.add
      (extLin M (fun p r => extLin M (dLeib M (dCobarCell M)) (h0Basis M p) r) f q)
      (extLin M (fun p r => extLin M (h0Basis M) (dLeib M (dCobarCell M) p) r) f q) =
      sumList R (allCellPaths M i j) (fun p => R.mul (f p) (R.add (basisPath M p q) (R.neg (piBasis M p q)))) := by
    unfold extLin
    rw [← sumList_add]
    apply sumList_congr; intro p _
    dsimp only; rw [← R.left_distrib]
    have hd := Dh0_plus_h0D_basis M p q
    unfold extLin at hd; rw [hd]
  rw [hLHS]
  have hsplit : sumList R (allCellPaths M i j) (fun p => R.mul (f p) (R.add (basisPath M p q) (R.neg (piBasis M p q)))) =
      R.add (extLin M (basisPath M) f q) (R.neg (extLin M (piBasis M) f q)) := by
    unfold extLin
    rw [← sumList_neg, ← sumList_add]
    apply sumList_congr; intro p _
    rw [R.left_distrib, ring_mul_neg]
  rw [hsplit, extLin_id]

private theorem extLin_Ph0_eq {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M (Ph0Basis M) f q = extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) f) q := by
  rw [extLin_comp]; rfl

private theorem extLin_dTotal_eq {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M (dLeib M (dTotalCell M)) f q =
      R.add (extLin M (dLeib M (dCobarCell M)) f q) (extLin M (dLeib M (dBarCell M)) f q) := by
  unfold extLin
  rw [← sumList_add]
  apply sumList_congr; intro p _
  have hd : dLeib M (dTotalCell M) p q = R.add (dLeib M (dCobarCell M) p q) (dLeib M (dBarCell M) p q) :=
    dLeib_add M (dCobarCell M) (dBarCell M) p q
  rw [hd, R.left_distrib]

-- The 6-line HPL miracle: T (D + P) = D T!
private theorem T_intertwines_dTotal_D {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    T_op M (extLin M (dLeib M (dTotalCell M)) f) q =
      extLin M (dLeib M (dCobarCell M)) (T_op M f) q := by
  let X : CellPath M i j → R.Carrier := fun r =>
    R.add (T_op M (extLin M (dLeib M (dTotalCell M)) f) r)
          (R.neg (extLin M (dLeib M (dCobarCell M)) (T_op M f) r))
  have hcomm : ∀ (g : CellPath M i j → R.Carrier) (r : CellPath M i j),
      R.add (extLin M (dLeib M (dCobarCell M)) g r)
            (extLin M (Ph0Basis M) (extLin M (dLeib M (dCobarCell M)) g) r) =
      R.add (extLin M (dLeib M (dCobarCell M)) (linAdd g (extLin M (Ph0Basis M) g)) r)
            (extLin M (dLeib M (dBarCell M)) g r) := by
    intro g r
    rw [extLin_Ph0_eq]
    have hh0D : extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) g) =
        fun p => R.add (R.add (g p) (R.neg (extLin M (piBasis M) g p)))
                       (R.neg (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) p)) := by
      funext p
      have h := extLin_Dh0_plus_h0D M g p
      have h1 := congrArg (fun t => R.add t (R.neg (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) p))) h
      rw [R.add_comm (extLin M (dLeib M (dCobarCell M)) _ p), R.add_assoc,
        R.add_comm _ (R.neg _), R.add_left_neg, R.add_zero] at h1
      exact h1
    rw [hh0D]
    have hPpi : extLin M (dLeib M (dBarCell M)) (extLin M (piBasis M) g) r = R.zero := by
      rw [extLin_comp]; unfold extLin
      apply sumList_eq_zero_of_all; intro p _; dsimp only
      have hp := P_pi_basis M p r; unfold extLin at hp; rw [hp, ring_mul_zero]
    have hPDh0 : extLin M (dLeib M (dBarCell M))
        (fun p => R.neg (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) p)) r =
        extLin M (dLeib M (dCobarCell M)) (extLin M (Ph0Basis M) g) r := by
      rw [extLin_neg, show extLin M (Ph0Basis M) g = extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) g) from
        funext (extLin_Ph0_eq M g)]
      have ha := extLin_DP_plus_PD M (extLin M (h0Basis M) g) r
      have h1 := congrArg (fun t => R.add t (R.neg (extLin M (dLeib M (dBarCell M)) (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g)) r))) ha
      rw [R.zero_add, R.add_assoc, R.add_comm _ (R.neg _), R.add_left_neg, R.add_zero] at h1
      exact h1.symm
    change R.add (extLin M (dLeib M (dCobarCell M)) g r)
      (extLin M (dLeib M (dBarCell M)) (linAdd (linAdd g (fun p => R.neg (extLin M (piBasis M) g p)))
        (fun p => R.neg (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) p))) r) = _
    rw [extLin_add, extLin_add, extLin_neg, hPpi, ring_neg_zero, R.add_zero, hPDh0, extLin_add,
      R.add_comm (extLin M (dLeib M (dBarCell M)) g r), ← R.add_assoc]
  have hIdPh0_X : ∀ r, R.add (X r) (extLin M (Ph0Basis M) X r) = R.zero := by
    intro r
    have h1 : R.add (X r) (extLin M (Ph0Basis M) X r) =
        R.add
          (R.add (T_op M (extLin M (dLeib M (dTotalCell M)) f) r)
                 (extLin M (Ph0Basis M) (T_op M (extLin M (dLeib M (dTotalCell M)) f)) r))
          (R.neg (R.add (extLin M (dLeib M (dCobarCell M)) (T_op M f) r)
                        (extLin M (Ph0Basis M) (extLin M (dLeib M (dCobarCell M)) (T_op M f)) r))) := by
      have hX : extLin M (Ph0Basis M) X r =
          R.add (extLin M (Ph0Basis M) (T_op M (extLin M (dLeib M (dTotalCell M)) f)) r)
                (R.neg (extLin M (Ph0Basis M) (extLin M (dLeib M (dCobarCell M)) (T_op M f)) r)) := by
        change extLin M (Ph0Basis M) (linAdd (T_op M (extLin M (dLeib M (dTotalCell M)) f))
          (fun p => R.neg (extLin M (dLeib M (dCobarCell M)) (T_op M f) p))) r = _
        rw [extLin_add, extLin_neg]
      rw [hX, ring_neg_add]
      change R.add (R.add _ _) (R.add _ _) = R.add (R.add _ _) (R.add _ _)
      rw [R.add_assoc (T_op M _ r), ← R.add_assoc (R.neg (extLin M (dLeib M (dCobarCell M)) (T_op M f) r)),
        R.add_comm (R.neg (extLin M (dLeib M (dCobarCell M)) (T_op M f) r)),
        R.add_assoc (extLin M (Ph0Basis M) (T_op M (extLin M (dLeib M (dTotalCell M)) f)) r),
        ← R.add_assoc (T_op M _ r)]
    rw [h1, T_left_inv, hcomm (T_op M f) r]
    rw [show linAdd (T_op M f) (extLin M (Ph0Basis M) (T_op M f)) = f from funext (T_left_inv M f)]
    rw [extLin_dTotal_eq, ring_neg_add]
    have hPf : R.add (R.add (extLin M (dLeib M (dCobarCell M)) f r) (extLin M (dLeib M (dBarCell M)) f r))
        (R.add (R.neg (extLin M (dLeib M (dCobarCell M)) f r)) (R.neg (extLin M (dLeib M (dBarCell M)) (T_op M f) r))) =
        extLin M (dLeib M (dBarCell M)) (fun p => R.add (f p) (R.neg (T_op M f p))) r := by
      have hre : ∀ (a b c : R.Carrier),
          R.add (R.add a b) (R.add (R.neg a) c) = R.add b c := by
        intro a b c
        rw [R.add_comm a b, R.add_assoc b a _, ← R.add_assoc a (R.neg a) c,
          R.add_comm a (R.neg a), R.add_left_neg, R.zero_add]
      rw [hre]
      change _ = extLin M (dLeib M (dBarCell M)) (linAdd f (fun p => R.neg (T_op M f p))) r
      rw [extLin_add, extLin_neg]
    rw [hPf]
    have hdiff : (fun p => R.add (f p) (R.neg (T_op M f p))) = extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) (T_op M f)) := by
      funext p
      have htl := T_left_inv M f p
      have h2 := congrArg (fun t => R.add t (R.neg (T_op M f p))) htl
      rw [R.add_comm (T_op M f p), R.add_assoc, R.add_comm (T_op M f p) (R.neg _), R.add_left_neg, R.add_zero] at h2
      rw [← h2, extLin_Ph0_eq]
    rw [hdiff, extLin_P_sq_zero]
  have hX0 : X q = R.zero := by
    rw [← T_right_inv M X q, show linAdd X (extLin M (Ph0Basis M) X) = linZero from funext hIdPh0_X, T_op_zero]
  have hres := congrArg (fun t => R.add t (extLin M (dLeib M (dCobarCell M)) (T_op M f) q)) hX0
  rw [R.zero_add] at hres
  change R.add (R.add (T_op M (extLin M (dLeib M (dTotalCell M)) f) q)
    (R.neg (extLin M (dLeib M (dCobarCell M)) (T_op M f) q)))
    (extLin M (dLeib M (dCobarCell M)) (T_op M f) q) = _ at hres
  rw [R.add_assoc, R.add_left_neg, R.add_zero] at hres
  exact hres

-- Step 4: pi (T f) = etaEps f!
private theorem pi_T_eq_etaEps {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    extLin M (piBasis M) (T_op M f) q = extLin M (etaEpsBasis M) f q := by
  have hkey : ∀ (g : CellPath M i j → R.Carrier),
      extLin M (etaEpsBasis M) (linAdd g (extLin M (Ph0Basis M) g)) q = extLin M (piBasis M) g q := by
    intro g
    rw [extLin_add, show extLin M (Ph0Basis M) g = extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) g) from
      funext (extLin_Ph0_eq M g)]
    have hD_plus_P : R.add (extLin M (etaEpsBasis M) (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g)) q)
                           (extLin M (etaEpsBasis M) (extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) g)) q) = R.zero := by
      rw [← extLin_add, show (fun r => R.add (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) r)
        (extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) g) r)) =
        extLin M (dLeib M (dTotalCell M)) (extLin M (h0Basis M) g) from
          funext (fun r => (extLin_dTotal_eq M _ r).symm)]
      rw [extLin_comp]; unfold extLin
      apply sumList_eq_zero_of_all; intro p _; dsimp only
      have he := etaEps_dTotal_basis M p q; unfold extLin at he; rw [he, ring_mul_zero]
    have hDh0 : extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g) =
        fun p => R.add (R.add (g p) (R.neg (extLin M (piBasis M) g p)))
                       (R.neg (extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) g) p)) := by
      funext p
      have h := extLin_Dh0_plus_h0D M g p
      have h1 := congrArg (fun t => R.add t (R.neg (extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) g) p))) h
      rw [R.add_assoc, R.add_comm _ (R.neg _), R.add_left_neg, R.add_zero] at h1
      exact h1
    have hEtaDh0 : extLin M (etaEpsBasis M) (extLin M (dLeib M (dCobarCell M)) (extLin M (h0Basis M) g)) q =
        R.add (extLin M (etaEpsBasis M) g q) (R.neg (extLin M (piBasis M) g q)) := by
      rw [hDh0]
      change extLin M (etaEpsBasis M) (linAdd (linAdd g (fun p => R.neg (extLin M (piBasis M) g p)))
        (fun p => R.neg (extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) g) p))) q = _
      rw [extLin_add, extLin_add, extLin_neg, extLin_neg]
      have heta_pi : extLin M (etaEpsBasis M) (extLin M (piBasis M) g) q = extLin M (piBasis M) g q := by
        rw [extLin_comp]; unfold extLin
        apply sumList_congr; intro p _; dsimp only
        have hp := etaEps_pi_basis M p q; unfold extLin at hp; rw [hp]
      have heta_h0 : extLin M (etaEpsBasis M) (extLin M (h0Basis M) (extLin M (dLeib M (dCobarCell M)) g)) q = R.zero := by
        rw [extLin_comp]; unfold extLin
        apply sumList_eq_zero_of_all; intro p _; dsimp only
        have hh := etaEps_h0_basis M p q; unfold extLin at hh; rw [hh, ring_mul_zero]
      rw [heta_pi, heta_h0, ring_neg_zero, R.add_zero]
    rw [hEtaDh0] at hD_plus_P
    have hres := congrArg (fun t => R.add t (extLin M (piBasis M) g q)) hD_plus_P
    rw [R.zero_add, R.add_comm (R.add (extLin M (etaEpsBasis M) g q) (R.neg (extLin M (piBasis M) g q))),
      R.add_assoc, R.add_assoc (extLin M (etaEpsBasis M) g q), R.add_left_neg, R.add_zero] at hres
    rw [R.add_comm] at hres
    exact hres
  have h := hkey (T_op M f)
  rw [show linAdd (T_op M f) (extLin M (Ph0Basis M) (T_op M f)) = f from funext (T_left_inv M f)] at h
  exact h.symm

-- Step 5: Master HPL Contracting Homotopy Equation: (D+P) H + H (D+P) = id - etaEps!
private def H_op {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) : CellPath M i j → R.Carrier :=
  extLin M (h0Basis M) (T_op M f)

private theorem H_op_deg {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (d : Int)
    (hf : ∀ p, p.deg ≠ d → f p = R.zero) (q : CellPath M i j) (hq : q.deg ≠ d - 1) :
    H_op M f q = R.zero := by
  unfold H_op extLin
  apply sumList_eq_zero_of_all; intro p _
  by_cases hp : p.deg = d
  · rw [h0Basis_deg M p q (by rw [hp]; exact hq), ring_mul_zero]
  · rw [T_op_deg M f d hf p hp, ring_zero_mul]

private theorem HPL_homotopy_eq {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} (f : CellPath M i j → R.Carrier) (q : CellPath M i j) :
    R.add (extLin M (dLeib M (dTotalCell M)) (H_op M f) q)
          (H_op M (extLin M (dLeib M (dTotalCell M)) f) q) =
      R.add (f q) (R.neg (extLin M (etaEpsBasis M) f q)) := by
  unfold H_op
  rw [extLin_dTotal_eq,
    show T_op M (extLin M (dLeib M (dTotalCell M)) f) = extLin M (dLeib M (dCobarCell M)) (T_op M f) from
      funext (T_intertwines_dTotal_D M f)]
  rw [R.add_assoc, R.add_comm (extLin M (dLeib M (dBarCell M)) (extLin M (h0Basis M) (T_op M f)) q),
    ← R.add_assoc, extLin_Dh0_plus_h0D, ← extLin_Ph0_eq]
  rw [R.add_assoc (T_op M f q), R.add_comm (R.neg (extLin M (piBasis M) (T_op M f) q)),
    ← R.add_assoc, T_left_inv, pi_T_eq_etaEps]

private def minCatCohomVal {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    {i j : Fin n} {d : Int} : Cohom ((minCatDG M).Hom i j) d → MinCatHom M i j d :=
  Quot.lift (fun x => x.val) (fun a b hab => by
    rcases hab with ⟨m, hm, w, hw⟩
    subst hm
    have hdw : ((minCatDG M).Hom i j).d w = ((minCatDG M).Hom i j).zero (m + 1) := rfl
    rw [hdw] at hw
    have h1 := congrArg (fun t => ((minCatDG M).Hom i j).add t b.val) hw
    rw [((minCatDG M).Hom i j).zero_add, ((minCatDG M).Hom i j).add_assoc,
      ((minCatDG M).Hom i j).add_left_neg, ((minCatDG M).Hom i j).add_zero] at h1
    exact h1.symm)

private theorem barCobarCounit_isQuasiIso {R : CommRingData} {n : Nat} (M : DirectedMinCat R n)
    (i j : Fin n) : IsQuasiIso (barCobarCounitMap M i j) := by
  intro d
  refine ⟨?_, ?_⟩
  · -- Injectivity on H^d
    intro a b hab
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y hxy => ?_)) hab
    apply Quot.sound
    have heq_eps : (barCobarCounitMap M i j).fn x.val = (barCobarCounitMap M i j).fn y.val :=
      congrArg (minCatCohomVal M) hxy
    let z : BarCobarHom M i j d := ((barCobarDG M).Hom i j).add x.val (((barCobarDG M).Hom i j).neg y.val)
    have hz_cocycle : ((barCobarDG M).Hom i j).d z = ((barCobarDG M).Hom i j).zero (d + 1) := by
      apply barCobarHom_ext; intro q
      change extLin M (dLeib M (dTotalCell M)) (linAdd x.val.coeff (fun p => R.neg (y.val.coeff p))) q = R.zero
      rw [extLin_add, extLin_neg]
      have hx0 : extLin M (dLeib M (dTotalCell M)) x.val.coeff q = R.zero := congrArg (fun u => u.coeff q) x.property
      have hy0 : extLin M (dLeib M (dTotalCell M)) y.val.coeff q = R.zero := congrArg (fun u => u.coeff q) y.property
      rw [hx0, hy0, ring_neg_zero, R.zero_add]
    have hetaEps_z : ∀ q, extLin M (etaEpsBasis M) z.coeff q = R.zero := by
      intro q
      by_cases hij : i.val < j.val
      · unfold extLin
        have s1 : sumList R (allCellPaths M i j) (fun p => R.mul (z.coeff p) (etaEpsBasis M p q)) =
            sumList R (allCellPaths M i j) (fun p =>
              sumList R (M.genList i j) (fun h =>
                R.mul (R.mul (z.coeff p) (counitPathCoeff M p hij h))
                  (basisPath M (.cons (.single hij h) (.nil j)) q))) := by
          apply sumList_congr; intro p _
          cases p with
          | nil _ => exact absurd hij (Nat.lt_irrefl _)
          | cons cc rr =>
            unfold etaEpsBasis; dsimp only; rw [dif_pos hij, ← sumList_mul_left]
            apply sumList_congr; intro h _; exact (R.mul_assoc _ _ _).symm
        rw [s1, sumList_swap]
        apply sumList_eq_zero_of_all; intro h _
        rw [sumList_mul_right]
        have hcz : counitLin M z.coeff hij h = R.zero := by
          have h1 : ((barCobarCounitMap M i j).fn x.val).coeff hij h =
                    ((barCobarCounitMap M i j).fn y.val).coeff hij h :=
            congrArg (fun f => f.coeff hij h) heq_eps
          change counitLin M (linAdd x.val.coeff (fun p => R.neg (y.val.coeff p))) hij h = R.zero
          rw [counitLin_add, counitLin_neg]
          change R.add (((barCobarCounitMap M i j).fn x.val).coeff hij h)
                       (R.neg (((barCobarCounitMap M i j).fn y.val).coeff hij h)) = R.zero
          rw [h1, R.add_comm, R.add_left_neg]
        unfold counitLin at hcz; rw [hcz, ring_zero_mul]
      · by_cases heq : i = j
        · subst heq
          unfold extLin
          rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i i) (mem_allCellPaths M (.nil i))]
          · by_cases hd : d = 0
            · subst hd
              have h1 : ((barCobarCounitMap M i i).fn x.val).scalar rfl rfl =
                        ((barCobarCounitMap M i i).fn y.val).scalar rfl rfl :=
                congrArg (fun f => f.scalar rfl rfl) heq_eps
              have hz0 : z.coeff (.nil i) = R.zero := by
                change R.add (x.val.coeff (.nil i)) (R.neg (y.val.coeff (.nil i))) = R.zero
                change x.val.coeff (.nil i) = y.val.coeff (.nil i) at h1
                rw [h1, R.add_comm, R.add_left_neg]
              rw [hz0, ring_zero_mul]
            · rw [z.deg_ok (.nil i) (fun h => hd h.symm), ring_zero_mul]
          · intro p _ hne
            cases p with
            | nil _ => exact absurd rfl hne
            | cons c r => exact absurd (Nat.lt_of_lt_of_le (barCell_lt c) (cellPath_le r)) (Nat.lt_irrefl _)
        · unfold extLin
          apply sumList_eq_zero_of_all; intro p _
          have hle := cellPath_le p
          rcases Nat.eq_or_lt_of_le hle with h1 | h2
          · exact absurd (Fin.ext h1) heq
          · exact absurd h2 hij
    refine ⟨d - 1, Int.sub_add_cancel d 1, ⟨H_op M z.coeff, H_op_deg M z.coeff d z.deg_ok⟩, ?_⟩
    apply barCobarHom_ext; intro q
    refine (cast_barCobarHom_coeff _ _ q).trans ?_
    have hhpl := HPL_homotopy_eq M z.coeff q
    have hdz : extLin M (dLeib M (dTotalCell M)) z.coeff = linZero := by
      funext r; exact congrArg (fun u => u.coeff r) hz_cocycle
    rw [hdz, show H_op M linZero q = R.zero from by unfold H_op; rw [show T_op M linZero = linZero from funext (T_op_zero M)]; exact extLin_zero M _ q,
      R.add_zero, hetaEps_z q, ring_neg_zero, R.add_zero] at hhpl
    exact hhpl
  · -- Surjectivity on H^d
    intro b
    refine Quot.inductionOn b (fun y => ?_)
    let eta_y : BarCobarHom M i j d :=
      { coeff := fun q =>
          match q with
          | .nil _ =>
            if hd : d = 0 then y.val.scalar rfl hd else R.zero
          | .cons (.single hij g) (.nil _) => y.val.coeff hij g
          | _ => R.zero
        deg_ok := fun q hq => by
          cases q with
          | nil _ =>
            dsimp only
            split
            · rename_i hd; exact absurd hd.symm hq
            · rfl
          | cons c r =>
            cases c with
            | cons _ _ _ => rfl
            | single hij g =>
              cases r with
              | cons _ _ => rfl
              | nil _ =>
                apply y.val.deg_ok hij g
                intro heq; apply hq
                change M.genDeg g + 0 = d; rw [Int.add_zero, heq] }
    have heta_cocycle : ((barCobarDG M).Hom i j).d eta_y = ((barCobarDG M).Hom i j).zero (d + 1) := by
      apply barCobarHom_ext; intro q
      change extLin M (dLeib M (dTotalCell M)) eta_y.coeff q = R.zero
      unfold extLin
      apply sumList_eq_zero_of_all; intro p _
      cases p with
      | nil _ => exact ring_mul_zero R _
      | cons c r =>
        cases c with
        | cons _ _ _ => exact ring_zero_mul R _
        | single hij g =>
          cases r with
          | cons _ _ => exact ring_zero_mul R _
          | nil _ =>
            rw [dLeib_single_cell]; change R.mul _ (R.add R.zero R.zero) = R.zero
            rw [R.zero_add, ring_mul_zero]
    refine ⟨Quot.mk _ ⟨eta_y, heta_cocycle⟩, ?_⟩
    apply Quot.sound
    have heq_y : (barCobarCounitMap M i j).fn eta_y = y.val := by
      apply minCatHom_ext
      · intro heq hd
        cases heq; cases hd
        change (if h : (0 : Int) = 0 then y.val.scalar rfl h else R.zero) = y.val.scalar rfl rfl
        rw [dif_pos rfl]
      · intro hij h
        change counitLin M eta_y.coeff hij h = y.val.coeff hij h
        unfold counitLin
        rw [sumList_eq_of_mem_nodup R (nodup_allCellPaths M i j) (mem_allCellPaths M (.cons (.single hij h) (.nil j)))]
        · change R.mul (y.val.coeff hij h) (counitPathCoeff M (.cons (.single hij h) (.nil j)) hij h) = _
          unfold counitPathCoeff
          cases M.genDecEq i j h h with
          | isTrue _ => exact R.mul_one _
          | isFalse hf => exact absurd rfl hf
        · intro p _ hne
          cases p with
          | nil _ => exact absurd hij (Nat.lt_irrefl _)
          | cons c r =>
            cases c with
            | cons _ _ _ => exact ring_zero_mul R _
            | single hij' g =>
              cases r with
              | cons _ _ => exact ring_zero_mul R _
              | nil _ =>
                unfold counitPathCoeff
                cases M.genDecEq i j h g with
                | isTrue heq => subst heq; exact absurd rfl hne
                | isFalse _ => exact ring_mul_zero R _
    rw [heq_y]
    refine ⟨d - 1, Int.sub_add_cancel d 1, ((minCatDG M).Hom i j).zero (d - 1), ?_⟩
    have hz : ∀ (m : Int) (hm : m + 1 = d),
        hm ▸ ((minCatDG M).Hom i j).d (((minCatDG M).Hom i j).zero m) = ((minCatDG M).Hom i j).zero d := by
      intro m hm; cases hm; rfl
    rw [hz (d - 1) (Int.sub_add_cancel d 1), ((minCatDG M).Hom i j).add_comm, ((minCatDG M).Hom i j).add_left_neg]

private theorem barCobarCounit_isQuasiEquiv {R : CommRingData} {n : Nat} (M : DirectedMinCat R n) :
    IsQuasiEquiv (barCobarCounit M) := by
  refine ⟨fun i j => barCobarCounit_isQuasiIso M i j, ?_⟩
  intro y
  refine ⟨y, (minCatDG M).id y, (minCatDG M).id y, (minCatDG M).d_id y, (minCatDG M).d_id y, ?_, ?_⟩
  · refine ⟨-1, by decide, ((minCatDG M).Hom y y).zero (-1), ?_⟩
    change ((minCatDG M).Hom y y).zero 0 =
      ((minCatDG M).Hom y y).add ((minCatDG M).comp ((minCatDG M).id y) ((minCatDG M).id y))
        (((minCatDG M).Hom y y).neg ((minCatDG M).id y))
    have hid : (minCatDG M).comp ((minCatDG M).id y) ((minCatDG M).id y) = (minCatDG M).id y :=
      (minCatDG M).comp_id ((minCatDG M).id y)
    rw [hid, ((minCatDG M).Hom y y).add_comm, ((minCatDG M).Hom y y).add_left_neg]; rfl
  · refine ⟨-1, by decide, ((minCatDG M).Hom y y).zero (-1), ?_⟩
    change ((minCatDG M).Hom y y).zero 0 =
      ((minCatDG M).Hom y y).add ((minCatDG M).comp ((minCatDG M).id y) ((minCatDG M).id y))
        (((minCatDG M).Hom y y).neg ((minCatDG M).id y))
    have hid : (minCatDG M).comp ((minCatDG M).id y) ((minCatDG M).id y) = (minCatDG M).id y :=
      (minCatDG M).comp_id ((minCatDG M).id y)
    rw [hid, ((minCatDG M).Hom y y).add_comm, ((minCatDG M).Hom y y).add_left_neg]; rfl

private theorem part2_theorem :
    ∀ (R : CommRingData) (n : Nat) (M : DirectedMinCat R n),
      ∃ (Mdg B : DGCategory R) (hObM : Mdg.Ob = Fin n) (hObB : B.Ob = Fin n)
        (hHomM : ∀ i j d, (Mdg.Hom (hObM ▸ i) (hObM ▸ j)).Carrier d = MinCatHom M i j d)
        (hHomB : ∀ i j d, (B.Hom (hObB ▸ i) (hObB ▸ j)).Carrier d = BarCobarHom M i j d)
        (ε : DGFunctor B Mdg),
        IsStrictlyDirected Mdg hObM ∧
        IsMinimalRealization M Mdg hObM hHomM ∧
        IsStrictlyDirected B hObB ∧
        IsFiniteCellBarCobar M B hObB hHomB ∧
        IsQuasiEquiv ε ∧
        IsMoritaEquiv ε := by
  intro R n M
  exact ⟨minCatDG M, barCobarDG M, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    barCobarCounit M,
    minCatDG_strictlyDirected M,
    minCatDG_isMinimalRealization M,
    barCobarDG_strictlyDirected M,
    barCobarDG_isFiniteCellBarCobar M,
    barCobarCounit_isQuasiEquiv M,
    isQuasiEquiv_isMoritaEquiv (barCobarCounit M) (barCobarCounit_isQuasiEquiv M)⟩

/-! ## Section 9: Concrete 4-Object Mapping Cone Witness over ℤ (Part 4) and Main Solution -/

private def toInt (x : intRing.Carrier) : Int := x

private def signInt (d : Int) : Int := toInt (signUnit intRing d)

private theorem signInt_add_one (d : Int) : signInt (d + 1) = - signInt d :=
  signUnit_add_one intRing d

private theorem signInt_add (m n : Int) : signInt (m + n) = signInt m * signInt n :=
  signUnit_add intRing m n

private def exIdx : Fin 4 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit
  | ⟨3, _⟩ => Bool

private def exSum (a : Fin 4) (f : exIdx a → Int) : Int :=
  match a with
  | ⟨0, _⟩ => f ()
  | ⟨1, _⟩ => f ()
  | ⟨2, _⟩ => f ()
  | ⟨3, _⟩ => f false + f true

private theorem exSum_add : ∀ (a : Fin 4) (f g : exIdx a → Int),
    exSum a (fun u => f u + g u) = exSum a f + exSum a g
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl
  | ⟨2, _⟩, _, _ => rfl
  | ⟨3, _⟩, f, g => by
    dsimp only [exSum]
    rw [Int.add_assoc, ← Int.add_assoc (g false), Int.add_comm (g false) (f true),
      Int.add_assoc (f true), ← Int.add_assoc]

private theorem exSum_neg : ∀ (a : Fin 4) (f : exIdx a → Int),
    exSum a (fun u => - f u) = - exSum a f
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, _ => rfl
  | ⟨3, _⟩, f => by dsimp only [exSum]; rw [Int.neg_add]

private theorem exSum_mul_left : ∀ (a : Fin 4) (c : Int) (f : exIdx a → Int),
    c * exSum a f = exSum a (fun u => c * f u)
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl
  | ⟨2, _⟩, _, _ => rfl
  | ⟨3, _⟩, c, f => Int.mul_add c (f false) (f true)

private theorem exSum_mul_right : ∀ (a : Fin 4) (f : exIdx a → Int) (c : Int),
    exSum a f * c = exSum a (fun u => f u * c)
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl
  | ⟨2, _⟩, _, _ => rfl
  | ⟨3, _⟩, f, c => Int.add_mul (f false) (f true) c

private theorem exSum_swap : ∀ (a b : Fin 4) (f : exIdx a → exIdx b → Int),
    exSum a (fun u => exSum b (fun v => f u v)) = exSum b (fun v => exSum a (fun u => f u v))
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨3, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨3, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨3, _⟩, _ => rfl
  | ⟨3, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨3, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨3, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨3, _⟩, ⟨3, _⟩, f => by
    dsimp only [exSum]
    rw [Int.add_assoc, ← Int.add_assoc (f false true), Int.add_comm (f false true) (f true false),
      Int.add_assoc (f true false), ← Int.add_assoc]

private theorem exSum_eq_zero : ∀ (a : Fin 4) (f : exIdx a → Int), (∀ u, f u = 0) → exSum a f = 0
  | ⟨0, _⟩, _, h => h ()
  | ⟨1, _⟩, _, h => h ()
  | ⟨2, _⟩, _, h => h ()
  | ⟨3, _⟩, _, h => by dsimp only [exSum]; rw [h false, h true]; rfl

private theorem exSum_congr : ∀ (a : Fin 4) (f g : exIdx a → Int), (∀ u, f u = g u) → exSum a f = exSum a g
  | ⟨0, _⟩, _, _, h => h ()
  | ⟨1, _⟩, _, _, h => h ()
  | ⟨2, _⟩, _, _, h => h ()
  | ⟨3, _⟩, _, _, h => by dsimp only [exSum]; rw [h false, h true]

private def exBase : (a : Fin 4) → exIdx a → Fin 3
  | ⟨0, _⟩, _ => ⟨0, by decide⟩
  | ⟨1, _⟩, _ => ⟨1, by decide⟩
  | ⟨2, _⟩, _ => ⟨2, by decide⟩
  | ⟨3, _⟩, false => ⟨1, by decide⟩
  | ⟨3, _⟩, true => ⟨0, by decide⟩

private def exShift : (a : Fin 4) → exIdx a → Int
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, _ => 0
  | ⟨2, _⟩, _ => 0
  | ⟨3, _⟩, false => 0
  | ⟨3, _⟩, true => -1

private def exTwist : (a : Fin 4) → exIdx a → exIdx a → Int
  | ⟨0, _⟩, _, _ => 0
  | ⟨1, _⟩, _, _ => 0
  | ⟨2, _⟩, _, _ => 0
  | ⟨3, _⟩, true, false => 1
  | ⟨3, _⟩, _, _ => 0

private theorem exTwist_valid : ∀ (a : Fin 4) (u v : exIdx a),
    (exBase a u).val > (exBase a v).val ∨ (1 : Int) + exShift a u - exShift a v ≠ 0 →
    exTwist a u v = 0
  | ⟨0, _⟩, _, _, _ => rfl
  | ⟨1, _⟩, _, _, _ => rfl
  | ⟨2, _⟩, _, _, _ => rfl
  | ⟨3, _⟩, false, false, _ => rfl
  | ⟨3, _⟩, false, true, _ => rfl
  | ⟨3, _⟩, true, false, h => by
    exfalso; dsimp only [exBase, exShift] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · exact h (by decide)
  | ⟨3, _⟩, true, true, _ => rfl

private theorem exTwist_sq : ∀ (a : Fin 4) (u w : exIdx a),
    exSum a (fun v => exTwist a v w * exTwist a u v) = 0
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl
  | ⟨2, _⟩, _, _ => rfl
  | ⟨3, _⟩, false, false => rfl
  | ⟨3, _⟩, false, true => rfl
  | ⟨3, _⟩, true, false => rfl
  | ⟨3, _⟩, true, true => rfl

private structure ExHom (a b : Fin 4) (d : Int) where
  coeff : exIdx a → exIdx b → Int
  valid : ∀ u v, (exBase a u).val > (exBase b v).val ∨ d + exShift a u - exShift b v ≠ 0 → coeff u v = 0

private theorem exHom_ext {a b : Fin 4} {d : Int} {f g : ExHom a b d}
    (h : ∀ u v, f.coeff u v = g.coeff u v) : f = g := by
  cases f; cases g; congr 1; funext u v; exact h u v

private def exZero (a b : Fin 4) (d : Int) : ExHom a b d where
  coeff _ _ := 0
  valid _ _ _ := rfl

private def exAdd {a b : Fin 4} {d : Int} (f g : ExHom a b d) : ExHom a b d where
  coeff u v := f.coeff u v + g.coeff u v
  valid u v h := by rw [f.valid u v h, g.valid u v h]; rfl

private def exNeg {a b : Fin 4} {d : Int} (f : ExHom a b d) : ExHom a b d where
  coeff u v := - f.coeff u v
  valid u v h := by rw [f.valid u v h]; rfl

private def exSmul {a b : Fin 4} {d : Int} (r : Int) (f : ExHom a b d) : ExHom a b d where
  coeff u v := r * f.coeff u v
  valid u v h := by rw [f.valid u v h, Int.mul_zero]

private theorem int_add_sub_cancel_mid (m n x y z : Int) :
    (m + y - z) + (n + x - y) = (m + n) + x - z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.add_assoc (m + y) (-z), ← Int.add_assoc (-z) (n + x), Int.add_comm (-z) (n + x),
    Int.add_assoc (n + x) (-z), ← Int.add_assoc (m + y) (n + x),
    Int.add_assoc m y (n + x), ← Int.add_assoc y n x, Int.add_comm y n, Int.add_assoc n y x,
    ← Int.add_assoc m n (y + x), Int.add_comm (-z) (-y),
    ← Int.add_assoc (m + n + (y + x)) (-y) (-z), Int.add_assoc (m + n) (y + x) (-y),
    Int.add_comm y x, Int.add_assoc x y (-y), Int.add_right_neg, Int.add_zero]

private def exComp {a b c : Fin 4} {m n : Int} (g : ExHom b c m) (f : ExHom a b n) :
    ExHom a c (m + n) where
  coeff u w := exSum b (fun v => g.coeff v w * f.coeff u v)
  valid u w h := by
    apply exSum_eq_zero; intro v
    rcases h with hgt | hdeg
    · cases Nat.lt_or_ge (exBase b v).val (exBase a u).val with
      | inl hlt => rw [f.valid u v (Or.inl hlt), Int.mul_zero]
      | inr hle => rw [g.valid v w (Or.inl (Nat.lt_of_lt_of_le hgt hle)), Int.zero_mul]
    · by_cases hm : m + exShift b v - exShift c w = 0
      · have hn : n + exShift a u - exShift b v ≠ 0 := by
          intro hn0
          apply hdeg
          rw [← int_add_sub_cancel_mid m n (exShift a u) (exShift b v) (exShift c w), hm, hn0]
          rfl
        rw [f.valid u v (Or.inr hn), Int.mul_zero]
      · rw [g.valid v w (Or.inr hm), Int.zero_mul]

private def exD {a b : Fin 4} {d : Int} (f : ExHom a b d) : ExHom a b (d + 1) where
  coeff u w :=
    exSum b (fun v => exTwist b v w * f.coeff u v) +
      (- (signInt d * exSum a (fun v => f.coeff v w * exTwist a u v)))
  valid u w h := by
    have h1 : exSum b (fun v => exTwist b v w * f.coeff u v) = 0 := by
      apply exSum_eq_zero; intro v
      rcases h with hgt | hdeg
      · cases Nat.lt_or_ge (exBase b v).val (exBase a u).val with
        | inl hlt => rw [f.valid u v (Or.inl hlt), Int.mul_zero]
        | inr hle => rw [exTwist_valid b v w (Or.inl (Nat.lt_of_lt_of_le hgt hle)), Int.zero_mul]
      · by_cases hm : (1 : Int) + exShift b v - exShift b w = 0
        · have hn : d + exShift a u - exShift b v ≠ 0 := by
            intro hn0
            apply hdeg
            rw [Int.add_comm d 1, ← int_add_sub_cancel_mid 1 d (exShift a u) (exShift b v) (exShift b w), hm, hn0]
            rfl
          rw [f.valid u v (Or.inr hn), Int.mul_zero]
        · rw [exTwist_valid b v w (Or.inr hm), Int.zero_mul]
    have h2 : exSum a (fun v => f.coeff v w * exTwist a u v) = 0 := by
      apply exSum_eq_zero; intro v
      rcases h with hgt | hdeg
      · cases Nat.lt_or_ge (exBase a v).val (exBase a u).val with
        | inl hlt => rw [exTwist_valid a u v (Or.inl hlt), Int.mul_zero]
        | inr hle => rw [f.valid v w (Or.inl (Nat.lt_of_lt_of_le hgt hle)), Int.zero_mul]
      · by_cases hm : d + exShift a v - exShift b w = 0
        · have hn : (1 : Int) + exShift a u - exShift a v ≠ 0 := by
            intro hn0
            apply hdeg
            rw [← int_add_sub_cancel_mid d 1 (exShift a u) (exShift a v) (exShift b w), hm, hn0]
            rfl
          rw [exTwist_valid a u v (Or.inr hn), Int.mul_zero]
        · rw [f.valid v w (Or.inr hm), Int.zero_mul]
    rw [h1, h2, Int.mul_zero]; rfl

private theorem exD_sq {a b : Fin 4} {d : Int} (f : ExHom a b d) :
    exD (exD f) = exZero a b (d + 1 + 1) := by
  apply exHom_ext; intro u w
  dsimp only [exD, exZero]
  have t1 : exSum b (fun v => exTwist b v w * exSum b (fun v' => exTwist b v' v * f.coeff u v')) = 0 := by
    have h := exSum_congr b
      (fun v => exTwist b v w * exSum b (fun v' => exTwist b v' v * f.coeff u v'))
      (fun v => exSum b (fun v' => (exTwist b v w * exTwist b v' v) * f.coeff u v'))
      (fun v => by rw [exSum_mul_left]; apply exSum_congr; intro v'; exact (Int.mul_assoc _ _ _).symm)
    rw [h, exSum_swap]
    apply exSum_eq_zero; intro v'
    rw [← exSum_mul_right, exTwist_sq b v' w, Int.zero_mul]
  have t4 : exSum a (fun v => (-(signInt d * exSum a (fun v' => f.coeff v' w * exTwist a v v'))) * exTwist a u v) = 0 := by
    have h := exSum_congr a
      (fun v => (-(signInt d * exSum a (fun v' => f.coeff v' w * exTwist a v v'))) * exTwist a u v)
      (fun v => -(signInt d * exSum a (fun v' => f.coeff v' w * (exTwist a v v' * exTwist a u v))))
      (fun v => by
        rw [Int.neg_mul, Int.mul_assoc, exSum_mul_right]
        congr 2; apply exSum_congr; intro v'; exact Int.mul_assoc _ _ _)
    rw [h, exSum_neg, ← exSum_mul_left, exSum_swap]
    have hz : exSum a (fun v' => exSum a (fun v => f.coeff v' w * (exTwist a v v' * exTwist a u v))) = 0 := by
      apply exSum_eq_zero; intro v'
      rw [← exSum_mul_left, exTwist_sq a u v', Int.mul_zero]
    rw [hz, Int.mul_zero]; rfl
  have t23 : exSum b (fun v => exTwist b v w * -(signInt d * exSum a (fun v' => f.coeff v' v * exTwist a u v'))) =
      -(signInt d * exSum a (fun v' => exSum b (fun v => exTwist b v w * f.coeff v' v) * exTwist a u v')) := by
    have h1 := exSum_congr b
      (fun v => exTwist b v w * -(signInt d * exSum a (fun v' => f.coeff v' v * exTwist a u v')))
      (fun v => -(signInt d * exSum a (fun v' => (exTwist b v w * f.coeff v' v) * exTwist a u v')))
      (fun v => by
        rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (exTwist b v w), Int.mul_assoc, exSum_mul_left]
        congr 2; apply exSum_congr; intro v'; exact (Int.mul_assoc _ _ _).symm)
    rw [h1, exSum_neg, ← exSum_mul_left, exSum_swap]
    congr 2; apply exSum_congr; intro v'
    rw [← exSum_mul_right]
  have hL : exSum b (fun v => exTwist b v w * (exSum b (fun v' => exTwist b v' v * f.coeff u v') +
      -(signInt d * exSum a (fun v' => f.coeff v' v * exTwist a u v')))) =
      -(signInt d * exSum a (fun v' => exSum b (fun v => exTwist b v w * f.coeff v' v) * exTwist a u v')) := by
    rw [exSum_congr b _ (fun v => exTwist b v w * exSum b (fun v' => exTwist b v' v * f.coeff u v') +
        exTwist b v w * -(signInt d * exSum a (fun v' => f.coeff v' v * exTwist a u v')))
        (fun v => Int.mul_add _ _ _), exSum_add, t1, Int.zero_add, t23]
  have hR : exSum a (fun v => (exSum b (fun v' => exTwist b v' w * f.coeff v v') +
      -(signInt d * exSum a (fun v' => f.coeff v' w * exTwist a v v'))) * exTwist a u v) =
      exSum a (fun v => exSum b (fun v' => exTwist b v' w * f.coeff v v') * exTwist a u v) := by
    rw [exSum_congr a _ (fun v => exSum b (fun v' => exTwist b v' w * f.coeff v v') * exTwist a u v +
        (-(signInt d * exSum a (fun v' => f.coeff v' w * exTwist a v v'))) * exTwist a u v)
        (fun v => Int.add_mul _ _ _), exSum_add, t4, Int.add_zero]
  rw [hL, hR, signInt_add_one, Int.neg_mul, Int.neg_neg]
  exact Int.add_left_neg _

private def exHomComplex (a b : Fin 4) : CochainComplex intRing where
  Carrier := ExHom a b
  zero := exZero a b
  add := exAdd
  neg := exNeg
  smul := exSmul
  d := exD
  add_assoc f g h := by apply exHom_ext; intro u v; exact Int.add_assoc _ _ _
  zero_add f := by apply exHom_ext; intro u v; exact Int.zero_add _
  add_zero f := by apply exHom_ext; intro u v; exact Int.add_zero _
  add_left_neg f := by apply exHom_ext; intro u v; exact Int.add_left_neg _
  add_comm f g := by apply exHom_ext; intro u v; exact Int.add_comm _ _
  smul_add r f g := by apply exHom_ext; intro u v; exact Int.mul_add _ _ _
  add_smul r s f := by apply exHom_ext; intro u v; exact Int.add_mul _ _ _
  mul_smul r s f := by apply exHom_ext; intro u v; exact Int.mul_assoc _ _ _
  one_smul f := by apply exHom_ext; intro u v; exact Int.one_mul _
  d_add f g := by
    apply exHom_ext; intro u w; dsimp only [exD, exAdd]
    rw [exSum_congr b _ (fun v => exTwist b v w * f.coeff u v + exTwist b v w * g.coeff u v)
        (fun v => Int.mul_add _ _ _), exSum_add,
      exSum_congr a _ (fun v => f.coeff v w * exTwist a u v + g.coeff v w * exTwist a u v)
        (fun v => Int.add_mul _ _ _), exSum_add, Int.mul_add, Int.neg_add,
      Int.add_assoc, ← Int.add_assoc (exSum b (fun v => exTwist b v w * g.coeff u v)),
      Int.add_comm (exSum b (fun v => exTwist b v w * g.coeff u v)),
      Int.add_assoc (-(signInt _ * _)), ← Int.add_assoc]
  d_smul r f := by
    apply exHom_ext; intro u w
    change exSum b (fun v => exTwist b v w * (toInt r * f.coeff u v)) +
        -(signInt _ * exSum a (fun v => (toInt r * f.coeff v w) * exTwist a u v)) =
      toInt r * (exSum b (fun v => exTwist b v w * f.coeff u v) +
        -(signInt _ * exSum a (fun v => f.coeff v w * exTwist a u v)))
    rw [Int.mul_add, Int.mul_neg,
      exSum_congr b _ (fun v => toInt r * (exTwist b v w * f.coeff u v))
        (fun v => by rw [← Int.mul_assoc, Int.mul_comm (exTwist b v w) (toInt r), Int.mul_assoc]),
      ← exSum_mul_left,
      exSum_congr a _ (fun v => toInt r * (f.coeff v w * exTwist a u v))
        (fun v => Int.mul_assoc _ _ _),
      ← exSum_mul_left, ← Int.mul_assoc, Int.mul_comm (signInt _) (toInt r), Int.mul_assoc]
  d_d := exD_sq

private def exId (a : Fin 4) : ExHom a a 0 where
  coeff u v :=
    match a, u, v with
    | ⟨0, _⟩, (), () => 1
    | ⟨1, _⟩, (), () => 1
    | ⟨2, _⟩, (), () => 1
    | ⟨3, _⟩, false, false => 1
    | ⟨3, _⟩, true, true => 1
    | ⟨3, _⟩, _, _ => 0
  valid u v h := by
    match a, u, v, h with
    | ⟨0, _⟩, (), (), h => exfalso; dsimp only [exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
    | ⟨1, _⟩, (), (), h => exfalso; dsimp only [exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
    | ⟨2, _⟩, (), (), h => exfalso; dsimp only [exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
    | ⟨3, _⟩, false, false, h => exfalso; dsimp only [exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
    | ⟨3, _⟩, false, true, _ => rfl
    | ⟨3, _⟩, true, false, _ => rfl
    | ⟨3, _⟩, true, true, h => exfalso; dsimp only [exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)

private theorem exHom_cast_coeff {a b : Fin 4} {m n : Int} (h : m = n) (f : ExHom a b m)
    (u : exIdx a) (v : exIdx b) :
    (h ▸ f : ExHom a b n).coeff u v = f.coeff u v := by
  cases h; rfl

private def exDG : DGCategory intRing where
  Ob := Fin 4
  Hom := exHomComplex
  id := exId
  comp := exComp
  comp_id {a b n} f := by
    apply exHom_ext; intro u w
    dsimp only [exHomComplex]
    rw [exHom_cast_coeff]
    dsimp only [exComp, exId]
    match a, f, u with
    | ⟨0, _⟩, _, () => exact Int.mul_one _
    | ⟨1, _⟩, _, () => exact Int.mul_one _
    | ⟨2, _⟩, _, () => exact Int.mul_one _
    | ⟨3, _⟩, _, false => dsimp only [exSum]; rw [Int.mul_one, Int.mul_zero, Int.add_zero]
    | ⟨3, _⟩, _, true => dsimp only [exSum]; rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  id_comp {a b n} f := by
    apply exHom_ext; intro u w
    dsimp only [exHomComplex]
    rw [exHom_cast_coeff]
    dsimp only [exComp, exId]
    match b, f, w with
    | ⟨0, _⟩, _, () => exact Int.one_mul _
    | ⟨1, _⟩, _, () => exact Int.one_mul _
    | ⟨2, _⟩, _, () => exact Int.one_mul _
    | ⟨3, _⟩, _, false => dsimp only [exSum]; rw [Int.one_mul, Int.zero_mul, Int.add_zero]
    | ⟨3, _⟩, _, true => dsimp only [exSum]; rw [Int.zero_mul, Int.one_mul, Int.zero_add]
  comp_assoc {a b c e k m n} h g f := by
    apply exHom_ext; intro u z
    dsimp only [exHomComplex]
    rw [exHom_cast_coeff]
    dsimp only [exComp]
    rw [exSum_congr b _ (fun v => exSum c (fun y => (h.coeff y z * g.coeff v y) * f.coeff u v))
        (fun v => exSum_mul_right c _ _),
      exSum_swap]
    apply exSum_congr; intro y
    rw [exSum_mul_left]
    apply exSum_congr; intro v
    exact Int.mul_assoc _ _ _
  comp_add_left g₁ g₂ f := by
    apply exHom_ext; intro u w; dsimp only [exComp, exHomComplex, exAdd]
    rw [exSum_congr _ _ (fun v => g₁.coeff v w * f.coeff u v + g₂.coeff v w * f.coeff u v)
        (fun v => Int.add_mul _ _ _), exSum_add]
  comp_add_right g f₁ f₂ := by
    apply exHom_ext; intro u w; dsimp only [exComp, exHomComplex, exAdd]
    rw [exSum_congr _ _ (fun v => g.coeff v w * f₁.coeff u v + g.coeff v w * f₂.coeff u v)
        (fun v => Int.mul_add _ _ _), exSum_add]
  comp_smul_left r g f := by
    apply exHom_ext; intro u w
    change exSum _ (fun v => (toInt r * g.coeff v w) * f.coeff u v) =
      toInt r * exSum _ (fun v => g.coeff v w * f.coeff u v)
    rw [exSum_mul_left]; apply exSum_congr; intro v; exact Int.mul_assoc _ _ _
  comp_smul_right r g f := by
    apply exHom_ext; intro u w
    change exSum _ (fun v => g.coeff v w * (toInt r * f.coeff u v)) =
      toInt r * exSum _ (fun v => g.coeff v w * f.coeff u v)
    rw [exSum_mul_left]; apply exSum_congr; intro v
    rw [← Int.mul_assoc, Int.mul_comm (g.coeff v w) (toInt r), Int.mul_assoc]
  d_id a := by
    apply exHom_ext; intro u w; dsimp only [exHomComplex, exD, exId, exZero]
    match a, u, w with
    | ⟨0, _⟩, (), () => rfl
    | ⟨1, _⟩, (), () => rfl
    | ⟨2, _⟩, (), () => rfl
    | ⟨3, _⟩, false, false => rfl
    | ⟨3, _⟩, false, true => rfl
    | ⟨3, _⟩, true, false => rfl
    | ⟨3, _⟩, true, true => rfl
  leibniz {a b c m n} g f := by
    apply exHom_ext; intro u z
    dsimp only [exHomComplex, exAdd, exSmul]
    rw [exHom_cast_coeff, exHom_cast_coeff]
    dsimp only [exD, exComp]
    have hL1 : exSum c (fun y => exTwist c y z * exSum b (fun v => g.coeff v y * f.coeff u v)) =
        exSum b (fun v => exSum c (fun y => exTwist c y z * g.coeff v y) * f.coeff u v) := by
      rw [exSum_congr c _ (fun y => exSum b (fun v => (exTwist c y z * g.coeff v y) * f.coeff u v))
          (fun y => by rw [exSum_mul_left]; apply exSum_congr; intro v; exact (Int.mul_assoc _ _ _).symm),
        exSum_swap]
      apply exSum_congr; intro v; rw [← exSum_mul_right]
    have hL2 : signInt (m + n) * exSum a (fun x => exSum b (fun v => g.coeff v z * f.coeff x v) * exTwist a u x) =
        signInt m * exSum b (fun v => g.coeff v z * (signInt n * exSum a (fun x => f.coeff x v * exTwist a u x))) := by
      rw [signInt_add m n, Int.mul_assoc]
      congr 1
      rw [exSum_congr a _ (fun x => exSum b (fun v => g.coeff v z * (f.coeff x v * exTwist a u x)))
          (fun x => by rw [exSum_mul_right]; apply exSum_congr; intro v; exact Int.mul_assoc _ _ _),
        exSum_swap, exSum_mul_left]
      apply exSum_congr; intro v
      rw [← exSum_mul_left, ← Int.mul_assoc, Int.mul_comm (signInt n) (g.coeff v z), Int.mul_assoc]
    have hMid : exSum b (fun v => (-(signInt m * exSum b (fun x => g.coeff x z * exTwist b v x))) * f.coeff u v) =
        -(signInt m * exSum b (fun v => g.coeff v z * exSum b (fun x => exTwist b x v * f.coeff u x))) := by
      rw [exSum_congr b _ (fun v => -(signInt m * exSum b (fun x => g.coeff x z * (exTwist b v x * f.coeff u v))))
          (fun v => by
            rw [Int.neg_mul, Int.mul_assoc, exSum_mul_right]
            congr 2; apply exSum_congr; intro x; exact Int.mul_assoc _ _ _),
        exSum_neg, ← exSum_mul_left, exSum_swap]
      congr 2; apply exSum_congr; intro x; rw [← exSum_mul_left]
    have hR1 : exSum b (fun v => (exSum c (fun y => exTwist c y z * g.coeff v y) +
          -(signInt m * exSum b (fun x => g.coeff x z * exTwist b v x))) * f.coeff u v) =
        exSum b (fun v => exSum c (fun y => exTwist c y z * g.coeff v y) * f.coeff u v) +
        -(signInt m * exSum b (fun v => g.coeff v z * exSum b (fun x => exTwist b x v * f.coeff u x))) := by
      rw [exSum_congr b _ (fun v => exSum c (fun y => exTwist c y z * g.coeff v y) * f.coeff u v +
          (-(signInt m * exSum b (fun x => g.coeff x z * exTwist b v x))) * f.coeff u v)
          (fun v => Int.add_mul _ _ _), exSum_add, hMid]
    have hR2 : signInt m * exSum b (fun v => g.coeff v z *
          (exSum b (fun x => exTwist b x v * f.coeff u x) +
           -(signInt n * exSum a (fun x => f.coeff x v * exTwist a u x)))) =
        signInt m * exSum b (fun v => g.coeff v z * exSum b (fun x => exTwist b x v * f.coeff u x)) +
        -(signInt m * exSum b (fun v => g.coeff v z * (signInt n * exSum a (fun x => f.coeff x v * exTwist a u x)))) := by
      rw [exSum_congr b _ (fun v => g.coeff v z * exSum b (fun x => exTwist b x v * f.coeff u x) +
          -(g.coeff v z * (signInt n * exSum a (fun x => f.coeff x v * exTwist a u x))))
          (fun v => by rw [Int.mul_add, Int.mul_neg]),
        exSum_add, exSum_neg, Int.mul_add, Int.mul_neg]
    change exSum c (fun y => exTwist c y z * exSum b (fun v => g.coeff v y * f.coeff u v)) +
        -(signInt (m + n) * exSum a (fun x => exSum b (fun v => g.coeff v z * f.coeff x v) * exTwist a u x)) =
      exSum b (fun v => (exSum c (fun y => exTwist c y z * g.coeff v y) +
        -(signInt m * exSum b (fun x => g.coeff x z * exTwist b v x))) * f.coeff u v) +
      signInt m * exSum b (fun v => g.coeff v z * (exSum b (fun x => exTwist b x v * f.coeff u x) +
        -(signInt n * exSum a (fun x => f.coeff x v * exTwist a u x))))
    rw [hL1, hL2, hR1, hR2, Int.add_assoc, ← Int.add_assoc (-(signInt m * _)),
      Int.add_left_neg, Int.zero_add]

private def exX : Fin 3 → exDG.Ob :=
  fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private def exConeMap : (exDG.Hom (exX ⟨0, by decide⟩) (exX ⟨1, by decide⟩)).Carrier 0 where
  coeff _ _ := 1
  valid u v h := by
    cases u; cases v
    exfalso; dsimp only [exX, exBase, exShift] at h
    rcases h with h | h <;> exact absurd h (by decide)

private def exConeData :
    ConeData exDG (exX ⟨0, by decide⟩) (exX ⟨1, by decide⟩) ⟨3, by decide⟩ exConeMap where
  i := {
    coeff := fun () v => match v with | true => 0 | false => 1
    valid := fun () v h => by
      cases v
      · exfalso; dsimp only [exX, exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
      · rfl
  }
  p := {
    coeff := fun u () => match u with | true => 1 | false => 0
    valid := fun u () h => by
      cases u
      · rfl
      · exfalso; dsimp only [exX, exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
  }
  s := {
    coeff := fun () v => match v with | true => 1 | false => 0
    valid := fun () v h => by
      cases v
      · rfl
      · exfalso; dsimp only [exX, exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
  }
  j := {
    coeff := fun u () => match u with | true => 0 | false => 1
    valid := fun u () h => by
      cases u
      · exfalso; dsimp only [exX, exBase, exShift] at h; rcases h with h | h <;> exact absurd h (by decide)
      · rfl
  }
  j_i := by apply exHom_ext; intro u v; rfl
  p_s := by apply exHom_ext; intro u v; rfl
  p_i := by apply exHom_ext; intro u v; rfl
  j_s := by apply exHom_ext; intro u v; rfl
  decomp := by
    apply exHom_ext; intro u v
    cases u <;> cases v <;> rfl
  d_i := by apply exHom_ext; intro u v; cases v <;> rfl
  d_p := by apply exHom_ext; intro u v; cases u <;> rfl
  d_j := by apply exHom_ext; intro u v; cases u <;> rfl
  d_s := by apply exHom_ext; intro u v; cases v <;> rfl

private theorem exDG_isFull : IsFullCollection exDG exX := by
  intro Y
  match Y with
  | ⟨0, _⟩ => exact InTriangulatedHull.base ⟨0, by decide⟩
  | ⟨1, _⟩ => exact InTriangulatedHull.base ⟨1, by decide⟩
  | ⟨2, _⟩ => exact InTriangulatedHull.base ⟨2, by decide⟩
  | ⟨3, _⟩ =>
    exact InTriangulatedHull.cone (exX ⟨0, by decide⟩) (exX ⟨1, by decide⟩) ⟨3, by decide⟩
      exConeMap (by apply exHom_ext; intro u v; rfl) exConeData
      (InTriangulatedHull.base ⟨0, by decide⟩) (InTriangulatedHull.base ⟨1, by decide⟩)

private theorem exDG_exX_d_zero (i j : Fin 3) {d : Int} (f : (exDG.Hom (exX i) (exX j)).Carrier d) :
    (exDG.Hom (exX i) (exX j)).d f = (exDG.Hom (exX i) (exX j)).zero (d + 1) := by
  apply exHom_ext; intro u v
  match i, j, f, u, v with
  | ⟨0, _⟩, ⟨0, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨0, _⟩, ⟨1, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨0, _⟩, ⟨2, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨1, _⟩, ⟨0, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨1, _⟩, ⟨1, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨1, _⟩, ⟨2, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨2, _⟩, ⟨0, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨2, _⟩, ⟨1, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl
  | ⟨2, _⟩, ⟨2, _⟩, _, (), () => dsimp only [exDG, exHomComplex, exD, exZero, exSum, exTwist, exX]; rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl

private def exXUnit (i : Fin 3) : exIdx (exX i) :=
  match i with
  | ⟨0, _⟩ => ()
  | ⟨1, _⟩ => ()
  | ⟨2, _⟩ => ()

private theorem exXIdx_eq : ∀ (i : Fin 3) (u : exIdx (exX i)), u = exXUnit i
  | ⟨0, _⟩, () => rfl
  | ⟨1, _⟩, () => rfl
  | ⟨2, _⟩, () => rfl

private theorem exXBase_eq : ∀ (i : Fin 3) (u : exIdx (exX i)), exBase (exX i) u = i
  | ⟨0, _⟩, () => rfl
  | ⟨1, _⟩, () => rfl
  | ⟨2, _⟩, () => rfl

private theorem exXShift_eq : ∀ (i : Fin 3) (u : exIdx (exX i)), exShift (exX i) u = 0
  | ⟨0, _⟩, () => rfl
  | ⟨1, _⟩, () => rfl
  | ⟨2, _⟩, () => rfl

private theorem exDG_isExceptional : IsExceptionalCollection exDG exX := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hji d f _
    refine ⟨d - 1, Int.sub_add_cancel d 1, (exDG.Hom (exX i) (exX j)).zero (d - 1), ?_⟩
    have hz : ∀ (m : Int) (hm : m + 1 = d),
        hm ▸ (exDG.Hom (exX i) (exX j)).d ((exDG.Hom (exX i) (exX j)).zero m) =
        (exDG.Hom (exX i) (exX j)).zero d := by
      intro m hm; cases hm; exact exDG_exX_d_zero i j _
    rw [hz (d - 1) (Int.sub_add_cancel d 1)]
    apply exHom_ext; intro u v
    exact (f.valid u v (Or.inl (by rw [exXBase_eq, exXBase_eq]; exact hji))).symm
  · intro i
    let valFn : Cohom (exDG.Hom (exX i) (exX i)) 0 → Int :=
      Quot.lift (fun x => x.val.coeff (exXUnit i) (exXUnit i)) (fun a b hab => by
        rcases hab with ⟨m, hm, w, hw⟩
        have hdw : hm ▸ (exDG.Hom (exX i) (exX i)).d w = (exDG.Hom (exX i) (exX i)).zero 0 := by
          have hz : ∀ (d : Int) (hd : m + 1 = d),
              hd ▸ (exDG.Hom (exX i) (exX i)).d w = (exDG.Hom (exX i) (exX i)).zero d := by
            intro d hd; cases hd; exact exDG_exX_d_zero i i w
          exact hz 0 hm
        rw [hdw] at hw
        have h1 := congrArg (fun t => t.coeff (exXUnit i) (exXUnit i)) hw
        change 0 = a.val.coeff (exXUnit i) (exXUnit i) + (- b.val.coeff (exXUnit i) (exXUnit i)) at h1
        have h2 := congrArg (fun t => t + b.val.coeff (exXUnit i) (exXUnit i)) h1
        rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h2
        exact h2.symm)
    refine ⟨?_, ?_⟩
    · intro r₁ r₂ hr
      have h := congrArg valFn hr
      change toInt r₁ * (exId (exX i)).coeff (exXUnit i) (exXUnit i) =
             toInt r₂ * (exId (exX i)).coeff (exXUnit i) (exXUnit i) at h
      have hid1 : (exId (exX i)).coeff (exXUnit i) (exXUnit i) = 1 :=
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      rw [hid1, Int.mul_one, Int.mul_one] at h
      exact h
    · intro y
      refine Quot.inductionOn y (fun x => ⟨x.val.coeff (exXUnit i) (exXUnit i), ?_⟩)
      apply Quot.sound
      refine ⟨-1, by decide, (exDG.Hom (exX i) (exX i)).zero (-1), ?_⟩
      have hz : (by decide : (-1 : Int) + 1 = 0) ▸ (exDG.Hom (exX i) (exX i)).d ((exDG.Hom (exX i) (exX i)).zero (-1)) =
          (exDG.Hom (exX i) (exX i)).zero 0 := exDG_exX_d_zero i i _
      rw [hz]
      apply exHom_ext; intro u v
      rw [exXIdx_eq i u, exXIdx_eq i v]
      have hid1 : (exId (exX i)).coeff (exXUnit i) (exXUnit i) = 1 :=
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
      change 0 = x.val.coeff (exXUnit i) (exXUnit i) * (exId (exX i)).coeff (exXUnit i) (exXUnit i) +
          (- x.val.coeff (exXUnit i) (exXUnit i))
      rw [hid1, Int.mul_one, Int.add_comm, Int.add_left_neg]
  · intro i k hk f _
    refine ⟨k - 1, Int.sub_add_cancel k 1, (exDG.Hom (exX i) (exX i)).zero (k - 1), ?_⟩
    have hz : ∀ (m : Int) (hm : m + 1 = k),
        hm ▸ (exDG.Hom (exX i) (exX i)).d ((exDG.Hom (exX i) (exX i)).zero m) =
        (exDG.Hom (exX i) (exX i)).zero k := by
      intro m hm; cases hm; exact exDG_exX_d_zero i i _
    rw [hz (k - 1) (Int.sub_add_cancel k 1)]
    apply exHom_ext; intro u v
    have hdeg : k + exShift (exX i) u - exShift (exX i) v ≠ 0 := by
      rw [exXShift_eq, exXShift_eq, Int.add_zero, Int.sub_zero]; exact hk
    exact (f.valid u v (Or.inr hdeg)).symm

private def exSubcatIsoMap (i j : Fin 3) :
    CochainMap ((minCatDG a3MinCat).Hom i j) ((directedSubcat exDG exX).Hom i j) where
  fn {d} f := {
    ltVal := fun hlt => {
      coeff := fun _ _ => if d = 0 then toInt (f.coeff hlt (A3Gen.mk hlt)) else 0
      valid := fun u v hv => by
        rcases hv with hgt | hdeg
        · rw [exXBase_eq, exXBase_eq] at hgt
          exact absurd (Nat.lt_trans hlt hgt) (Nat.lt_irrefl _)
        · rw [exXShift_eq, exXShift_eq, Int.add_zero, Int.sub_zero] at hdeg
          rw [if_neg hdeg]
    }
    eqVal := fun heq hd => f.scalar heq hd
  }
  map_add {d} f g := by
    apply directedHomCarrier_ext
    · intro hlt; apply exHom_ext; intro u v
      change (if d = 0 then toInt (f.coeff hlt (A3Gen.mk hlt)) + toInt (g.coeff hlt (A3Gen.mk hlt)) else 0) =
        (if d = 0 then toInt (f.coeff hlt (A3Gen.mk hlt)) else 0) + (if d = 0 then toInt (g.coeff hlt (A3Gen.mk hlt)) else 0)
      by_cases hd : d = 0
      · rw [if_pos hd, if_pos hd, if_pos hd]
      · rw [if_neg hd, if_neg hd, if_neg hd]; rfl
    · intro heq hd; rfl
  map_smul {d} r f := by
    apply directedHomCarrier_ext
    · intro hlt; apply exHom_ext; intro u v
      change (if d = 0 then toInt r * toInt (f.coeff hlt (A3Gen.mk hlt)) else 0) =
        toInt r * (if d = 0 then toInt (f.coeff hlt (A3Gen.mk hlt)) else 0)
      by_cases hd : d = 0
      · rw [if_pos hd, if_pos hd]
      · rw [if_neg hd, if_neg hd, Int.mul_zero]
    · intro heq hd; rfl
  map_d {d} f := by
    apply directedHomCarrier_ext
    · intro hlt
      change { coeff := fun _ _ => if d + 1 = 0 then (0 : Int) else 0, valid := _ } =
        (exDG.Hom (exX i) (exX j)).d _
      rw [exDG_exX_d_zero i j]
      apply exHom_ext; intro u v
      change (if d + 1 = 0 then (0 : Int) else 0) = 0
      by_cases hd : d + 1 = 0
      · rw [if_pos hd]
      · rw [if_neg hd]
    · intro heq hd; rfl

private theorem exSum_exX (k : Fin 3) (c : Int) : exSum (exX k) (fun _ => c) = c :=
  match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem exSubcatIso_eval_coeff {i j : Fin 3} {d : Int} (h : MinCatHom a3MinCat i j d)
    (u : exIdx (exX i)) (v : exIdx (exX j)) :
    ((directedHomEval exDG exX i j).fn ((exSubcatIsoMap i j).fn h)).coeff u v =
      if hlt : i.val < j.val then (if d = 0 then toInt (h.coeff hlt (A3Gen.mk hlt)) else 0)
      else if heq : i = j then (if hd : d = 0 then toInt (h.scalar heq hd) else 0)
      else 0 := by
  by_cases hlt : i.val < j.val
  · have hfn : (directedHomEval exDG exX i j).fn ((exSubcatIsoMap i j).fn h) =
        ((exSubcatIsoMap i j).fn h).ltVal hlt := by
      unfold directedHomEval; dsimp only; rw [dif_pos hlt]
    rw [hfn, dif_pos hlt]; rfl
  · rw [dif_neg hlt]
    by_cases heq : i = j
    · subst heq
      rw [dif_pos rfl]
      by_cases hd : d = 0
      · subst hd
        rw [dif_pos rfl]
        have hfn : (directedHomEval exDG exX i i).fn ((exSubcatIsoMap i i).fn h) =
            (exDG.Hom (exX i) (exX i)).smul (h.scalar rfl rfl) (exDG.id (exX i)) := by
          unfold directedHomEval; dsimp only; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl, dif_pos rfl]; rfl
        rw [hfn]
        change toInt (h.scalar rfl rfl) * (exId (exX i)).coeff u v = toInt (h.scalar rfl rfl)
        rw [exXIdx_eq i u, exXIdx_eq i v]
        have hid1 : (exId (exX i)).coeff (exXUnit i) (exXUnit i) = 1 :=
          match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        rw [hid1, Int.mul_one]
      · rw [dif_neg hd]
        have hfn : (directedHomEval exDG exX i i).fn ((exSubcatIsoMap i i).fn h) =
            (exDG.Hom (exX i) (exX i)).zero d := by
          unfold directedHomEval; dsimp only; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl, dif_neg hd]
        rw [hfn]; rfl
    · rw [dif_neg heq]
      have hfn : (directedHomEval exDG exX i j).fn ((exSubcatIsoMap i j).fn h) =
          (exDG.Hom (exX i) (exX j)).zero d := by
        unfold directedHomEval; dsimp only; rw [dif_neg hlt, dif_neg heq]
      rw [hfn]; rfl

private def exSubcatIso : DGFunctor (minCatDG a3MinCat) (directedSubcat exDG exX) where
  obj i := i
  map := exSubcatIsoMap
  map_id i := by
    apply directedHomCarrier_ext
    · intro hlt; exact absurd hlt (Nat.lt_irrefl _)
    · intro heq hd; rfl
  map_comp {i k j m l} g f := by
    apply directedHomCarrier_ext
    · intro hlt
      apply exHom_ext; intro u w
      change (if m + l = 0 then toInt ((minCatComp a3MinCat g f).coeff hlt (A3Gen.mk hlt)) else 0) =
        exSum (exX k) (fun v =>
          ((directedHomEval exDG exX k j).fn ((exSubcatIsoMap k j).fn g)).coeff v w *
          ((directedHomEval exDG exX i k).fn ((exSubcatIsoMap i k).fn f)).coeff u v)
      rw [exSum_congr (exX k) _ (fun _ =>
          (if hlt2 : k.val < j.val then (if m = 0 then toInt (g.coeff hlt2 (A3Gen.mk hlt2)) else 0)
           else if heq2 : k = j then (if hm : m = 0 then toInt (g.scalar heq2 hm) else 0)
           else 0) *
          (if hlt1 : i.val < k.val then (if l = 0 then toInt (f.coeff hlt1 (A3Gen.mk hlt1)) else 0)
           else if heq1 : i = k then (if hl : l = 0 then toInt (f.scalar heq1 hl) else 0)
           else 0))
        (fun v => by rw [exSubcatIso_eval_coeff, exSubcatIso_eval_coeff]),
        exSum_exX]
      unfold minCatComp; dsimp only
      by_cases hik : i = k
      · subst hik
        rw [dif_pos rfl, dif_pos hlt, dif_neg (Nat.lt_irrefl _), dif_pos rfl]
        by_cases hl : l = 0
        · subst hl
          rw [dif_pos rfl, dif_pos rfl, Int.add_zero]
          by_cases hm : m = 0
          · subst hm; rw [if_pos rfl, if_pos rfl]; rfl
          · rw [if_neg hm, if_neg hm, Int.zero_mul]
        · rw [dif_neg hl, dif_neg hl, Int.mul_zero]
          by_cases hml : m + l = 0
          · rw [if_pos hml]; rfl
          · rw [if_neg hml]
      · rw [dif_neg hik]
        by_cases hkj : k = j
        · subst hkj
          rw [dif_pos rfl, dif_neg (Nat.lt_irrefl _), dif_pos rfl, dif_pos hlt]
          by_cases hm : m = 0
          · subst hm
            rw [dif_pos rfl, dif_pos rfl, Int.zero_add]
            by_cases hl : l = 0
            · subst hl; rw [if_pos rfl, if_pos rfl]; rfl
            · rw [if_neg hl, if_neg hl, Int.mul_zero]
          · rw [dif_neg hm, dif_neg hm, Int.zero_mul]
            by_cases hml : m + l = 0
            · rw [if_pos hml]; rfl
            · rw [if_neg hml]
        · rw [dif_neg hkj]
          by_cases h12 : i.val < k.val ∧ k.val < j.val
          · rw [dif_pos h12, dif_pos h12.2, dif_pos h12.1]
            by_cases hm : m = 0
            · subst hm
              rw [Int.zero_add, if_pos rfl]
              by_cases hl : l = 0
              · subst hl
                rw [if_pos rfl, if_pos rfl]
                change toInt (sumList intRing (a3GenList i k) (fun g₁ =>
                    sumList intRing (a3GenList k j) (fun g₂ =>
                      intRing.mul (intRing.mul (f.coeff h12.1 g₁) (g.coeff h12.2 g₂))
                        (a3MinCat.compCoeff g₁ g₂ (A3Gen.mk hlt))))) = _
                unfold a3GenList
                rw [dif_pos h12.1, dif_pos h12.2]
                dsimp only [sumList, a3MinCat, intRing, toInt]
                change (((toInt (f.coeff h12.1 (A3Gen.mk h12.1)) * toInt (g.coeff h12.2 (A3Gen.mk h12.2))) * 1) + 0) + 0 =
                  toInt (g.coeff h12.2 (A3Gen.mk h12.2)) * toInt (f.coeff h12.1 (A3Gen.mk h12.1))
                rw [Int.add_zero, Int.add_zero, Int.mul_one, Int.mul_comm]
              · rw [if_neg hl, if_neg hl, Int.mul_zero]
            · rw [if_neg hm, Int.zero_mul]
              by_cases hml : m + l = 0
              · rw [if_pos hml]
                change toInt (sumList intRing (a3GenList i k) (fun g₁ =>
                    sumList intRing (a3GenList k j) (fun g₂ =>
                      intRing.mul (intRing.mul (f.coeff h12.1 g₁) (g.coeff h12.2 g₂))
                        (a3MinCat.compCoeff g₁ g₂ (A3Gen.mk hlt))))) = 0
                unfold a3GenList
                rw [dif_pos h12.1, dif_pos h12.2]
                dsimp only [sumList, a3MinCat, intRing, toInt]
                rw [g.deg_ok h12.2 (A3Gen.mk h12.2) (fun h => hm h.symm)]
                change (((toInt (f.coeff h12.1 (A3Gen.mk h12.1)) * 0) * 1) + 0) + 0 = 0
                rw [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.add_zero]
              · rw [if_neg hml]
          · rw [dif_neg h12]
            have hz : (if hlt2 : k.val < j.val then (if m = 0 then toInt (g.coeff hlt2 (A3Gen.mk hlt2)) else 0)
                else if heq2 : k = j then (if hm : m = 0 then toInt (g.scalar heq2 hm) else 0)
                else 0) *
              (if hlt1 : i.val < k.val then (if l = 0 then toInt (f.coeff hlt1 (A3Gen.mk hlt1)) else 0)
                else if heq1 : i = k then (if hl : l = 0 then toInt (f.scalar heq1 hl) else 0)
                else 0) = 0 := by
              by_cases h1 : i.val < k.val
              · have h2 : ¬ k.val < j.val := fun h => h12 ⟨h1, h⟩
                rw [dif_neg h2, dif_neg hkj, Int.zero_mul]
              · rw [dif_neg h1, dif_neg hik, Int.mul_zero]
            rw [hz]
            by_cases hml : m + l = 0
            · rw [if_pos hml]; rfl
            · rw [if_neg hml]
    · intro heq hml
      cases heq
      rfl

private theorem directedSubcat_exDG_d_zero (i j : Fin 3) {d : Int}
    (x : ((directedSubcat exDG exX).Hom i j).Carrier d) :
    ((directedSubcat exDG exX).Hom i j).d x = ((directedSubcat exDG exX).Hom i j).zero (d + 1) := by
  apply directedHomCarrier_ext
  · intro hlt; exact exDG_exX_d_zero i j (x.ltVal hlt)
  · intro heq hd; rfl

private def directedSubcatCohomVal (i j : Fin 3) {d : Int} :
    Cohom ((directedSubcat exDG exX).Hom i j) d → ((directedSubcat exDG exX).Hom i j).Carrier d :=
  Quot.lift (fun x => x.val) (fun a b hab => by
    rcases hab with ⟨m, hm, w, hw⟩
    subst hm
    rw [directedSubcat_exDG_d_zero i j w] at hw
    have h1 := congrArg (fun t => ((directedSubcat exDG exX).Hom i j).add t b.val) hw
    rw [((directedSubcat exDG exX).Hom i j).zero_add, ((directedSubcat exDG exX).Hom i j).add_assoc,
      ((directedSubcat exDG exX).Hom i j).add_left_neg, ((directedSubcat exDG exX).Hom i j).add_zero] at h1
    exact h1.symm)

private def exSubcatIsoInv (i j : Fin 3) {d : Int}
    (y : ((directedSubcat exDG exX).Hom i j).Carrier d) : MinCatHom a3MinCat i j d where
  scalar heq hd := y.eqVal heq hd
  coeff hlt _ := (y.ltVal hlt).coeff (exXUnit i) (exXUnit j)
  deg_ok hlt _ hd := by
    have hdeg : d + exShift (exX i) (exXUnit i) - exShift (exX j) (exXUnit j) ≠ 0 := by
      rw [exXShift_eq, exXShift_eq, Int.add_zero, Int.sub_zero]
      exact fun h => hd h.symm
    exact (y.ltVal hlt).valid (exXUnit i) (exXUnit j) (Or.inr hdeg)

private theorem exSubcatIso_left_inv (i j : Fin 3) {d : Int} (x : MinCatHom a3MinCat i j d) :
    exSubcatIsoInv i j ((exSubcatIsoMap i j).fn x) = x := by
  apply minCatHom_ext
  · intro heq hd; rfl
  · intro hlt h
    cases h with
    | mk hlt' =>
      change (if d = 0 then toInt (x.coeff hlt (A3Gen.mk hlt)) else 0) = toInt (x.coeff hlt (A3Gen.mk hlt'))
      by_cases hd : d = 0
      · rw [if_pos hd]
      · rw [if_neg hd, x.deg_ok hlt (A3Gen.mk hlt') (fun h => hd h.symm)]; rfl

private theorem exSubcatIso_right_inv (i j : Fin 3) {d : Int}
    (y : ((directedSubcat exDG exX).Hom i j).Carrier d) :
    (exSubcatIsoMap i j).fn (exSubcatIsoInv i j y) = y := by
  apply directedHomCarrier_ext
  · intro hlt; apply exHom_ext; intro u v
    rw [exXIdx_eq i u, exXIdx_eq j v]
    change (if d = 0 then (y.ltVal hlt).coeff (exXUnit i) (exXUnit j) else 0) =
      (y.ltVal hlt).coeff (exXUnit i) (exXUnit j)
    by_cases hd : d = 0
    · rw [if_pos hd]
    · rw [if_neg hd]
      have hdeg : d + exShift (exX i) (exXUnit i) - exShift (exX j) (exXUnit j) ≠ 0 := by
        rw [exXShift_eq, exXShift_eq, Int.add_zero, Int.sub_zero]; exact hd
      exact ((y.ltVal hlt).valid (exXUnit i) (exXUnit j) (Or.inr hdeg)).symm
  · intro heq hd; rfl

private theorem exSubcatIso_isQuasiEquiv : IsQuasiEquiv exSubcatIso := by
  refine ⟨?_, ?_⟩
  · intro i j d
    refine ⟨?_, ?_⟩
    · intro a b hab
      refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y hxy => ?_)) hab
      have hval : (exSubcatIsoMap i j).fn x.val = (exSubcatIsoMap i j).fn y.val :=
        congrArg (directedSubcatCohomVal i j) hxy
      have hx_eq_y : x.val = y.val := by
        have h1 := congrArg (exSubcatIsoInv i j) hval
        rw [exSubcatIso_left_inv, exSubcatIso_left_inv] at h1
        exact h1
      have hsub : x = y := Subtype.ext hx_eq_y
      rw [hsub]
    · intro b
      refine Quot.inductionOn b (fun y => ?_)
      refine ⟨Quot.mk _ ⟨exSubcatIsoInv i j y.val, rfl⟩, ?_⟩
      change Quot.mk (CohomRel ((directedSubcat exDG exX).Hom i j) d)
        ⟨(exSubcatIsoMap i j).fn (exSubcatIsoInv i j y.val), _⟩ = Quot.mk _ y
      congr 1
      exact Subtype.ext (exSubcatIso_right_inv i j y.val)
  · intro y
    refine ⟨y, (directedSubcat exDG exX).id y, (directedSubcat exDG exX).id y,
      (directedSubcat exDG exX).d_id y, (directedSubcat exDG exX).d_id y, ?_, ?_⟩
    · refine ⟨-1, by decide, ((directedSubcat exDG exX).Hom y y).zero (-1), ?_⟩
      have hid : (directedSubcat exDG exX).comp ((directedSubcat exDG exX).id y)
          ((directedSubcat exDG exX).id y) = (directedSubcat exDG exX).id y :=
        (directedSubcat exDG exX).comp_id ((directedSubcat exDG exX).id y)
      change ((directedSubcat exDG exX).Hom y y).d (((directedSubcat exDG exX).Hom y y).zero (-1)) =
        ((directedSubcat exDG exX).Hom y y).add
          ((directedSubcat exDG exX).comp ((directedSubcat exDG exX).id y) ((directedSubcat exDG exX).id y))
          (((directedSubcat exDG exX).Hom y y).neg ((directedSubcat exDG exX).id y))
      rw [directedSubcat_exDG_d_zero, hid, ((directedSubcat exDG exX).Hom y y).add_comm,
        ((directedSubcat exDG exX).Hom y y).add_left_neg]; rfl
    · refine ⟨-1, by decide, ((directedSubcat exDG exX).Hom y y).zero (-1), ?_⟩
      have hid : (directedSubcat exDG exX).comp ((directedSubcat exDG exX).id y)
          ((directedSubcat exDG exX).id y) = (directedSubcat exDG exX).id y :=
        (directedSubcat exDG exX).comp_id ((directedSubcat exDG exX).id y)
      change ((directedSubcat exDG exX).Hom y y).d (((directedSubcat exDG exX).Hom y y).zero (-1)) =
        ((directedSubcat exDG exX).Hom y y).add
          ((directedSubcat exDG exX).comp ((directedSubcat exDG exX).id y) ((directedSubcat exDG exX).id y))
          (((directedSubcat exDG exX).Hom y y).neg ((directedSubcat exDG exX).id y))
      rw [directedSubcat_exDG_d_zero, hid, ((directedSubcat exDG exX).Hom y y).add_comm,
        ((directedSubcat exDG exX).Hom y y).add_left_neg]; rfl

private theorem part4_theorem :
    ∃ (E_ex B : DGCategory intRing)
      (X : Fin 3 → E_ex.Ob)
      (hObB : B.Ob = Fin 3)
      (hHomB : ∀ i j d, (B.Hom (hObB ▸ i) (hObB ▸ j)).Carrier d = BarCobarHom a3MinCat i j d)
      (Φ : DGFunctor B E_ex)
      (c : BarCell a3MinCat ⟨0, by decide⟩ ⟨2, by decide⟩)
      (p : CellPath a3MinCat ⟨0, by decide⟩ ⟨2, by decide⟩),
      IsExceptionalCollection E_ex X ∧
      IsFullCollection E_ex X ∧
      (∃ (Y : E_ex.Ob), ∀ i : Fin 3, Y ≠ X i) ∧
      IsStrictlyDirected B hObB ∧
      IsFiniteCellBarCobar a3MinCat B hObB hHomB ∧
      IsMoritaEquiv Φ ∧
      c.barLen = 2 ∧
      (∃ (x : (B.Hom (hObB ▸ ⟨0, by decide⟩) (hObB ▸ ⟨2, by decide⟩)).Carrier c.deg),
        ((hHomB ⟨0, by decide⟩ ⟨2, by decide⟩ (c.deg + 1)) ▸
          (B.Hom (hObB ▸ ⟨0, by decide⟩) (hObB ▸ ⟨2, by decide⟩)).d x).coeff p ≠ intRing.zero) := by
  let i0 : Fin 3 := ⟨0, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  let i2 : Fin 3 := ⟨2, by decide⟩
  let c : BarCell a3MinCat i0 i2 :=
    .cons (k := i1) (by decide : (0 : Nat) < 1) (.mk (by decide))
      (.single (by decide : (1 : Nat) < 2) (.mk (by decide)))
  let p : CellPath a3MinCat i0 i2 :=
    .cons (.single (by decide : (0 : Nat) < 2) (.mk (by decide))) (.nil i2)
  let Φ : DGFunctor (barCobarDG a3MinCat) exDG :=
    dgFunctorComp (directedIncl exDG exX) (dgFunctorComp exSubcatIso (barCobarCounit a3MinCat))
  refine ⟨exDG, barCobarDG a3MinCat, exX, rfl, fun _ _ _ => rfl, Φ, c, p,
    exDG_isExceptional, exDG_isFull, ?_,
    barCobarDG_strictlyDirected a3MinCat,
    barCobarDG_isFiniteCellBarCobar a3MinCat,
    part3_comp_morita (barCobarDG a3MinCat) (minCatDG a3MinCat) (directedSubcat exDG exX) exDG
      (barCobarCounit a3MinCat) exSubcatIso (directedIncl exDG exX)
      (barCobarCounit_isQuasiEquiv a3MinCat) exSubcatIso_isQuasiEquiv
      (directedIncl_morita exDG exX exDG_isExceptional exDG_isFull),
    rfl, ?_⟩
  · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => intro h; have hv : (3 : Nat) = 0 := congrArg Fin.val h; exact absurd hv (by decide)
    | ⟨1, _⟩ => intro h; have hv : (3 : Nat) = 1 := congrArg Fin.val h; exact absurd hv (by decide)
    | ⟨2, _⟩ => intro h; have hv : (3 : Nat) = 2 := congrArg Fin.val h; exact absurd hv (by decide)
  · let x : BarCobarHom a3MinCat i0 i2 c.deg := {
      coeff := basisPath a3MinCat (.cons c (.nil i2))
      deg_ok := fun q hq => by
        unfold basisPath
        cases decEqCellPath a3MinCat q (.cons c (.nil i2)) with
        | isTrue heq =>
          subst heq
          exact absurd (Int.add_zero c.deg) hq
        | isFalse _ => rfl
    }
    refine ⟨x, ?_⟩
    change extLin a3MinCat (dLeib a3MinCat (dTotalCell a3MinCat)) (basisPath a3MinCat (.cons c (.nil i2))) p ≠ intRing.zero
    rw [extLin_basis, dLeib_single_cell]
    change intRing.add (dCobarCell a3MinCat c p) (dBarCell a3MinCat c p) ≠ intRing.zero
    have hcobar : dCobarCell a3MinCat c p = intRing.zero := by
      change intRing.add
        (intRing.mul (signUnit intRing 0)
          (basisPath a3MinCat (.cons (k := i1) (.single (by decide) (.mk (by decide)))
            (.cons (.single (by decide) (.mk (by decide))) (.nil i2))) p))
        (prependGenLin a3MinCat (k := i1) (by decide) (.mk (by decide)) linZero p) = intRing.zero
      have h1 : basisPath a3MinCat (.cons (k := i1) (.single (by decide) (.mk (by decide)))
          (.cons (.single (by decide) (.mk (by decide))) (.nil i2))) p = intRing.zero := by
        unfold basisPath
        cases decEqCellPath a3MinCat p _ with
        | isTrue heq =>
          have hlen : cellPathLen p = 2 := congrArg cellPathLen heq
          exact absurd hlen (by decide)
        | isFalse _ => rfl
      have h2 : prependGenLin a3MinCat (k := i1) (by decide : (0 : Nat) < 1) (.mk (by decide)) linZero p = intRing.zero :=
        prependGenLin_zero a3MinCat (by decide : (0 : Nat) < 1) (.mk (by decide)) p
      rw [h1, ring_mul_zero, h2, intRing.zero_add]
    have hbar : dBarCell a3MinCat c p = (-1 : Int) := by
      change intRing.add
        (mergeHeadCell a3MinCat (k := i1) (by decide) (.mk (by decide)) (.single (by decide) (.mk (by decide))) p)
        (prependGenLin a3MinCat (k := i1) (by decide) (.mk (by decide)) linZero p) = (-1 : Int)
      have h2 : prependGenLin a3MinCat (k := i1) (by decide : (0 : Nat) < 1) (.mk (by decide)) linZero p = intRing.zero :=
        prependGenLin_zero a3MinCat (by decide : (0 : Nat) < 1) (.mk (by decide)) p
      rw [h2, intRing.add_zero]
      dsimp only [mergeHeadCell, a3MinCat, a3GenList]
      rw [dif_pos (by decide : (0 : Nat) < 2)]
      dsimp only [sumList, intRing]
      unfold basisPath
      cases decEqCellPath a3MinCat p (.cons (.single (by decide) (.mk (by decide))) (.nil i2)) with
      | isTrue _ => decide
      | isFalse hf => exact absurd rfl hf
    rw [hcobar, hbar]
    change (0 : Int) + (-1 : Int) ≠ 0
    decide

theorem OMA.solution : type_of% @OMA.S_mo_417652.main :=
  ⟨part1_theorem, part2_theorem, fun _ => part3_comp_morita, part4_theorem⟩
