import OMAStatements.S_mo_480954

namespace OMA.S_mo_480954

/-! ### Basic Abelian Group & Homomorphism Lemmas -/

private lemma add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma add_right_neg (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma add_left_cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) :
    b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private lemma neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h : G.add (G.neg G.zero) G.zero = G.zero := G.add_left_neg G.zero
  rw [add_zero] at h
  exact h

private lemma neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply add_left_cancel G (a := G.neg a)
  rw [add_right_neg, G.add_left_neg]

private lemma neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply add_left_cancel G (a := G.add a b)
  rw [add_right_neg, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), add_right_neg, add_zero, add_right_neg]

private lemma abSub_self (G : AbGrp) (a : G.Carrier) : abSub G a a = G.zero :=
  add_right_neg G a

private lemma abSub_eq_zero (G : AbGrp) {a b : G.Carrier} (h : abSub G a b = G.zero) :
    a = b := by
  have h1 := congrArg (fun x => G.add x b) h
  dsimp only [abSub] at h1
  rw [G.add_assoc, G.add_left_neg, add_zero, G.zero_add] at h1
  exact h1

private lemma abSub_add_cancel (G : AbGrp) (a b : G.Carrier) :
    G.add (abSub G a b) b = a := by
  dsimp only [abSub]
  rw [G.add_assoc, G.add_left_neg, add_zero]

private lemma add_abSub_cancel (G : AbGrp) (a b : G.Carrier) :
    abSub G (G.add a b) b = a := by
  dsimp only [abSub]
  rw [G.add_assoc, add_right_neg, add_zero]

private lemma neg_abSub (G : AbGrp) (a b : G.Carrier) :
    G.neg (abSub G a b) = abSub G b a := by
  dsimp only [abSub]
  rw [neg_add, neg_neg, G.add_comm]

private lemma abSub_add_abSub (G : AbGrp) (a b c : G.Carrier) :
    G.add (abSub G a b) (abSub G b c) = abSub G a c := by
  dsimp only [abSub]
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_left_neg, G.zero_add]

private lemma map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, add_zero]

private lemma map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, add_right_neg, map_zero, add_right_neg]

private lemma map_sub {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (abSub A a b) = abSub B (f.toFun a) (f.toFun b) := by
  dsimp only [abSub]
  rw [f.map_add, map_neg]

private lemma map_nsmul {A B : AbGrp} (f : AbHom A B) (n : Nat) (a : A.Carrier) :
    f.toFun (abNsmul A n a) = abNsmul B n (f.toFun a) := by
  induction n with
  | zero => exact map_zero f
  | succ k ih =>
    simp only [abNsmul, f.map_add, ih]

private lemma abNsmul_zero (G : AbGrp) (n : Nat) : abNsmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [abNsmul, ih, G.zero_add]

private lemma abNsmul_add (G : AbGrp) (n : Nat) (a b : G.Carrier) :
    abNsmul G n (G.add a b) = G.add (abNsmul G n a) (abNsmul G n b) := by
  induction n with
  | zero => simp only [abNsmul, G.zero_add]
  | succ k ih =>
    simp only [abNsmul, ih]
    rw [G.add_assoc, G.add_assoc]
    congr 1
    rw [← G.add_assoc, G.add_comm (abNsmul G k b) a, G.add_assoc]

private lemma abNsmul_neg (G : AbGrp) (n : Nat) (a : G.Carrier) :
    abNsmul G n (G.neg a) = G.neg (abNsmul G n a) := by
  induction n with
  | zero => simp only [abNsmul, neg_zero]
  | succ k ih => simp only [abNsmul, ih, neg_add]

private lemma abNsmul_sub (G : AbGrp) (n : Nat) (a b : G.Carrier) :
    abNsmul G n (abSub G a b) = abSub G (abNsmul G n a) (abNsmul G n b) := by
  dsimp only [abSub]
  rw [abNsmul_add, abNsmul_neg]

private lemma isInj_of_ker_zero {A B : AbGrp} (f : AbHom A B)
    (h : ∀ x : A.Carrier, f.toFun x = B.zero → x = A.zero) : IsInj f := by
  intro x y hxy
  apply abSub_eq_zero A
  apply h
  rw [map_sub, hxy, abSub_self]

/-! ### Part 1: Five-Lemma & Torsion Bijectivity -/

private lemma five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGrp}
    (a1 : AbHom A1 A2) (a2 : AbHom A2 A3) (a3 : AbHom A3 A4) (a4 : AbHom A4 A5)
    (b1 : AbHom B1 B2) (b2 : AbHom B2 B3) (b3 : AbHom B3 B4) (b4 : AbHom B4 B5)
    (exA1 : IsExactAt a1 a2) (exA2 : IsExactAt a2 a3) (exA3 : IsExactAt a3 a4)
    (exB1 : IsExactAt b1 b2) (exB2 : IsExactAt b2 b3) (exB3 : IsExactAt b3 b4)
    (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) (f3 : AbHom A3 B3)
    (f4 : AbHom A4 B4) (f5 : AbHom A5 B5)
    (sq1 : ∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x))
    (sq2 : ∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x))
    (sq3 : ∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x))
    (sq4 : ∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x))
    (hf1 : IsSurj f1) (hf2 : IsBij f2) (hf4 : IsBij f4) (hf5 : IsInj f5) :
    IsBij f3 := by
  constructor
  · apply isInj_of_ker_zero
    intro x hx
    have h4 : f4.toFun (a3.toFun x) = B4.zero := by
      rw [sq3, hx, map_zero]
    have ha3 : a3.toFun x = A4.zero := hf4.1 _ _ (by rw [h4, map_zero])
    rcases exA2.2 x ha3 with ⟨y, rfl⟩
    have hb2 : b2.toFun (f2.toFun y) = B3.zero := by rw [← sq2, hx]
    rcases exB1.2 (f2.toFun y) hb2 with ⟨z1, hz1⟩
    rcases hf1 z1 with ⟨w1, rfl⟩
    have hfy : f2.toFun (a1.toFun w1) = f2.toFun y := by rw [sq1, hz1]
    have hy : a1.toFun w1 = y := hf2.1 _ _ hfy
    rw [← hy]
    exact exA1.1 w1
  · intro z
    rcases hf4.2 (b3.toFun z) with ⟨u4, hu4⟩
    have h5 : f5.toFun (a4.toFun u4) = B5.zero := by
      rw [sq4, hu4]
      exact exB3.1 z
    have ha4 : a4.toFun u4 = A5.zero := hf5 _ _ (by rw [h5, map_zero])
    rcases exA3.2 u4 ha4 with ⟨u3, hu3⟩
    have hb3 : b3.toFun (abSub B3 z (f3.toFun u3)) = B4.zero := by
      rw [map_sub, ← sq3, hu3, hu4, abSub_self]
    rcases exB2.2 _ hb3 with ⟨v2, hv2⟩
    rcases hf2.2 v2 with ⟨u2, hu2⟩
    refine ⟨A3.add u3 (a2.toFun u2), ?_⟩
    rw [f3.map_add, sq2, hu2, hv2, B3.add_comm, abSub_add_cancel]

private lemma isTorsBij_of_isBij {A B : AbGrp} (f : AbHom A B) (hf : IsBij f) :
    IsTorsBij f := by
  constructor
  · intro x y _ _ hxy
    exact hf.1 x y hxy
  · intro y ⟨n, hn, hny⟩
    rcases hf.2 y with ⟨x, rfl⟩
    refine ⟨x, ⟨n, hn, ?_⟩, rfl⟩
    apply hf.1
    rw [map_nsmul, hny, map_zero]

/-! ### Part 2: Strict Hodge Filtration & Cuspidal Counterexample -/

private lemma gr0Rel_refl (V : FilteredAbGrp) (x : V.ambient.Carrier) : Gr0Rel V x x := by
  dsimp only [Gr0Rel]
  rw [abSub_self]
  exact V.F1_zero

private lemma gr0Rel_symm (V : FilteredAbGrp) {x y : V.ambient.Carrier} (h : Gr0Rel V x y) :
    Gr0Rel V y x := by
  dsimp only [Gr0Rel] at h ⊢
  rw [← neg_abSub]
  exact V.F1_neg _ h

private lemma gr0Rel_trans (V : FilteredAbGrp) {x y z : V.ambient.Carrier}
    (h1 : Gr0Rel V x y) (h2 : Gr0Rel V y z) : Gr0Rel V x z := by
  dsimp only [Gr0Rel] at h1 h2 ⊢
  rw [← abSub_add_abSub V.ambient x y z]
  exact V.F1_add _ _ h1 h2

private lemma gr0_exact (V : FilteredAbGrp) {x y : V.ambient.Carrier}
    (h : Quot.mk (Gr0Rel V) x = Quot.mk (Gr0Rel V) y) : Gr0Rel V x y := by
  let P : Gr0 V → Prop := Quot.lift (fun z => Gr0Rel V x z) (fun a b hab =>
    propext ⟨fun hxa => gr0Rel_trans V hxa hab,
             fun hxb => gr0Rel_trans V hxb (gr0Rel_symm V hab)⟩)
  have hP : P (Quot.mk (Gr0Rel V) x) = P (Quot.mk (Gr0Rel V) y) := congrArg P h
  exact hP.mp (gr0Rel_refl V x)

private lemma part2a (W V : FilteredAbGrp) (T : StrictFilteredHom W V) (hT : IsBij T.map) :
    ∃ (grMap : Gr0 W → Gr0 V),
      (∀ w, grMap (Quot.mk _ w) = Quot.mk _ (T.map.toFun w)) ∧
      (∀ x y, grMap x = grMap y → x = y) ∧
      (∀ y, ∃ x, grMap x = y) := by
  let grMap : Gr0 W → Gr0 V :=
    Quot.lift (fun w => Quot.mk (Gr0Rel V) (T.map.toFun w)) (fun a b hab => by
      apply Quot.sound
      dsimp only [Gr0Rel] at hab ⊢
      rw [← map_sub]
      exact T.pres_F1 _ hab)
  refine ⟨grMap, fun _ => rfl, ?_, ?_⟩
  · intro x y hxy
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        have hrel : Gr0Rel V (T.map.toFun a) (T.map.toFun b) := gr0_exact V hxy
        dsimp only [Gr0Rel] at hrel
        rw [← map_sub] at hrel
        rcases T.strict_F1 (abSub W.ambient a b) hrel with ⟨w', hw', hTw'⟩
        have heq : w' = abSub W.ambient a b := hT.1 _ _ hTw'
        rw [heq] at hw'
        exact Quot.sound hw'
  · intro y
    induction y using Quot.ind with
    | _ v =>
      rcases hT.2 v with ⟨w, rfl⟩
      exact ⟨Quot.mk _ w, rfl⟩

private def trivialAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

private def zeroHom (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm

private def idHom (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

private lemma part2b :
    ∃ E : ExpSeqMor,
      IsBij E.fH1Z ∧ IsBij E.fH2Z ∧ IsBij E.fH3Z ∧ ¬ IsInj E.fH1O ∧ ¬ IsInj E.fPic := by
  let U := trivialAbGrp
  let E : ExpSeqMor :=
    { H1Z_Y := U, H1O_Y := intAbGrp, Pic_Y := intAbGrp, H2Z_Y := U,
      H2O_Y := U, H2Os_Y := U, H3Z_Y := U, H3O_Y := U,
      H1Z_X := U, H1O_X := U, Pic_X := U, H2Z_X := U,
      H2O_X := U, H2Os_X := U, H3Z_X := U, H3O_X := U,
      y1 := zeroHom U intAbGrp, y2 := idHom intAbGrp, y3 := zeroHom intAbGrp U,
      y4 := zeroHom U U, y5 := zeroHom U U, y6 := zeroHom U U, y7 := zeroHom U U,
      x1 := zeroHom U U, x2 := zeroHom U U, x3 := zeroHom U U,
      x4 := zeroHom U U, x5 := zeroHom U U, x6 := zeroHom U U, x7 := zeroHom U U,
      exY1 := ⟨fun _ => rfl, fun y hy => ⟨(), hy.symm⟩⟩,
      exY2 := ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩,
      exY3 := ⟨fun _ => rfl, fun _ _ => ⟨(0 : Int), rfl⟩⟩,
      exY4 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exY5 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exY6 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX1 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX2 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX3 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX4 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX5 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      exX6 := ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
      fH1Z := idHom U, fH1O := zeroHom intAbGrp U, fPic := zeroHom intAbGrp U,
      fH2Z := idHom U, fH2O := idHom U, fH2Os := idHom U, fH3Z := idHom U, fH3O := idHom U,
      sq1 := fun _ => rfl, sq2 := fun _ => rfl, sq3 := fun _ => rfl,
      sq4 := fun _ => rfl, sq5 := fun _ => rfl, sq6 := fun _ => rfl, sq7 := fun _ => rfl }
  refine ⟨E, ⟨fun _ _ _ => rfl, fun y => ⟨y, rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun y => ⟨y, rfl⟩⟩,
    ⟨fun _ _ _ => rfl, fun y => ⟨y, rfl⟩⟩, ?_, ?_⟩
  · intro hinj
    have h01 : (0 : Int) = 1 := hinj (0 : Int) (1 : Int) rfl
    exact absurd h01 (by decide)
  · intro hinj
    have h01 : (0 : Int) = 1 := hinj (0 : Int) (1 : Int) rfl
    exact absurd h01 (by decide)

/-! ### Part 3: Mod-n Bijectivity & Kummer Bridge -/

private lemma part3a {A B : AbGrp} (φ : AbHom A B) (n : Nat) (h : IsModNBij φ n) :
    HasUniqNDivKerCoker φ n := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx hnx => h1 x hnx hx, ?_, ?_, ?_⟩
  · intro x hx
    have him : InImN B n (φ.toFun x) := ⟨B.zero, by rw [abNsmul_zero, hx]⟩
    rcases h3 x him with ⟨a, ha⟩
    have hna : abNsmul B n (φ.toFun a) = B.zero := by rw [← map_nsmul, ha, hx]
    rcases h2 (φ.toFun a) hna with ⟨t, ht, hft⟩
    refine ⟨abSub A a t, ?_, ?_⟩
    · rw [map_sub, hft, abSub_self]
    · rw [abNsmul_sub, ha, ht]
      dsimp only [abSub]
      rw [neg_zero, add_zero]
  · intro y ⟨a, ha⟩
    have him : InImN B n (φ.toFun a) := ⟨y, ha.symm⟩
    rcases h3 a him with ⟨a1, ha1⟩
    have hnt : abNsmul B n (abSub B y (φ.toFun a1)) = B.zero := by
      rw [abNsmul_sub, ← map_nsmul, ha1, ha, abSub_self]
    rcases h2 _ hnt with ⟨t, _, hft⟩
    refine ⟨A.add a1 t, ?_⟩
    rw [φ.map_add, hft, B.add_comm, abSub_add_cancel]
  · intro y
    rcases h4 y with ⟨a, y', hy'⟩
    exact ⟨y', a, by rw [hy', abSub_add_cancel]⟩

private lemma part3b (n : Nat) (K : KummerMor n)
    (hU : IsBij K.fUmod) (hH1 : IsBij K.fH1mu) (hH2 : IsBij K.fH2mu) (hBr : IsInj K.fBrTors) :
    IsModNBij K.fPic n ∧ HasUniqNDivKerCoker K.fPic n := by
  have hmod : IsModNBij K.fPic n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hnx hfx
      rcases K.k1Y_surj_tors x hnx with ⟨h, rfl⟩
      have hq : K.qX1.toFun (K.fH1mu.toFun h) = K.Pic_X.zero := by rw [← K.sq1b, hfx]
      rcases K.k1X_exact.2 _ hq with ⟨uX, huX⟩
      rcases hU.2 uX with ⟨uY, rfl⟩
      have hh : K.fH1mu.toFun (K.iY1.toFun uY) = K.fH1mu.toFun h := by rw [K.sq1a, huX]
      have heq : K.iY1.toFun uY = h := hH1.1 _ _ hh
      rw [← heq]
      exact K.k1Y_exact.1 uY
    · intro y hny
      rcases K.k1X_surj_tors y hny with ⟨hX, rfl⟩
      rcases hH1.2 hX with ⟨hY, rfl⟩
      exact ⟨K.qY1.toFun hY, K.k1Y_im_tors hY, K.sq1b hY⟩
    · intro x hx
      rw [← K.k2Y_ker]
      apply hH2.1
      rw [K.sq2a, (K.k2X_ker _).mpr hx, map_zero]
    · intro y
      rcases hH2.2 (K.iX2.toFun y) with ⟨hY, hhY⟩
      have hbr : K.fBrTors.toFun (K.qY2.toFun hY) = K.BrTors_X.zero := by
        rw [K.sq2b, hhY]
        exact K.k2X_exact.1 y
      have hqY : K.qY2.toFun hY = K.BrTors_Y.zero := hBr _ _ (by rw [hbr, map_zero])
      rcases K.k2Y_exact.2 hY hqY with ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      rw [← K.k2X_ker, map_sub, ← K.sq2a, hhY, abSub_self]
  exact ⟨hmod, part3a K.fPic n hmod⟩

/-! ### Part 4: Sharpness in Characteristic p ≥ 2 -/

private lemma abNsmul_int (n : Nat) (x : Int) :
    abNsmul intAbGrp n x = (n : Int) * x := by
  induction n with
  | zero => simp [abNsmul, intAbGrp]
  | succ k ih =>
    change Int.add (abNsmul intAbGrp k x) x = ((k + 1 : Nat) : Int) * x
    rw [ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [h, Int.add_mul, Int.one_mul]; rfl

private lemma abNsmul_zmod (p : Nat) (hp : p ≥ 2) (n : Nat) (a : Fin p) :
    (abNsmul (zmodAbGrp p hp) n a).val = (n * a.val) % p := by
  induction n with
  | zero => simp [abNsmul, zmodAbGrp]
  | succ k ih =>
    change ((abNsmul (zmodAbGrp p hp) k a).val + a.val) % p = ((k + 1) * a.val) % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private lemma bezout_aux : ∀ (s n p : Nat), n ≤ s →
    ∃ u v : Int, u * (n : Int) + v * (p : Int) = (Nat.gcd n p : Int) := by
  intro s
  induction s with
  | zero =>
    intro n p h
    have hn : n = 0 := by omega
    subst hn
    exact ⟨0, 1, by simp⟩
  | succ s ih =>
    intro n p h
    cases n with
    | zero =>
      exact ⟨0, 1, by simp⟩
    | succ n' =>
      let r := p % (n' + 1)
      let q := p / (n' + 1)
      have hr : r < n' + 1 := Nat.mod_lt p (Nat.succ_pos n')
      rcases ih r (n' + 1) (by omega) with ⟨u, v, huv⟩
      have hgcd : Nat.gcd (n' + 1) p = Nat.gcd r (n' + 1) := Nat.gcd_rec (n' + 1) p
      have hdiv : (p : Int) = (q : Int) * ((n' + 1 : Nat) : Int) + (r : Int) := by
        have hnat : p = q * (n' + 1) + r := by
          have := Nat.div_add_mod p (n' + 1)
          rw [Nat.mul_comm] at this
          exact this.symm
        omega
      refine ⟨v - u * (q : Int), u, ?_⟩
      rw [hgcd, ← huv, hdiv]
      rw [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      omega

private lemma bezout_coprime (n p : Nat) (hcop : Nat.gcd n p = 1) :
    ∃ u v : Int, u * (n : Int) + v * (p : Int) = 1 := by
  rcases bezout_aux n n p (Nat.le_refl _) with ⟨u, v, huv⟩
  rw [hcop] at huv
  exact ⟨u, v, huv⟩

private lemma int_mul_eq_zero_right {n : Nat} (hn : n > 0) {x : Int}
    (h : (n : Int) * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · exact absurd h1 (by omega)
  · exact h2

private lemma abNsmul_prod (A B : AbGrp) (n : Nat) (x : A.Carrier × B.Carrier) :
    abNsmul (prodAbGrp A B) n x = (abNsmul A n x.1, abNsmul B n x.2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (A.add (abNsmul (prodAbGrp A B) k x).1 x.1,
            B.add (abNsmul (prodAbGrp A B) k x).2 x.2) = _
    rw [ih]; rfl

private lemma part4 (p : Nat) (hp : p ≥ 2) :
    (∀ n : Nat, n > 0 → Nat.gcd n p = 1 → IsModNBij (frobPicHom p) n) ∧
    ¬ IsSurj (frobPicHom p) ∧
    (∀ n : Nat, n > 0 → Nat.gcd n p = 1 → IsModNBij (cuspPicHom p hp) n) ∧
    ¬ IsInj (cuspPicHom p hp) := by
  have hp_pos : p > 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hcop
    rcases bezout_coprime n p hcop with ⟨u, v, huv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro (x : Int) hnx _
      rw [abNsmul_int] at hnx
      exact int_mul_eq_zero_right hn hnx
    · intro (y : Int) hny
      rw [abNsmul_int] at hny
      have hy : y = 0 := int_mul_eq_zero_right hn hny
      exact ⟨(0 : Int), by rw [abNsmul_int, Int.mul_zero]; rfl, by rw [hy]; exact Int.mul_zero _⟩
    · intro (x : Int) ⟨(q : Int), hq⟩
      rw [abNsmul_int] at hq
      change (n : Int) * q = (p : Int) * x at hq
      refine ⟨(u * x + v * q : Int), ?_⟩
      rw [abNsmul_int]
      calc (n : Int) * (u * x + v * q)
          = (u * (n : Int)) * x + v * ((n : Int) * q) := by
            rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (n : Int) u,
                ← Int.mul_assoc, Int.mul_comm (n : Int) v, Int.mul_assoc]
            rw [Int.mul_assoc v (n : Int) q]
        _ = (u * (n : Int)) * x + v * ((p : Int) * x) := by rw [hq]
        _ = (u * (n : Int) + v * (p : Int)) * x := by
            rw [Int.add_mul, ← Int.mul_assoc]
        _ = 1 * x := by rw [huv]
        _ = x := Int.one_mul x
    · intro (y : Int)
      refine ⟨(v * y : Int), (u * y : Int), ?_⟩
      rw [abNsmul_int]
      change (n : Int) * (u * y) = y + -((p : Int) * (v * y))
      have h1 : (u * (n : Int)) * y + (v * (p : Int)) * y = y := by
        rw [← Int.add_mul, huv, Int.one_mul]
      have h2 : (n : Int) * (u * y) = (u * (n : Int)) * y := by
        rw [← Int.mul_assoc, Int.mul_comm (n : Int) u]
      have h3 : (p : Int) * (v * y) = (v * (p : Int)) * y := by
        rw [← Int.mul_assoc, Int.mul_comm (p : Int) v]
      rw [h2, h3]
      omega
  · intro hsurj
    rcases hsurj (1 : Int) with ⟨(m : Int), hm⟩
    change (p : Int) * m = 1 at hm
    have hdiv : (p : Int) ∣ 1 := ⟨m, hm.symm⟩
    have hle : (p : Int) ≤ 1 := Int.le_of_dvd (by decide) hdiv
    omega
  · intro n hn hcop
    rcases bezout_coprime n p hcop with ⟨u, v, huv⟩
    -- Helper: n * a ≡ 0 (mod p) → a = 0 in Fin p
    have hfin_inj : ∀ a : Fin p, (n * a.val) % p = 0 → a = (zmodAbGrp p hp).zero := by
      intro a ha
      apply Fin.ext
      change a.val = 0
      have hdvd : p ∣ n * a.val := Nat.dvd_of_mod_eq_zero ha
      have hdvda : p ∣ a.val := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hcop)) hdvd
      exact Nat.eq_zero_of_dvd_of_lt hdvda a.isLt
    -- Helper: every a : Fin p is in the image of n * _ mod p
    have hfin_surj : ∀ a : Fin p, ∃ b : Fin p, (n * b.val) % p = a.val := by
      intro a
      let uNat : Nat := Int.toNat (u % (p : Int))
      have hu_nonneg : 0 ≤ u % (p : Int) := Int.emod_nonneg u (by omega)
      have hu_eq : (uNat : Int) = u % (p : Int) := Int.toNat_of_nonneg hu_nonneg
      let b : Fin p := ⟨(uNat * a.val) % p, Nat.mod_lt _ hp_pos⟩
      refine ⟨b, ?_⟩
      have hmod : ((n * b.val : Nat) : Int) % (p : Int) = (a.val : Int) % (p : Int) := by
        have hb : (b.val : Int) % (p : Int) = ((uNat : Int) * (a.val : Int)) % (p : Int) := by
          simp only [b, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]
        calc ((n * b.val : Nat) : Int) % (p : Int)
            = ((n : Int) * (b.val : Int)) % (p : Int) := by rw [Int.natCast_mul]
          _ = (((n : Int) % (p : Int)) * ((b.val : Int) % (p : Int))) % (p : Int) := by rw [Int.mul_emod]
          _ = (((n : Int) % (p : Int)) * (((uNat : Int) * (a.val : Int)) % (p : Int))) % (p : Int) := by rw [hb]
          _ = ((n : Int) * ((uNat : Int) * (a.val : Int))) % (p : Int) := by rw [← Int.mul_emod]
          _ = ((u % (p : Int)) * (n : Int) * (a.val : Int)) % (p : Int) := by
              rw [hu_eq, ← Int.mul_assoc, Int.mul_comm (n : Int) (u % (p : Int))]
          _ = ((u * (n : Int)) * (a.val : Int)) % (p : Int) := by
              rw [Int.mul_emod, Int.mul_emod (u % (p : Int)), Int.emod_emod, ← Int.mul_emod u]
              rw [← Int.mul_emod]
          _ = ((1 - v * (p : Int)) * (a.val : Int)) % (p : Int) := by
              have h1 : u * (n : Int) = 1 - v * (p : Int) := by omega
              rw [h1]
          _ = ((a.val : Int) + (-(v * (a.val : Int))) * (p : Int)) % (p : Int) := by
              congr 1
              rw [Int.sub_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm (p : Int) (a.val : Int),
                  ← Int.mul_assoc, Int.sub_eq_add_neg, ← Int.neg_mul]
          _ = (a.val : Int) % (p : Int) := Int.add_mul_emod_self_right _ _ _
      have h1 : ((n * b.val) % p : Int) = ((a.val % p) : Int) := by
        simpa [Int.natCast_emod] using hmod
      have h2 : (n * b.val) % p = a.val % p := Int.ofNat.inj h1
      rw [h2, Nat.mod_eq_of_lt a.isLt]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨(m : Int), (a : Fin p)⟩ hnx hfx
      rw [abNsmul_prod] at hnx
      have hm : m = 0 := hfx
      have ha_eq : abNsmul (zmodAbGrp p hp) n a = (zmodAbGrp p hp).zero := congrArg Prod.snd hnx
      have hval : (n * a.val) % p = 0 := by
        rw [← abNsmul_zmod p hp n a, ha_eq]; rfl
      exact Prod.ext hm (hfin_inj a hval)
    · intro (y : Int) hny
      rw [abNsmul_int] at hny
      have hy : y = 0 := int_mul_eq_zero_right hn hny
      refine ⟨((0 : Int), (zmodAbGrp p hp).zero), ?_, hy.symm⟩
      rw [abNsmul_prod]
      exact Prod.ext (by rw [abNsmul_int, Int.mul_zero]; rfl) (abNsmul_zero _ n)
    · intro ⟨(m : Int), (a : Fin p)⟩ ⟨(q : Int), hq⟩
      rcases hfin_surj a with ⟨b, hb⟩
      refine ⟨(q, b), ?_⟩
      rw [abNsmul_prod]
      exact Prod.ext hq (Fin.ext (by rw [abNsmul_zmod, hb]))
    · intro (y : Int)
      refine ⟨(y, (zmodAbGrp p hp).zero), (0 : Int), ?_⟩
      rw [abNsmul_int, Int.mul_zero]
      exact (abSub_self intAbGrp y).symm
  · intro hinj
    let z0 : Fin p := ⟨0, hp_pos⟩
    let z1 : Fin p := ⟨1, by omega⟩
    have h01 : ((0 : Int), z0) = ((0 : Int), z1) := hinj ((0 : Int), z0) ((0 : Int), z1) rfl
    have hfin : z0 = z1 := congrArg Prod.snd h01
    have hval : (0 : Nat) = 1 := congrArg Fin.val hfin
    exact absurd hval (by decide)

end OMA.S_mo_480954

theorem OMA.solution : type_of% @OMA.S_mo_480954.main := by
  refine ⟨fun E => ⟨?_, ?_⟩, ⟨OMA.S_mo_480954.part2a, OMA.S_mo_480954.part2b⟩,
    ⟨fun φ n => OMA.S_mo_480954.part3a φ n, OMA.S_mo_480954.part3b⟩,
    OMA.S_mo_480954.part4⟩
  · intro h1 h2 h3 h4
    exact OMA.S_mo_480954.five_lemma
      E.y1 E.y2 E.y3 E.y4 E.x1 E.x2 E.x3 E.x4
      E.exY1 E.exY2 E.exY3 E.exX1 E.exX2 E.exX3
      E.fH1Z E.fH1O E.fPic E.fH2Z E.fH2O
      E.sq1 E.sq2 E.sq3 E.sq4 h1 h2 h3 h4
  · intro h1 h2 h3 h4
    have hbij := OMA.S_mo_480954.five_lemma
      E.y4 E.y5 E.y6 E.y7 E.x4 E.x5 E.x6 E.x7
      E.exY4 E.exY5 E.exY6 E.exX4 E.exX5 E.exX6
      E.fH2Z E.fH2O E.fH2Os E.fH3Z E.fH3O
      E.sq4 E.sq5 E.sq6 E.sq7 h1 h2 h3 h4
    exact ⟨hbij, OMA.S_mo_480954.isTorsBij_of_isBij E.fH2Os hbij⟩
