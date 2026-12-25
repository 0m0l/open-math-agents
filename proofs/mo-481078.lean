import OMAStatements.S_mo_481078

open OMA.S_mo_481078

namespace OMA.P_mo_481078

lemma mul_one (G : MultGrp) (a : G.carrier) : G.mul a G.one = a := by
  rw [G.mul_comm, G.one_mul]

lemma inv_mul (G : MultGrp) (a : G.carrier) : G.mul (G.inv a) a = G.one := by
  rw [G.mul_comm, G.mul_inv]

lemma mul_right_cancel (G : MultGrp) {a b c : G.carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, mul_one, mul_one] at h1
  exact h1

lemma inv_eq_of_mul_eq_one (G : MultGrp) {a b : G.carrier}
    (h : G.mul a b = G.one) : G.inv a = b := by
  apply mul_right_cancel G (c := a)
  rw [inv_mul, G.mul_comm b a, h]

lemma eq_one_of_inv_eq_one (G : MultGrp) {a : G.carrier}
    (h : G.inv a = G.one) : a = G.one := by
  have h1 := G.mul_inv a
  rw [h, mul_one] at h1
  exact h1

lemma inv_one (G : MultGrp) : G.inv G.one = G.one := by
  apply inv_eq_of_mul_eq_one G
  exact G.one_mul G.one

lemma inv_mul_distrib (G : MultGrp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv a) (G.inv b) := by
  apply inv_eq_of_mul_eq_one G
  calc
    G.mul (G.mul a b) (G.mul (G.inv a) (G.inv b))
      = G.mul a (G.mul b (G.mul (G.inv a) (G.inv b))) := G.mul_assoc ..
    _ = G.mul a (G.mul (G.inv a) (G.mul b (G.inv b))) := by
          rw [← G.mul_assoc b, G.mul_comm b (G.inv a), G.mul_assoc]
    _ = G.mul a (G.mul (G.inv a) G.one) := by rw [G.mul_inv]
    _ = G.mul a (G.inv a) := by rw [mul_one]
    _ = G.one := G.mul_inv a

lemma inv_inv (G : MultGrp) (a : G.carrier) : G.inv (G.inv a) = a := by
  apply inv_eq_of_mul_eq_one G
  exact inv_mul G a

lemma mpow_one (G : MultGrp) (n : Nat) : G.mpow G.one n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [MultGrp.mpow, ih, G.one_mul]

lemma mpow_mul (G : MultGrp) (a b : G.carrier) (n : Nat) :
    G.mpow (G.mul a b) n = G.mul (G.mpow a n) (G.mpow b n) := by
  induction n with
  | zero =>
    simp only [MultGrp.mpow, G.one_mul]
  | succ n ih =>
    simp only [MultGrp.mpow, ih]
    calc
      G.mul (G.mul (G.mpow a n) (G.mpow b n)) (G.mul a b)
        = G.mul (G.mpow a n) (G.mul (G.mpow b n) (G.mul a b)) := G.mul_assoc ..
      _ = G.mul (G.mpow a n) (G.mul a (G.mul (G.mpow b n) b)) := by
            rw [← G.mul_assoc (G.mpow b n), G.mul_comm (G.mpow b n) a, G.mul_assoc]
      _ = G.mul (G.mul (G.mpow a n) a) (G.mul (G.mpow b n) b) := by
            rw [← G.mul_assoc]

lemma mpow_inv (G : MultGrp) (a : G.carrier) (n : Nat) :
    G.mpow (G.inv a) n = G.inv (G.mpow a n) := by
  apply (inv_eq_of_mul_eq_one G ?_).symm
  rw [← mpow_mul, G.mul_inv, mpow_one]

lemma mpow_add (G : MultGrp) (a : G.carrier) (m n : Nat) :
    G.mpow a (m + n) = G.mul (G.mpow a m) (G.mpow a n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, MultGrp.mpow, mul_one]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [MultGrp.mpow, ih, G.mul_assoc]

lemma mpow_mul_exp (G : MultGrp) (a : G.carrier) (m n : Nat) :
    G.mpow (G.mpow a m) n = G.mpow a (m * n) := by
  induction n with
  | zero =>
    simp only [MultGrp.mpow, Nat.mul_zero]
  | succ n ih =>
    rw [MultGrp.mpow, ih, Nat.mul_succ, mpow_add]

lemma hom_map_nsmul {A : AbGrp} {G : MultGrp} (f : AbHom A G) (n : Nat) (x : A.carrier) :
    f.toFun (A.nsmul n x) = G.mpow (f.toFun x) n := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    simp only [AbGrp.nsmul, MultGrp.mpow, f.map_add, ih]

lemma q_nsmul_left (D : UniformizationDatum) (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
    D.q (D.M.nsmul n m) l = D.G.mpow (D.q m l) n := by
  induction n with
  | zero => exact D.q_zero_left l
  | succ n ih =>
    simp only [AbGrp.nsmul, MultGrp.mpow, D.q_add_left, ih]

lemma q_nsmul_right (D : UniformizationDatum) (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
    D.q m (D.L.nsmul n l) = D.G.mpow (D.q m l) n := by
  induction n with
  | zero => exact D.q_zero_right m
  | succ n ih =>
    simp only [AbGrp.nsmul, MultGrp.mpow, D.q_add_right, ih]

lemma eq_of_mul_inv_eq_one (G : MultGrp) {a b : G.carrier}
    (h : G.mul a (G.inv b) = G.one) : a = b := by
  have h1 := congrArg (fun x => G.mul x b) h
  rw [G.mul_assoc, inv_mul, mul_one, G.one_mul] at h1
  exact h1

lemma torsionEq_lam (D : UniformizationDatum) (n : Nat)
    (r1 r2 : TorsionRep D n) (h : TorsionEq D n r1 r2) :
    ModNEq D.L n r1.lam r2.lam := by
  rcases h with ⟨l0, hl0⟩
  refine ⟨l0, ?_⟩
  apply D.iota_inj
  intro m
  rw [← r2.pow_eq m, hl0 m, mpow_mul, r1.pow_eq m, ← q_nsmul_right, ← D.q_add_right]

lemma dualTorsionEq_ch (D : UniformizationDatum) (n : Nat)
    (u1 u2 : DualTorsionRep D n) (h : DualTorsionEq D n u1 u2) :
    ModNEq D.M n u1.ch u2.ch := by
  rcases h with ⟨m0, hm0⟩
  refine ⟨m0, ?_⟩
  apply D.iotaDual_inj
  intro l
  rw [← u2.pow_eq l, hm0 l, mpow_mul, u1.pow_eq l, ← q_nsmul_left, ← D.q_add_left]

lemma torsion_modN_iff (D : UniformizationDatum) (n : Nat) (r : TorsionRep D n) :
    ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r := by
  constructor
  · rintro ⟨c, hc⟩
    rw [D.L.zero_add] at hc
    let thom : AbHom D.M D.G :=
      { toFun := fun m => D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))
        map_zero := by
          rw [r.t.map_zero, D.q_zero_left, inv_one, D.G.one_mul]
        map_add := fun m1 m2 => by
          rw [r.t.map_add, D.q_add_left, inv_mul_distrib]
          calc
            D.G.mul (D.G.mul (r.t.toFun m1) (r.t.toFun m2))
              (D.G.mul (D.G.inv (D.q m1 c)) (D.G.inv (D.q m2 c)))
              = D.G.mul (r.t.toFun m1) (D.G.mul (r.t.toFun m2)
                  (D.G.mul (D.G.inv (D.q m1 c)) (D.G.inv (D.q m2 c)))) := D.G.mul_assoc ..
            _ = D.G.mul (r.t.toFun m1) (D.G.mul (D.G.inv (D.q m1 c))
                  (D.G.mul (r.t.toFun m2) (D.G.inv (D.q m2 c)))) := by
                    rw [← D.G.mul_assoc (r.t.toFun m2), D.G.mul_comm (r.t.toFun m2), D.G.mul_assoc]
            _ = D.G.mul (D.G.mul (r.t.toFun m1) (D.G.inv (D.q m1 c)))
                  (D.G.mul (r.t.toFun m2) (D.G.inv (D.q m2 c))) := by
                    rw [← D.G.mul_assoc] }
    let t : TTors D n :=
      { t := thom
        is_tors := fun m => by
          dsimp only [thom]
          rw [mpow_mul, r.pow_eq m, hc, q_nsmul_right, mpow_inv, D.G.mul_inv] }
    refine ⟨t, c, fun m => ?_⟩
    dsimp only [inclT, t, thom]
    rw [D.G.mul_assoc, inv_mul, mul_one]
  · rintro ⟨t, ht⟩
    exact torsionEq_lam D n (inclT D n t) r ht

lemma weil_pow_eq_one (D : UniformizationDatum) (n : Nat)
    (u : DualTorsionRep D n) (r : TorsionRep D n) :
    D.G.mpow (weilRep D n u r) n = D.G.one := by
  unfold weilRep
  rw [mpow_mul, mpow_inv, u.pow_eq r.lam, r.pow_eq u.ch, D.G.mul_inv]

lemma weil_shift_left (D : UniformizationDatum) (n : Nat)
    (u1 u2 : DualTorsionRep D n) (r : TorsionRep D n)
    (hu : DualTorsionEq D n u1 u2) :
    weilRep D n u1 r = weilRep D n u2 r := by
  rcases hu with ⟨m0, hm0⟩
  have hch : u2.ch = D.M.add u1.ch (D.M.nsmul n m0) := by
    apply D.iotaDual_inj
    intro l
    rw [← u2.pow_eq l, hm0 l, mpow_mul, u1.pow_eq l, ← q_nsmul_left, ← D.q_add_left]
  unfold weilRep
  rw [hm0 r.lam, hch, r.t.map_add, hom_map_nsmul, r.pow_eq m0, inv_mul_distrib]
  calc
    D.G.mul (u1.s.toFun r.lam) (D.G.inv (r.t.toFun u1.ch))
      = D.G.mul (D.G.mul (u1.s.toFun r.lam) (D.G.inv (r.t.toFun u1.ch))) D.G.one :=
          (mul_one _ _).symm
    _ = D.G.mul (D.G.mul (u1.s.toFun r.lam) (D.G.inv (r.t.toFun u1.ch)))
          (D.G.mul (D.q m0 r.lam) (D.G.inv (D.q m0 r.lam))) := by
          rw [D.G.mul_inv]
    _ = D.G.mul (D.G.mul (u1.s.toFun r.lam) (D.q m0 r.lam))
          (D.G.mul (D.G.inv (r.t.toFun u1.ch)) (D.G.inv (D.q m0 r.lam))) := by
          rw [D.G.mul_assoc, ← D.G.mul_assoc (D.G.inv (r.t.toFun u1.ch)),
              D.G.mul_comm (D.G.inv (r.t.toFun u1.ch)), D.G.mul_assoc, ← D.G.mul_assoc]

lemma weil_shift_right (D : UniformizationDatum) (n : Nat)
    (u : DualTorsionRep D n) (r1 r2 : TorsionRep D n)
    (hr : TorsionEq D n r1 r2) :
    weilRep D n u r1 = weilRep D n u r2 := by
  rcases hr with ⟨l0, hl0⟩
  have hlam : r2.lam = D.L.add r1.lam (D.L.nsmul n l0) := by
    apply D.iota_inj
    intro m
    rw [← r2.pow_eq m, hl0 m, mpow_mul, r1.pow_eq m, ← q_nsmul_right, ← D.q_add_right]
  unfold weilRep
  rw [hlam, u.s.map_add, hom_map_nsmul, u.pow_eq l0, hl0 u.ch, inv_mul_distrib]
  calc
    D.G.mul (u.s.toFun r1.lam) (D.G.inv (r1.t.toFun u.ch))
      = D.G.mul (D.G.mul (u.s.toFun r1.lam) (D.G.inv (r1.t.toFun u.ch))) D.G.one :=
          (mul_one _ _).symm
    _ = D.G.mul (D.G.mul (u.s.toFun r1.lam) (D.G.inv (r1.t.toFun u.ch)))
          (D.G.mul (D.q u.ch l0) (D.G.inv (D.q u.ch l0))) := by
          rw [D.G.mul_inv]
    _ = D.G.mul (D.G.mul (u.s.toFun r1.lam) (D.q u.ch l0))
          (D.G.mul (D.G.inv (r1.t.toFun u.ch)) (D.G.inv (D.q u.ch l0))) := by
          rw [D.G.mul_assoc, ← D.G.mul_assoc (D.G.inv (r1.t.toFun u.ch)),
              D.G.mul_comm (D.G.inv (r1.t.toFun u.ch)), D.G.mul_assoc, ← D.G.mul_assoc]

lemma weil_add_left (D : UniformizationDatum) (n : Nat)
    (u1 u2 u3 : DualTorsionRep D n) (r : TorsionRep D n)
    (h : DualTorsionProd D n u1 u2 u3) :
    weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r) := by
  rcases h with ⟨hs, hch⟩
  unfold weilRep
  rw [hs r.lam, hch, r.t.map_add, inv_mul_distrib]
  rw [D.G.mul_assoc, ← D.G.mul_assoc (u2.s.toFun r.lam),
      D.G.mul_comm (u2.s.toFun r.lam), D.G.mul_assoc, ← D.G.mul_assoc]

lemma weil_add_right (D : UniformizationDatum) (n : Nat)
    (u : DualTorsionRep D n) (r1 r2 r3 : TorsionRep D n)
    (h : TorsionProd D n r1 r2 r3) :
    weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2) := by
  rcases h with ⟨ht, hlam⟩
  unfold weilRep
  rw [hlam, u.s.map_add, ht u.ch, inv_mul_distrib]
  rw [D.G.mul_assoc, ← D.G.mul_assoc (u.s.toFun r2.lam),
      D.G.mul_comm (u.s.toFun r2.lam), D.G.mul_assoc, ← D.G.mul_assoc]

lemma weil_eval_left (D : UniformizationDatum) (n : Nat)
    (s : TDualTors D n) (r : TorsionRep D n) :
    weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  unfold weilRep inclTDual evalPairing
  dsimp only
  rw [r.t.map_zero, inv_one, mul_one]

lemma eval_modN (D : UniformizationDatum) (n : Nat)
    (s : TDualTors D n) (l1 l2 : D.L.carrier) (h : ModNEq D.L n l1 l2) :
    evalPairing D n s l1 = evalPairing D n s l2 := by
  rcases h with ⟨c, hc⟩
  unfold evalPairing
  rw [hc, s.s.map_add, hom_map_nsmul, s.is_tors c, mul_one]

lemma weil_toric_vanish (D : UniformizationDatum) (n : Nat)
    (s : TDualTors D n) (t : TTors D n) :
    weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  rw [weil_eval_left]
  unfold evalPairing inclT
  exact s.s.map_zero

lemma weil_eval_right (D : UniformizationDatum) (n : Nat)
    (u : DualTorsionRep D n) (t : TTors D n) :
    weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch) := by
  unfold weilRep inclT
  dsimp only
  rw [u.s.map_zero, D.G.one_mul]

lemma nondeg_left (D : UniformizationDatum) (n : Nat)
    (hroots : HasNRoots D n) (hsep : TorsionSeparates D n)
    (u : DualTorsionRep D n) (h : ∀ r : TorsionRep D n, weilRep D n u r = D.G.one) :
    ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l := by
  have hch_sep : ∀ t : TTors D n, t.t.toFun u.ch = D.G.one := by
    intro t
    have h1 := h (inclT D n t)
    rw [weil_eval_right] at h1
    exact eq_one_of_inv_eq_one D.G h1
  rcases hsep.1 u.ch hch_sep with ⟨m0, hm0⟩
  rw [D.M.zero_add] at hm0
  let shom : AbHom D.L D.G :=
    { toFun := fun l => D.G.mul (u.s.toFun l) (D.G.inv (D.q m0 l))
      map_zero := by
        rw [u.s.map_zero, D.q_zero_right, inv_one, D.G.one_mul]
      map_add := fun l1 l2 => by
        rw [u.s.map_add, D.q_add_right, inv_mul_distrib]
        calc
          D.G.mul (D.G.mul (u.s.toFun l1) (u.s.toFun l2))
            (D.G.mul (D.G.inv (D.q m0 l1)) (D.G.inv (D.q m0 l2)))
            = D.G.mul (u.s.toFun l1) (D.G.mul (u.s.toFun l2)
                (D.G.mul (D.G.inv (D.q m0 l1)) (D.G.inv (D.q m0 l2)))) := D.G.mul_assoc ..
          _ = D.G.mul (u.s.toFun l1) (D.G.mul (D.G.inv (D.q m0 l1))
                (D.G.mul (u.s.toFun l2) (D.G.inv (D.q m0 l2)))) := by
                  rw [← D.G.mul_assoc (u.s.toFun l2), D.G.mul_comm (u.s.toFun l2), D.G.mul_assoc]
          _ = D.G.mul (D.G.mul (u.s.toFun l1) (D.G.inv (D.q m0 l1)))
                (D.G.mul (u.s.toFun l2) (D.G.inv (D.q m0 l2))) := by
                  rw [← D.G.mul_assoc] }
  let s : TDualTors D n :=
    { s := shom
      is_tors := fun l => by
        dsimp only [shom]
        rw [mpow_mul, u.pow_eq l, hm0, q_nsmul_left, mpow_inv, D.G.mul_inv] }
  have hdeq : DualTorsionEq D n (inclTDual D n s) u := by
    refine ⟨m0, fun l => ?_⟩
    dsimp only [inclTDual, s, shom]
    rw [D.G.mul_assoc, inv_mul, mul_one]
  refine ⟨m0, fun l => ?_⟩
  rcases hroots.1 l with ⟨r, hr⟩
  have h1 := h r
  rw [← weil_shift_left D n (inclTDual D n s) u r hdeq, weil_eval_left] at h1
  unfold evalPairing at h1
  rw [hr] at h1
  exact eq_of_mul_inv_eq_one D.G h1

lemma nondeg_right (D : UniformizationDatum) (n : Nat)
    (hroots : HasNRoots D n) (hsep : TorsionSeparates D n)
    (r : TorsionRep D n) (h : ∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) :
    ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0 := by
  have hlam_sep : ∀ s : TDualTors D n, s.s.toFun r.lam = D.G.one := by
    intro s
    have h1 := h (inclTDual D n s)
    rw [weil_eval_left] at h1
    exact h1
  rcases hsep.2 r.lam hlam_sep with ⟨l0, hl0⟩
  rw [D.L.zero_add] at hl0
  let thom : AbHom D.M D.G :=
    { toFun := fun m => D.G.mul (r.t.toFun m) (D.G.inv (D.q m l0))
      map_zero := by
        rw [r.t.map_zero, D.q_zero_left, inv_one, D.G.one_mul]
      map_add := fun m1 m2 => by
        rw [r.t.map_add, D.q_add_left, inv_mul_distrib]
        calc
          D.G.mul (D.G.mul (r.t.toFun m1) (r.t.toFun m2))
            (D.G.mul (D.G.inv (D.q m1 l0)) (D.G.inv (D.q m2 l0)))
            = D.G.mul (r.t.toFun m1) (D.G.mul (r.t.toFun m2)
                (D.G.mul (D.G.inv (D.q m1 l0)) (D.G.inv (D.q m2 l0)))) := D.G.mul_assoc ..
          _ = D.G.mul (r.t.toFun m1) (D.G.mul (D.G.inv (D.q m1 l0))
                (D.G.mul (r.t.toFun m2) (D.G.inv (D.q m2 l0)))) := by
                  rw [← D.G.mul_assoc (r.t.toFun m2), D.G.mul_comm (r.t.toFun m2), D.G.mul_assoc]
          _ = D.G.mul (D.G.mul (r.t.toFun m1) (D.G.inv (D.q m1 l0)))
                (D.G.mul (r.t.toFun m2) (D.G.inv (D.q m2 l0))) := by
                  rw [← D.G.mul_assoc] }
  let t : TTors D n :=
    { t := thom
      is_tors := fun m => by
        dsimp only [thom]
        rw [mpow_mul, r.pow_eq m, hl0, q_nsmul_right, mpow_inv, D.G.mul_inv] }
  have hteq : TorsionEq D n (inclT D n t) r := by
    refine ⟨l0, fun m => ?_⟩
    dsimp only [inclT, t, thom]
    rw [D.G.mul_assoc, inv_mul, mul_one]
  refine ⟨l0, fun m => ?_⟩
  rcases hroots.2 m with ⟨u, hu⟩
  have h1 := h u
  rw [← weil_shift_right D n u (inclT D n t) r hteq, weil_eval_right] at h1
  have h2 := eq_one_of_inv_eq_one D.G h1
  rw [hu] at h2
  exact eq_of_mul_inv_eq_one D.G h2

def powDualTorsion (D : UniformizationDatum) (ell k : Nat)
    (u : DualTorsionRep D (ell ^ (k + 1))) : DualTorsionRep D (ell ^ k) where
  s :=
    { toFun := fun l => D.G.mpow (u.s.toFun l) ell
      map_zero := by rw [u.s.map_zero, mpow_one]
      map_add := fun l1 l2 => by rw [u.s.map_add, mpow_mul] }
  ch := u.ch
  pow_eq := fun l => by
    dsimp only
    rw [mpow_mul_exp, Nat.mul_comm, ← Nat.pow_succ, u.pow_eq]

def powTorsion (D : UniformizationDatum) (ell k : Nat)
    (r : TorsionRep D (ell ^ (k + 1))) : TorsionRep D (ell ^ k) where
  t :=
    { toFun := fun m => D.G.mpow (r.t.toFun m) ell
      map_zero := by rw [r.t.map_zero, mpow_one]
      map_add := fun m1 m2 => by rw [r.t.map_add, mpow_mul] }
  lam := r.lam
  pow_eq := fun m => by
    dsimp only
    rw [mpow_mul_exp, Nat.mul_comm, ← Nat.pow_succ, r.pow_eq]

lemma tate_compat (D : UniformizationDatum) (ell : Nat)
    (u : DualTateSeq D ell) (a : TateSeq D ell) (k : Nat) :
    D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
      weilRep D (ell ^ k) (u.level k) (a.level k) := by
  have hu : DualTorsionEq D (ell ^ k) (u.level k) (powDualTorsion D ell k (u.level (k + 1))) :=
    u.compat k
  have ha : TorsionEq D (ell ^ k) (a.level k) (powTorsion D ell k (a.level (k + 1))) :=
    a.compat k
  rw [weil_shift_left D (ell ^ k) _ _ _ hu,
      weil_shift_right D (ell ^ k) _ _ _ ha]
  unfold weilRep powDualTorsion powTorsion
  dsimp only
  rw [mpow_mul, mpow_inv]

lemma tate_lam_mod (D : UniformizationDatum) (ell : Nat)
    (a : TateSeq D ell) (k : Nat) :
    ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam :=
  torsionEq_lam D (ell ^ k) (a.level k) (powTorsion D ell k (a.level (k + 1))) (a.compat k)

end OMA.P_mo_481078

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D n
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact OMA.P_mo_481078.torsionEq_lam D n
    · exact OMA.P_mo_481078.torsion_modN_iff D n
    · exact OMA.P_mo_481078.weil_pow_eq_one D n
    · intro u1 u2 r1 r2 hu hr
      rw [OMA.P_mo_481078.weil_shift_left D n u1 u2 r1 hu,
          OMA.P_mo_481078.weil_shift_right D n u2 r1 r2 hr]
    · exact OMA.P_mo_481078.weil_add_left D n
    · exact OMA.P_mo_481078.weil_add_right D n
    · exact OMA.P_mo_481078.weil_eval_left D n
    · exact OMA.P_mo_481078.eval_modN D n
    · exact OMA.P_mo_481078.weil_toric_vanish D n
    · exact OMA.P_mo_481078.weil_eval_right D n
    · intro hroots hsep
      exact ⟨OMA.P_mo_481078.nondeg_left D n hroots hsep,
             OMA.P_mo_481078.nondeg_right D n hroots hsep⟩
  · intro D ell
    refine ⟨OMA.P_mo_481078.tate_compat D ell, ?_, ?_⟩
    · intro s a k
      exact ⟨OMA.P_mo_481078.weil_eval_left D (ell ^ k) (s.level k) (a.level k),
             OMA.P_mo_481078.tate_lam_mod D ell a k⟩
    · intro s t k
      exact OMA.P_mo_481078.weil_toric_vanish D (ell ^ k) (s.level k) (t.level k)
  · intro D hML n _ r u hu_s hu_ch
    unfold weilRep
    rw [← hu_ch, hu_s u.ch, D.G.mul_inv]
