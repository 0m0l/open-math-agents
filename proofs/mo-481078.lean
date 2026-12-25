import OMAStatements.S_mo_481078
import Mathlib

-- Problem: mo-481078
-- Upstream: https://mathoverflow.net/questions/481078
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_481078

namespace OMA.Aux_mo_481078

variable (G : MultGrp)

lemma rightOne (x : G.carrier) : G.mul x G.one = x := by
  rw [G.mul_comm, G.one_mul]

lemma shuffle (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.mul c d) = G.mul (G.mul a c) (G.mul b d) := by
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_comm b c, G.mul_assoc c, G.mul_assoc]

lemma cancel (a b : G.carrier) : G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.mul_comm (G.inv b), G.mul_inv, rightOne]

lemma eqOf (a b : G.carrier) (h : G.mul a (G.inv b) = G.one) : a = b := by
  exact (cancel G a b).symm.trans (by rw [h, G.one_mul])

lemma uniqueInv (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  rw [← G.one_mul (G.inv a), ← h, G.mul_comm a b, G.mul_assoc, G.mul_inv, rightOne]

lemma invMul (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv a) (G.inv b) := by
  apply uniqueInv
  rw [shuffle, G.mul_inv, G.mul_inv, G.one_mul]

lemma powMul (a b : G.carrier) (n : Nat) :
    G.mpow (G.mul a b) n = G.mul (G.mpow a n) (G.mpow b n) := by
  induction n with
  | zero => simp only [MultGrp.mpow, G.one_mul]
  | succ n ih => rw [MultGrp.mpow, ih, shuffle, MultGrp.mpow, MultGrp.mpow]

lemma powInv (a : G.carrier) (n : Nat) :
    G.mpow (G.inv a) n = G.inv (G.mpow a n) := by
  induction n with
  | zero => exact (uniqueInv G G.one G.one (G.one_mul _)).symm
  | succ n ih => rw [MultGrp.mpow, ih, MultGrp.mpow, invMul]

lemma iter (a : G.carrier) (e k : Nat) :
    G.mpow (G.mpow a e) (e ^ k) = G.mpow a (e ^ (k+1)) := by
  have add (i j : Nat) : G.mpow a (i+j) = G.mul (G.mpow a i) (G.mpow a j) := by
    induction j with
    | zero => exact (rightOne G _).symm
    | succ j ih => rw [Nat.add_succ, MultGrp.mpow, ih, G.mul_assoc, MultGrp.mpow]
  rw [Nat.pow_succ]
  generalize e ^ k = n
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [MultGrp.mpow, ih, Nat.succ_mul, add]

lemma mapN {A : AbGrp} {B : MultGrp} (f : AbHom A B) (n : Nat) (x : A.carrier) :
    f.toFun (A.nsmul n x) = B.mpow (f.toFun x) n := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => rw [AbGrp.nsmul, f.map_add, ih, MultGrp.mpow]

variable {D : UniformizationDatum} {n : Nat}

lemma qR (D : UniformizationDatum) (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
    D.q m (D.L.nsmul n l) = D.G.mpow (D.q m l) n :=
  mapN (A := D.L) (B := D.G) ⟨D.q m, D.q_zero_right m, D.q_add_right m⟩ n l

lemma qL (D : UniformizationDatum) (n : Nat) (m : D.M.carrier) (l : D.L.carrier) :
    D.q (D.M.nsmul n m) l = D.G.mpow (D.q m l) n :=
  mapN (A := D.M) (B := D.G)
    ⟨fun x => D.q x l, D.q_zero_left l, fun x y => D.q_add_left x y l⟩ n m

lemma period (r : TorsionRep D n) (l b : D.L.carrier)
    (h : ∀ m, D.G.mpow (D.G.mul (r.t.toFun m) (D.q m b)) n = D.q m l) :
    l = D.L.add r.lam (D.L.nsmul n b) := by
  apply D.iota_inj
  intro m
  rw [← h, powMul, r.pow_eq, D.q_add_right, qR]

lemma character (u : DualTorsionRep D n) (m c : D.M.carrier)
    (h : ∀ l, D.G.mpow (D.G.mul (u.s.toFun l) (D.q c l)) n = D.q m l) :
    m = D.M.add u.ch (D.M.nsmul n c) := by
  apply D.iotaDual_inj
  intro l
  rw [← h, powMul, u.pow_eq, D.q_add_left, qL]

lemma shift (u : DualTorsionRep D n) (r : TorsionRep D n)
    (m c : D.M.carrier) (l b : D.L.carrier)
    (hm : m = D.M.add u.ch (D.M.nsmul n c))
    (hl : l = D.L.add r.lam (D.L.nsmul n b)) :
    D.G.mul (D.G.mul (u.s.toFun l) (D.q c l))
      (D.G.inv (D.G.mul (r.t.toFun m) (D.q m b))) = weilRep D n u r := by
  rw [hm, hl, u.s.map_add, r.t.map_add, mapN, mapN, u.pow_eq, r.pow_eq,
    D.q_add_right, D.q_add_left, qR, qL, D.G.mul_assoc (u.s.toFun _),
    D.G.mul_assoc (r.t.toFun _), ← D.G.mul_assoc (D.q u.ch b),
    D.G.mul_comm (D.q u.ch b) (D.q c r.lam), D.G.mul_assoc (D.q c r.lam),
    invMul, shuffle, D.G.mul_inv, rightOne]
  rfl

lemma congrPeriod (r v : TorsionRep D n) (h : TorsionEq D n r v) :
    ModNEq D.L n r.lam v.lam := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, period r _ b (fun m => by rw [← hb, v.pow_eq])⟩

lemma kernel (r : TorsionRep D n) :
    ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r := by
  constructor
  · rintro ⟨b, hb⟩
    rw [D.L.zero_add] at hb
    let f : AbHom D.M D.G :=
      { toFun := fun m => D.G.mul (r.t.toFun m) (D.G.inv (D.q m b))
        map_zero := by rw [r.t.map_zero, D.q_zero_left, D.G.mul_inv]
        map_add := by
          intro x y
          rw [r.t.map_add, D.q_add_left, invMul, shuffle] }
    have hf (m) : D.G.mpow (f.toFun m) n = D.G.one := by
      dsimp [f]
      rw [powMul, powInv, r.pow_eq, hb, qR, D.G.mul_inv]
    exact ⟨⟨f, hf⟩, b, fun m => (cancel D.G (r.t.toFun m) (D.q m b)).symm⟩
  · rintro ⟨t, ht⟩
    exact congrPeriod _ _ ht

lemma evaluation (s : TDualTors D n) (r : TorsionRep D n) :
    weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  change D.G.mul (s.s.toFun r.lam) (D.G.inv (r.t.toFun D.M.zero)) = s.s.toFun r.lam
  rw [r.t.map_zero, uniqueInv D.G _ _ (D.G.one_mul D.G.one), rightOne]

lemma vanishes (s : TDualTors D n) (t : TTors D n) :
    weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  rw [evaluation]
  exact s.s.map_zero

lemma perfect (roots : HasNRoots D n) (sep : TorsionSeparates D n) :
    (∀ u : DualTorsionRep D n, (∀ r, weilRep D n u r = D.G.one) →
      ∃ c, ∀ l, u.s.toFun l = D.q c l) ∧
    (∀ r : TorsionRep D n, (∀ u, weilRep D n u r = D.G.one) →
      ∃ b, ∀ m, r.t.toFun m = D.q m b) := by
  constructor
  · intro u h
    have H (r) := eqOf D.G _ _ (h r)
    obtain ⟨c, hc⟩ := sep.1 u.ch (fun t =>
      (H (inclT D n t)).symm.trans u.s.map_zero)
    rw [D.M.zero_add] at hc
    refine ⟨c, fun l => ?_⟩
    obtain ⟨r, hr⟩ := roots.1 l
    rw [← hr, H r, hc, mapN, r.pow_eq]
  · intro r h
    have H (u) := eqOf D.G _ _ (h u)
    obtain ⟨b, hb⟩ := sep.2 r.lam (fun s =>
      (H (inclTDual D n s)).trans r.t.map_zero)
    rw [D.L.zero_add] at hb
    refine ⟨b, fun m => ?_⟩
    obtain ⟨u, hu⟩ := roots.2 m
    rw [← hu, ← H u, hb, mapN, u.pow_eq]

lemma transition {e : Nat} (a : TateSeq D e) (k : Nat) (b : D.L.carrier)
    (hb : ∀ m, D.G.mpow ((a.level (k+1)).t.toFun m) e =
      D.G.mul ((a.level k).t.toFun m) (D.q m b)) :
    (a.level (k+1)).lam = D.L.add (a.level k).lam (D.L.nsmul (e^k) b) := by
  apply period
  intro m
  rw [← hb, iter, (a.level (k+1)).pow_eq]

end OMA.Aux_mo_481078

open OMA.Aux_mo_481078

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D n
    refine ⟨⟨congrPeriod, kernel⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨evaluation, ?_, vanishes, ?_⟩, perfect⟩
    · intro u r
      unfold weilRep
      rw [powMul, powInv, u.pow_eq, r.pow_eq, D.G.mul_inv]
    · rintro u v r t ⟨c, hc⟩ ⟨b, hb⟩
      have hm := character u v.ch c (fun l => by rw [← hc, v.pow_eq])
      have hl := period r t.lam b (fun m => by rw [← hb, t.pow_eq])
      symm
      change D.G.mul (v.s.toFun t.lam) (D.G.inv (t.t.toFun v.ch)) = _
      rw [hc, hb]
      exact shift u r _ c _ b hm hl
    · rintro u v w r ⟨h, g⟩
      unfold weilRep
      rw [h, g, r.t.map_add, invMul, shuffle]
    · rintro u r t w ⟨h, g⟩
      unfold weilRep
      rw [h, g, u.s.map_add, invMul, shuffle]
    · rintro s l l' ⟨b, hb⟩
      unfold evalPairing
      rw [hb, s.s.map_add, mapN, s.is_tors, rightOne]
    · intro u t
      change D.G.mul (u.s.toFun D.L.zero) _ = _
      rw [u.s.map_zero, D.G.one_mul]
      rfl
  · intro D e
    refine ⟨?_, ?_, fun s t k => vanishes (s.level k) (t.level k)⟩
    · intro u a k
      obtain ⟨c, hc⟩ := u.compat k
      obtain ⟨b, hb⟩ := a.compat k
      have hm := character (u.level k) (u.level (k+1)).ch c (fun l => by
        rw [← hc, iter, (u.level (k+1)).pow_eq])
      unfold weilRep
      rw [powMul, powInv, hc, hb]
      exact shift (u.level k) (a.level k) _ c _ b hm (transition a k b hb)
    · intro s a k
      obtain ⟨b, hb⟩ := a.compat k
      exact ⟨evaluation (s.level k) (a.level k), b, transition a k b hb⟩
  · intro D h n _ r u f g
    unfold weilRep
    rw [← g, f, D.G.mul_inv]
