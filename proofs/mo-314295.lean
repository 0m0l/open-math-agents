import OMAStatements.S_mo_314295
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_314295

namespace OMA.P_mo_314295

def ag (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

def gg (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv
  npow := @npowRec G.Carrier ⟨G.one⟩ ⟨G.mul⟩
  zpow := @zpowRec G.Carrier ⟨G.one⟩ ⟨G.mul⟩ ⟨G.inv⟩ (@npowRec G.Carrier ⟨G.one⟩ ⟨G.mul⟩)

theorem ad (A : AbGrp) (x y : A.Carrier) : @HAdd.hAdd _ _ _ (by letI := ag A; infer_instance) x y = A.add x y := rfl
theorem ng (A : AbGrp) (x : A.Carrier) : (letI := ag A; -x) = A.neg x := rfl
theorem zr (A : AbGrp) : (letI := ag A; (0 : A.Carrier)) = A.zero := rfl

variable {A : AbGrp} {H G : Grp} {C : CechCover}

theorem subzero (x y : A.Carrier) : A.sub x y = A.zero ↔ x = y := by
  let := ag A
  exact sub_eq_zero

theorem deltaSub (f g : C.Idx → C.Idx → A.Carrier) (i j k : C.Idx) :
    cechDelta1 A (fun x y => A.sub (f x y) (g x y)) i j k =
      A.sub (cechDelta1 A f i j k) (cechDelta1 A g i j k) := by
  let := ag A
  simp only [cechDelta1, AbGrp.sub, ← ad, ← ng]
  abel

theorem firstP : Pillar1CechGerbes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A I f i j k
    let := ag A
    simp only [cechDelta1, cechDelta0, AbGrp.sub, ← ad, ← ng, ← zr]
    abel
  · intro A I g i j k l
    let := ag A
    simp only [cechDelta2, cechDelta1, AbGrp.sub, ← ad, ← ng, ← zr]
    abel
  · intro A C X
    refine ⟨fun _ _ => A.zero, fun i j k _ => ?_⟩
    rw [cechDelta1, (subzero _ _).2 rfl, A.zero_add, (subzero _ _).2 rfl]
  · intro A C X Y ⟨f, hf⟩
    refine ⟨fun x y => A.neg (f x y), fun i j k h => ?_⟩
    let := ag A
    calc
      _ = A.neg (cechDelta1 A f i j k) := by
        simp only [cechDelta1, AbGrp.sub, ← ad, ← ng]
        abel
      _ = _ := by rw [hf i j k h]; simp only [AbGrp.sub, ← ad, ← ng]; abel
  · intro A C X Y Z ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨fun x y => A.add (f x y) (g x y), fun i j k h => ?_⟩
    let := ag A
    calc
      _ = A.add (cechDelta1 A f i j k) (cechDelta1 A g i j k) := by
        simp only [cechDelta1, AbGrp.sub, ← ad, ← ng]
        abel
      _ = _ := by rw [hf i j k h, hg i j k h]; simp only [AbGrp.sub, ← ad, ← ng]; abel
  · intro A C X X' Y Y' ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨fun x y => A.add (f x y) (g x y), fun i j k h => ?_⟩
    let := ag A
    calc
      _ = A.add (cechDelta1 A f i j k) (cechDelta1 A g i j k) := by
        simp only [cechDelta1, AbGrp.sub, ← ad, ← ng]
        abel
      _ = _ := by
        rw [hf i j k h, hg i j k h]
        simp only [gerbeTensor, AbGrp.sub, ← ad, ← ng]
        abel
  · intro A C X
    refine ⟨fun _ _ => A.zero, fun i j k _ => ?_⟩
    let := ag A
    simp only [cechDelta1, gerbeTensor, gerbeDual, trivialGerbe, AbGrp.sub, ← ad, ← ng, ← zr]
    abel
  · intro A C X f g hf hg
    refine ⟨⟨fun i j => A.sub (f i j) (g i j), fun i j k h => ?_⟩, fun _ _ => rfl, ?_⟩
    · rw [deltaSub (C := C), hf i j k h, hg i j k h, subzero]
    · exact ⟨fun ⟨u, hu⟩ => ⟨u, fun i j h => (hu i j h).symm⟩,
        fun ⟨u, hu⟩ => ⟨u, fun i j h => (hu i j h).symm⟩⟩

variable (E : CentralExt A H G)

theorem secRule (x y : G.Carrier) :
    H.mul (E.sec x) (E.sec y) = H.mul (E.iota (extCocycle E x y)) (E.sec (G.mul x y)) := by
  let := gg H
  unfold extCocycle
  rw [E.iota_kerExtract]
  change _ = (_ * (_ : H.Carrier)⁻¹) * _
  simp [mul_assoc]

theorem prodRule (a b : A.Carrier) (x y : H.Carrier) :
    H.mul (H.mul (E.iota a) x) (H.mul (E.iota b) y) =
      H.mul (E.iota (A.add a b)) (H.mul x y) := by
  rw [E.iota_add, H.mul_assoc, ← H.mul_assoc x, ← E.iota_central b x]
  simp only [H.mul_assoc]

theorem extIdentity (x y z : G.Carrier) :
    A.add (extCocycle E x y) (extCocycle E (G.mul x y) z) =
    A.add (extCocycle E y z) (extCocycle E x (G.mul y z)) := by
  apply E.iota_inj
  let := gg H
  apply mul_right_cancel (b := E.sec (G.mul (G.mul x y) z))
  change H.mul _ _ = H.mul _ _
  calc
    _ = H.mul (H.mul (E.sec x) (E.sec y)) (E.sec z) := by
      rw [E.iota_add, H.mul_assoc, ← secRule E (G.mul x y) z,
        ← H.mul_assoc, ← secRule E x y]
    _ = _ := by
      rw [H.mul_assoc, secRule E y z, ← H.mul_assoc (E.sec x),
        ← E.iota_central, H.mul_assoc, secRule E x (G.mul y z),
        ← H.mul_assoc, ← E.iota_add, G.mul_assoc x y z]

theorem factor (x y : H.Carrier) (h : E.pi x = E.pi y) :
    ∃ a : A.Carrier, x = H.mul (E.iota a) y := by
  let := gg H
  let := gg G
  have hy : G.mul (E.pi (H.inv y)) (E.pi y) = G.one := by
    rw [← E.pi_mul, H.mul_left_inv, E.pi_one]
  have hy' : E.pi (H.inv y) = G.inv (E.pi y) := by
    exact eq_inv_of_mul_eq_one_left hy
  have hk : E.pi (H.mul x (H.inv y)) = G.one := by rw [E.pi_mul, hy', h, G.mul_right_inv]
  refine ⟨E.kerExtract _ hk, ?_⟩
  rw [E.iota_kerExtract]
  change x = (x * y⁻¹) * y
  simp [mul_assoc]

theorem mulCoeff (a b d : A.Carrier) (x y z : H.Carrier)
    (h : H.mul x y = H.mul (E.iota d) z) :
    H.mul (H.mul (E.iota a) x) (H.mul (E.iota b) y) =
      H.mul (E.iota (A.add (A.add a b) d)) z := by
  rw [prodRule, h, E.iota_add (A.add a b) d, H.mul_assoc]

theorem coeffEq (a b : A.Carrier) (z : H.Carrier)
    (h : H.mul (E.iota a) z = H.mul (E.iota b) z) : a = b := by
  let := gg H
  exact E.iota_inj _ _ (mul_right_cancel h)

theorem transfer (a b c d e : A.Carrier) (x y z X Y Z : H.Carrier)
    (hx : X = H.mul (E.iota a) x) (hy : Y = H.mul (E.iota b) y)
    (hz : Z = H.mul (E.iota c) z)
    (h : H.mul x y = H.mul (E.iota d) z)
    (h' : H.mul X Y = H.mul (E.iota e) Z) :
    A.add (A.sub b c) a = A.sub e d := by
  let := ag A
  have eq := mulCoeff E a b d x y z h
  rw [← hx, ← hy, h', hz, ← H.mul_assoc, ← E.iota_add] at eq
  have rel := coeffEq E _ _ z eq
  change e + c = a + b + d at rel
  change b - c + a = e - d
  calc
    _ = (a + b + d) - c - d := by abel
    _ = _ := by rw [← rel]; abel

theorem rawRule (P : PrincipalGBundle C G) (i j k : C.Idx) (h : C.ov3 i j k) :
    H.mul (E.sec (P.trans i j)) (E.sec (P.trans j k)) =
      H.mul (E.iota (liftingGerbeRaw E P i j k)) (E.sec (P.trans i k)) := by
  simpa only [liftingGerbeRaw, P.cocycle i j k h] using secRule E (P.trans i j) (P.trans j k)

theorem rawCocycle (P : PrincipalGBundle C G) (i j k l : C.Idx) (h : C.ov4 i j k l) :
    cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero := by
  let := ag A
  have e := extIdentity E (P.trans i j) (P.trans j k) (P.trans k l)
  rw [P.cocycle i j k (C.ov4_d3 i j k l h), P.cocycle j k l (C.ov4_d0 i j k l h)] at e
  calc
    _ = A.sub (A.add (extCocycle E (P.trans j k) (P.trans k l)) (extCocycle E (P.trans i j) (P.trans j l)))
        (A.add (extCocycle E (P.trans i j) (P.trans j k)) (extCocycle E (P.trans i k) (P.trans k l))) := by
      simp only [cechDelta2, liftingGerbeRaw, AbGrp.sub, ← ad, ← ng]
      abel
    _ = A.zero := (subzero _ _).2 e.symm

theorem liftRule (P : PrincipalGBundle C G) (L : BundleLift E P)
    (i j k : C.Idx) (h : C.ov3 i j k) :
    H.mul (L.liftTrans i j) (L.liftTrans j k) = H.mul (E.iota A.zero) (L.liftTrans i k) := by
  rw [L.cocycle i j k h, E.iota_zero, H.one_mul]

theorem liftIff (P : PrincipalGBundle C G) (hG : ∀ i j k l, C.ov4 i j k l →
    cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero) :
    HasBundleLift E P ↔ GerbeTrivial A C ⟨liftingGerbeRaw E P, hG⟩ := by
  let := ag A
  constructor
  · intro ⟨L⟩
    choose f hf using fun i j => factor E (E.sec (P.trans i j)) (L.liftTrans i j)
      ((E.pi_sec _).trans (L.proj i j).symm)
    refine ⟨f, fun i j k h => ?_⟩
    have eq := transfer E _ _ _ _ _ _ _ _ _ _ _ (hf i j) (hf j k) (hf i k)
      (liftRule E P L i j k h) (rawRule E P i j k h)
    change _ = liftingGerbeRaw E P i j k - 0 at eq
    rwa [sub_zero] at eq
  · intro ⟨f, hf⟩
    refine ⟨⟨fun i j => H.mul (E.iota (A.neg (f i j))) (E.sec (P.trans i j)),
      fun i j => by rw [E.pi_mul, E.pi_iota, E.pi_sec, G.one_mul], fun i j k h => ?_⟩⟩
    rw [mulCoeff E _ _ _ _ _ _ (rawRule E P i j k h)]
    have eq := hf i j k h
    change f j k - f i k + f i j = liftingGerbeRaw E P i j k at eq
    congr 2
    change -f i j + -f j k + liftingGerbeRaw E P i j k = -f i k
    rw [← eq]
    abel

theorem secondP : Pillar2LiftingGerbes := by
  refine ⟨fun _ _ _ E => extIdentity E, fun _ _ _ _ E => rawCocycle E,
    fun _ _ _ _ E => liftIff E, ?_, ?_⟩
  · intro A H G C E P L M
    choose f hf using fun i j => factor E (L.liftTrans i j) (M.liftTrans i j)
      ((L.proj i j).trans (M.proj i j).symm)
    refine ⟨⟨f, fun i j k h => ?_⟩, hf⟩
    have eq := transfer E _ _ _ _ _ _ _ _ _ _ _ (hf i j) (hf j k) (hf i k)
      (liftRule E P M i j k h) (liftRule E P L i j k h)
    exact eq.trans ((subzero _ _).2 rfl)
  · intro A H G C E F P hE hF hi hp
    let := ag A
    choose f hf using fun i j => factor E (E.sec (P.trans i j)) (F.sec (P.trans i j))
      (by rw [E.pi_sec, hp, F.pi_sec])
    refine ⟨f, fun i j k h => ?_⟩
    have r := rawRule F P i j k h
    rw [← hi] at r
    exact transfer E _ _ _ _ _ _ _ _ _ _ _ (hf i j) (hf j k) (hf i k) r (rawRule E P i j k h)

theorem bdryEval (B : BordismComplex A C) (w : B.ch3.Carrier) (X : CechGerbe A C) :
    B.eval2 (B.bdry3 w) X.val = A.zero := by
  rw [B.stokes3, B.eval3_congr w _ (fun _ _ _ _ => A.zero) X.cocycle, B.eval3_zero_right]

theorem thirdP : Pillar3CobordismHolonomy := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A C B s X Y hs ⟨f, hf⟩
    have e := B.stokes2 s f
    rw [hs, B.eval1_zero_left, B.eval2_congr s _ _ hf] at e
    unfold AbGrp.sub at e
    rw [B.eval2_add_right, B.eval2_neg_right] at e
    exact (subzero _ _).1 e.symm
  · intro A C B s t w X hw
    have e := bdryEval B w X
    rw [← hw, AbGrp.sub, B.eval2_add_left, B.eval2_neg_left] at e
    exact (subzero _ _).1 e
  · intro A C B s X hs ⟨w, hw⟩
    exact hs (hw ▸ bdryEval B w X)
  · intro A C B w v s f hw hv
    refine ⟨hw ▸ B.stokes3 w f, ?_⟩
    rw [AbGrp.sub, B.eval3_add_left, B.eval3_neg_left, ← B.stokes3, ← B.stokes3, hw, hv]
    exact (subzero _ _).2 rfl
  · intro A C B s t X Y
    exact ⟨B.eval2_add_left s t X.val, B.eval2_add_right s X.val Y.val⟩

theorem parity (f : Fin 6 → Fin 6 → Bool) : rp2TriSum (cechDelta1 z2AbGrp f) = false := by
  let : Std.Associative xor := ⟨Bool.xor_assoc⟩
  let : Std.Commutative xor := ⟨Bool.xor_comm⟩
  calc
    _ = xor (xor (f ⟨0, by decide⟩ ⟨1, by decide⟩) (f ⟨0, by decide⟩ ⟨1, by decide⟩))
      (xor (xor (f ⟨0, by decide⟩ ⟨2, by decide⟩) (f ⟨0, by decide⟩ ⟨2, by decide⟩))
      (xor (xor (f ⟨0, by decide⟩ ⟨3, by decide⟩) (f ⟨0, by decide⟩ ⟨3, by decide⟩))
      (xor (xor (f ⟨0, by decide⟩ ⟨4, by decide⟩) (f ⟨0, by decide⟩ ⟨4, by decide⟩))
      (xor (xor (f ⟨0, by decide⟩ ⟨5, by decide⟩) (f ⟨0, by decide⟩ ⟨5, by decide⟩))
      (xor (xor (f ⟨1, by decide⟩ ⟨2, by decide⟩) (f ⟨1, by decide⟩ ⟨2, by decide⟩))
      (xor (xor (f ⟨1, by decide⟩ ⟨3, by decide⟩) (f ⟨1, by decide⟩ ⟨3, by decide⟩))
      (xor (xor (f ⟨1, by decide⟩ ⟨4, by decide⟩) (f ⟨1, by decide⟩ ⟨4, by decide⟩))
      (xor (xor (f ⟨1, by decide⟩ ⟨5, by decide⟩) (f ⟨1, by decide⟩ ⟨5, by decide⟩))
      (xor (xor (f ⟨2, by decide⟩ ⟨3, by decide⟩) (f ⟨2, by decide⟩ ⟨3, by decide⟩))
      (xor (xor (f ⟨2, by decide⟩ ⟨4, by decide⟩) (f ⟨2, by decide⟩ ⟨4, by decide⟩))
      (xor (xor (f ⟨2, by decide⟩ ⟨5, by decide⟩) (f ⟨2, by decide⟩ ⟨5, by decide⟩))
      (xor (xor (f ⟨3, by decide⟩ ⟨4, by decide⟩) (f ⟨3, by decide⟩ ⟨4, by decide⟩))
      (xor (xor (f ⟨3, by decide⟩ ⟨5, by decide⟩) (f ⟨3, by decide⟩ ⟨5, by decide⟩))
      (xor (f ⟨4, by decide⟩ ⟨5, by decide⟩) (f ⟨4, by decide⟩ ⟨5, by decide⟩))))))))))))))) := by
      simp only [rp2TriSum, rp2Tris, List.foldl_cons, List.foldl_nil, cechDelta1, AbGrp.sub,
        z2AbGrp, id, Bool.false_xor]
      ac_rfl
    _ = false := by simp only [Bool.xor_self]

theorem foldEq {T : Type} (l : List T) (f g : T → Bool)
    (h : ∀ t ∈ l, f t = g t) (b : Bool) :
    l.foldl (fun a t => xor a (f t)) b = l.foldl (fun a t => xor a (g t)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [h t (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem t hu)) _

theorem fourthP : Pillar4RP2Model := by
  have hval : rp2TriSum rp2LiftingGerbe.val = true := by decide
  have ht : ¬ GerbeTrivial z2AbGrp rp2Cover rp2LiftingGerbe := by
    rintro ⟨f, hf⟩
    have hm : ∀ i j k : Fin 6, (i,j,k) ∈ rp2Tris → isRP2Tri i j k = true := by decide
    have e : rp2TriSum (cechDelta1 z2AbGrp f) = rp2TriSum rp2LiftingGerbe.val :=
      foldEq _ _ _ (fun ⟨i,j,k⟩ h => hf i j k (hm i j k h)) _
    exact Bool.noConfusion ((parity f).symm.trans (e.trans hval))
  refine ⟨ht, fun hl => ht ((liftIff z4CentralExt rp2TautBundle rp2LiftingGerbe.cocycle).1 hl),
    hval, parity, ?_⟩
  intro B s hs ⟨w, hw⟩
  have e := bdryEval B w rp2LiftingGerbe
  rw [hw, hs, hval] at e
  exact Bool.noConfusion e

end OMA.P_mo_314295

theorem OMA.solution : type_of% @OMA.S_mo_314295.main :=
  ⟨OMA.P_mo_314295.firstP, OMA.P_mo_314295.secondP, OMA.P_mo_314295.thirdP, OMA.P_mo_314295.fourthP⟩
