import OMAStatements.S_mo_449692
import Mathlib

-- Problem: mo-449692
-- Upstream: https://mathoverflow.net/questions/449692
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_449692
open OMA.S_mo_449692
local instance ar (A : DiffGradedAlg) : Ring A.Carrier := A.instRing
local instance sr (O : ScalarDGA) : Ring O.Carrier := O.instRing
local instance cr (O : ScalarDGA) : CommRing O.R := O.instCommRing

variable {I : Type} {A : DiffGradedAlg} {O : ScalarDGA}
variable (T : GradedTrace A O) (G : TransitionCocycle I A) (a b c e : I)

def D (O : ScalarDGA) : O.Carrier →+ O.Carrier :=
  AddMonoidHom.mk' O.d O.d_add
def S (O : ScalarDGA) (r : O.R) : O.Carrier →+ O.Carrier :=
  AddMonoidHom.mk' (O.smul r) (O.smul_add r)
def L (T : GradedTrace A O) : A.Carrier →+ O.Carrier :=
  AddMonoidHom.mk' T.tr T.tr_add

lemma ht : A.IsHomog 1 (theta G a b) :=
  A.homog_mul (A.d_homog (G.g_homog a b)) (G.g_homog b a)

lemma law : theta G a c = theta G a b + G.g a b * theta G b c * G.g b a := by
  unfold theta
  rw [← G.g_cocycle a b c, A.d_mul (G.g_homog a b)]
  simp [altSign, add_mul, mul_assoc, G.g_cocycle]

lemma inv : A.d (G.g b a) = -(G.g b a * A.d (G.g a b) * G.g b a) := by
  have h := law G b a b
  have u := A.d_mul (y := 1) A.homog_one
  simp [altSign] at u
  unfold theta at h
  simp only [G.g_diag, u, zero_mul, mul_assoc] at h
  have k := congrArg (fun x => x * G.g b a) h
  simp only [zero_mul, add_mul, mul_assoc, G.g_cocycle, G.g_diag, mul_one] at k
  rw [mul_assoc]
  exact eq_neg_of_add_eq_zero_left k.symm

lemma dt : A.d (theta G a b) = theta G a b * theta G a b := by
  unfold theta
  rw [A.d_mul (A.d_homog (G.g_homog a b)), A.d_d, inv G a b]
  simp [altSign, mul_assoc]

lemma dw : A.d (omega G a b) = -(omega G a b * omega G a b) := by
  unfold omega
  rw [A.d_mul (G.g_homog b a), A.d_d, inv G a b]
  simp [altSign, mul_assoc]

lemma halfzero {x : O.Carrier} (h : x = -x) : x = 0 := by
  calc
    x = O.smul O.inv2 (x + x) := by
      have k := O.mul_smul O.inv2 (1+1) x
      rw [mul_comm, O.two_mul_inv2, O.one_smul, O.add_smul, O.one_smul] at k
      exact k
    _ = 0 := by rw [add_eq_zero_iff_eq_neg.mpr h]; exact map_zero (S O O.inv2)

lemma sq {x : A.Carrier} (h : A.IsHomog 1 x) : T.tr (x*x) = 0 :=
  halfzero (T.tr_cyclic h h)

lemma conjTr {x : A.Carrier} {n : ℕ} (h : A.IsHomog n x) :
    T.tr (G.g a b * x * G.g b a) = T.tr x := by
  rw [T.tr_cyclic (A.homog_mul (G.g_homog a b) h) (G.g_homog b a)]
  simp [altSign, ← mul_assoc, G.g_cocycle, G.g_diag]

lemma plus : c11 T G a c = c11 T G a b + c11 T G b c := by
  unfold c11
  rw [law G a b c, T.tr_add, conjTr T G a b (ht G b c)]

lemma closed : O.d (c11 T G a b) = 0 := by
  unfold c11
  rw [← T.tr_d, dt, sq T (ht G a b)]

lemma pair : c22 T G a b c = T.tr (theta G a b * theta G a c) := by
  unfold c22
  rw [mul_sub, show ∀ x y, T.tr (x-y) = T.tr x - T.tr y from map_sub (L T),
    sq T (ht G a b), sub_zero]

def J (x : A.Carrier) := G.g a b * x * G.g b a

lemma jm (x y : A.Carrier) : J G a b (x*y) = J G a b x * J G a b y := by
  simp [J, mul_assoc, ← mul_assoc (G.g b a) (G.g a b), G.g_cocycle, G.g_diag]

lemma diff : J G a b (theta G b c) = theta G a c - theta G a b := by
  rw [law G a b c, add_sub_cancel_left]
  rfl

lemma other : c22 T G a b c = T.tr (omega G a b * theta G b c) := by
  unfold c22
  rw [← diff, J, ← mul_assoc, ← mul_assoc, theta]
  have h := A.homog_mul (A.d_homog (G.g_homog a b)) (ht G b c)
  rw [mul_assoc (A.d _) (G.g b a) (G.g a b), G.g_cocycle, G.g_diag, mul_one,
    T.tr_cyclic h (G.g_homog b a)]
  simp [altSign, omega, mul_assoc]

lemma subtr (x y : A.Carrier) : T.tr (x-y) = T.tr x - T.tr y := map_sub (L T) x y

lemma delta : cech2 O (c22 T G) a b c e = 0 := by
  unfold cech2
  simp only [pair]
  rw [← conjTr T G a b (A.homog_mul (ht G b c) (ht G b e))]
  change T.tr (J G a b _) - _ + _ - _ = _
  rw [jm, diff, diff, sub_mul, mul_sub, mul_sub, subtr, subtr, subtr,
    sq T (ht G a b), T.tr_cyclic (ht G a c) (ht G a b)]
  simp [altSign]
  abel

lemma rot {x y z : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 1 y)
    (hz : A.IsHomog 1 z) : T.tr (x*y*z) = T.tr (z*x*y) := by
  rw [T.tr_cyclic (A.homog_mul hx hy) hz]
  simp [altSign, mul_assoc]

lemma third (x : O.Carrier) : O.smul O.inv3 (x+x+x) = x := by
  have k := O.mul_smul O.inv3 (1+1+1) x
  rw [mul_comm, O.three_mul_inv3, O.one_smul, O.add_smul, O.add_smul, O.one_smul] at k
  exact k.symm

lemma cube {x y : A.Carrier} (hx : A.IsHomog 1 x) (hy : A.IsHomog 1 y) :
    T.tr (x*x*y - x*(y*y)) =
      O.smul O.inv3 (T.tr ((y-x)*(y-x)*(y-x))) -
      O.smul O.inv3 (T.tr (y*y*y)) + O.smul O.inv3 (T.tr (x*x*x)) := by
  let v := T.tr (x*x*y - x*(y*y))
  have k : T.tr ((y-x)*(y-x)*(y-x)) - T.tr (y*y*y) + T.tr (x*x*x) = v+v+v := by
    unfold v
    simp only [sub_mul, mul_sub, subtr, ← mul_assoc]
    rw [rot T hy hx hx, rot T hx hy hx, rot T hy hx hy, rot T hy hy hx]
    abel
  change v = S O O.inv3 _ - S O O.inv3 _ + S O O.inv3 _
  rw [← map_sub, ← map_add, k]
  exact (third v).symm

lemma deriv : O.d (c22 T G a b c) = cech1 O (c13 T G) a b c := by
  rw [pair, ← T.tr_d, A.d_mul (ht G a b), dt, dt]
  unfold cech1 c13
  rw [← conjTr T G a b (A.homog_mul (A.homog_mul (ht G b c) (ht G b c)) (ht G b c))]
  change _ = O.smul _ (T.tr (J G a b _)) - _ + _
  rw [jm, jm, diff]
  simpa [altSign, sub_eq_add_neg] using cube T (ht G a b) (ht G a c)

lemma dcube {x : A.Carrier} (h : A.IsHomog 1 x) (d : A.d x = x*x) :
    T.tr (A.d (x*x*x)) = 0 := by
  have z : T.tr (x*x*x*x) = 0 := by
    apply halfzero
    have q := T.tr_cyclic (A.homog_mul (A.homog_mul h h) h) h
    simpa [altSign, mul_assoc] using q
  rw [A.d_mul (A.homog_mul h h), A.d_mul h, d]
  simp [altSign, ← mul_assoc, z]

lemma dc : O.d (c13 T G a b) = 0 := by
  unfold c13
  rw [O.d_smul, ← T.tr_d, dcube T (ht G a b) (dt G a b)]
  exact map_zero (S O O.inv3)

lemma hs {n : ℕ} {x y : O.Carrier} (h : O.IsHomog n x) (k : O.IsHomog n y) :
    O.IsHomog n (x-y) := by
  rw [sub_eq_add_neg]
  exact O.homog_add h (O.homog_neg k)

lemma dsub (x y : O.Carrier) : O.d (x-y) = O.d x - O.d y := map_sub (D O) x y
lemma dneg (x : O.Carrier) : O.d (-x) = -O.d x := map_neg (D O) x
lemma ssub (r : O.R) (x y : O.Carrier) : O.smul r (x-y) = O.smul r x - O.smul r y :=
  map_sub (S O r) x y
lemma sneg (r : O.R) (x : O.Carrier) : O.smul r (-x) = -O.smul r x :=
  map_neg (S O r) x
lemma sz (r : O.R) : O.smul r 0 = 0 := map_zero (S O r)

lemma c2del : cech2 O (c2_22 T G) a b c e = 0 := by
  unfold cech2 c2_22
  rw [← ssub, ← O.smul_add, ← ssub]
  have k := delta T G a b c e
  unfold cech2 at k
  rw [plus T G a b c, plus T G b c e, add_mul, mul_add]
  rw [← sz O.inv2]
  congr 1
  have p := sub_eq_zero.mp k
  rw [← p]
  abel

lemma c2d : O.d (c2_22 T G a b c) = cech1 O (c2_13 T G) a b c := by
  unfold c2_22
  rw [O.d_smul, dsub, O.d_mul (show O.IsHomog 1 (c11 T G a b) from
    T.tr_homog (ht G a b)), closed, closed, deriv]
  simp [cech1, c2_13, altSign, sneg, ssub, O.smul_add]
  abel

def second : HodgeF2Cocycle4 I O where
  b22 := c2_22 T G
  b13 := c2_13 T G
  b22_homog a b c := by
    unfold c2_22
    rw [pair]
    exact O.smul_homog _ (hs (O.homog_mul (T.tr_homog (ht G a b))
      (T.tr_homog (ht G b c))) (T.tr_homog (A.homog_mul (ht G a b) (ht G a c))))
  b13_homog a b := by
    have h := ht G a b
    exact O.homog_neg (O.smul_homog _ (O.smul_homog _
      (T.tr_homog (A.homog_mul (A.homog_mul h h) h))))
  cech_b22 := c2del T G
  d_b22_eq := c2d T G
  d_b13_zero a b := by
    unfold c2_13
    rw [dneg, O.d_smul, dc, sz, neg_zero]

lemma dd1 (f : I → I → O.Carrier) : cech2 O (cech1 O f) a b c e = 0 := by
  unfold cech2 cech1
  abel

lemma dd2 (f : I → I → I → O.Carrier) (i : I) :
    cech3 O (cech2 O f) a b c e i = 0 := by
  unfold cech3 cech2
  abel

lemma dd3 (f : I → I → I → I → O.Carrier) (i j : I) :
    cech4 O (cech3 O f) a b c e i j = 0 := by
  unfold cech4 cech3
  abel

variable (P : HasPoincareLemma O) (B : HodgeF2Cocycle4 I O)

include P in
lemma liftCone : Nonempty (DeligneCone4Cocycle2 B) := by
  have p (a b : I) := P 2 (-B.b13 a b) (O.homog_neg (B.b13_homog a b))
    (by rw [dneg, B.d_b13_zero, neg_zero])
  choose f hf df using p
  have q (a b c : I) := P 1 (B.b22 a b c + cech1 O f a b c)
    (O.homog_add (B.b22_homog a b c) (O.homog_add (hs (hf b c) (hf a c)) (hf a b)))
    (by simp only [O.d_add, B.d_b22_eq, cech1, dsub, df]; abel)
  choose g hg dg using q
  have r (a b c e : I) := P 0 (cech2 O g a b c e)
    (hs (O.homog_add (hs (hg b c e) (hg a c e)) (hg a b e)) (hg a b c))
    (by
      have u := B.cech_b22 a b c e
      have v := dd1 a b c e f
      unfold cech2 at u v ⊢
      simp only [O.d_add, dsub, dg]
      rw [← sub_eq_zero.mp u, ← sub_eq_zero.mp v]
      abel)
  choose h hh dh using r
  refine ⟨{
    z40 := cech3 O h
    a30 := h
    a21 := g
    a12 := f
    z40_homog := ?_
    a30_homog := hh
    a21_homog := hg
    a12_homog := hf
    z40_const := ?_
    cech_z40 := fun a b c e i j => dd3 a b c e h i j
    cech_a30 := fun _ _ _ _ _ => rfl
    cech_a21 := fun a b c e => (dh a b c e).symm
    d_a21 := dg
    d_a12 := df }⟩
  · intro a b c e i
    exact O.homog_add (hs (O.homog_add (hs (hh b c e i) (hh a c e i))
      (hh a b e i)) (hh a b c i)) (hh a b c e)
  · intro a b c e i
    simp only [cech3, O.d_add, dsub, dh]
    exact dd2 a b c e g i

lemma independent (U V : DeligneCone4Cocycle2 B) :
    Deligne4Cohomologous2 (coneToDeligne2 U) (coneToDeligne2 V) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨U.a30, fun _ _ _ => 0, fun _ _ => 0, ?_⟩
    simp [IsEmpty.forall_iff]
  | inr h =>
    obtain ⟨i⟩ := h
    refine ⟨fun a b c e => V.z40 i a b c e - U.z40 i a b c e,
      fun a b c => V.a30 i a b c - U.a30 i a b c,
      fun a b => U.a21 i a b - V.a21 i a b,
      fun a b c e => hs (V.z40_homog i a b c e) (U.z40_homog i a b c e),
      ?_, fun a b c => hs (V.a30_homog i a b c) (U.a30_homog i a b c),
      fun a b => hs (U.a21_homog i a b) (V.a21_homog i a b), ?_, ?_, ?_⟩
    · intros
      rw [dsub, V.z40_const, U.z40_const, sub_zero]
    · intro a b c e j
      have u := U.cech_z40 i a b c e j
      have v := V.cech_z40 i a b c e j
      unfold cech4 at u v
      simp only [coneToDeligne2, cech3]
      rw [← sub_eq_zero.mp u, ← sub_eq_zero.mp v]
      abel
    · intro a b c e
      simp only [coneToDeligne2, ← U.cech_a30, ← V.cech_a30, cech3, cech2]
      abel
    · intro a b c
      simp only [coneToDeligne2, dsub, ← U.cech_a21, ← V.cech_a21, cech2, cech1]
      abel

end OMA.Aux_mo_449692

open OMA.S_mo_449692 OMA.Aux_mo_449692

theorem OMA.solution : type_of% @OMA.S_mo_449692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I A O T G a b c
    exact ⟨dt G a b, dw G a b, law G a b c,
      T.tr_cyclic (G.g_homog b a) (A.d_homog (G.g_homog a b))⟩
  · intro I A O T G a b c
    let := O.instRing
    refine ⟨?_, closed T G a b⟩
    unfold cech1
    rw [plus T G a b c]
    abel
  · intro I A O T G a b c e
    exact ⟨pair T G a b c, other T G a b c, delta T G a b c e,
      deriv T G a b c, dc T G a b⟩
  · intro I A O T G
    exact ⟨second T G, rfl, rfl⟩
  · rintro I O U V ⟨w, f, g, _, hw, dw', hf, hg, _, u, v, t, _⟩
    exact ⟨w, f, g, hw, dw', hf, hg, u, v, t⟩
  · intro I O P B
    exact liftCone P B
  · intro I O _ B U V
    exact independent B U V
