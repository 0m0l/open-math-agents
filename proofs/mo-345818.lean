import OMAStatements.S_mo_345818
import Mathlib
-- Credit: @pankajarm

namespace OMA.P345818
open OMA.S_mo_345818

theorem cr_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

instance crInst (R : CRing) : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by show R.add a R.zero = a; rw [R.add_comm, R.zero_add]
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by show R.mul a R.one = a; rw [R.mul_comm, R.one_mul]
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
  zero_mul := fun a => by show R.mul R.zero a = R.zero; rw [R.mul_comm]; exact cr_mul_zero R a
  mul_zero := cr_mul_zero R
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

@[simp] theorem eadd (R : CRing) (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] theorem emul (R : CRing) (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] theorem eneg (R : CRing) (a : R.Carrier) : R.neg a = -a := rfl
@[simp] theorem ezero (R : CRing) : R.zero = 0 := rfl
@[simp] theorem eone (R : CRing) : R.one = 1 := rfl
@[simp] theorem erpow (R : CRing) (a : R.Carrier) (n : Nat) : rpow R a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => show rpow R a n * a = _; rw [ih, pow_succ]
@[simp] theorem enat (R : CRing) (n : Nat) (a : R.Carrier) : natSmul R n a = n • a := by
  induction n with
  | zero => rfl
  | succ n ih => show natSmul R n a + a = _; rw [ih, succ_nsmul]
@[simp] theorem eint (R : CRing) (z : Int) (a : R.Carrier) : intSmul R z a = z • a := by
  cases z with
  | ofNat n => show natSmul R n a = _; rw [enat]; simp
  | negSucc n => show -(natSmul R (n+1) a) = _; rw [enat, negSucc_zsmul]
@[simp] theorem efin (R : CRing) (n : Nat) (f : Fin n → R.Carrier) : finSum R n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum R n _ + _ = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

section TG
variable {D : Nat} (A : TruncGradedRing D)

def projHom (i : Nat) : A.ring.Carrier →+ A.ring.Carrier :=
  AddMonoidHom.mk' (A.proj i) (fun a b => A.proj_add i a b)

theorem pz (i : Nat) : A.proj i 0 = 0 := A.proj_zero i
theorem padd (i : Nat) (a b : A.ring.Carrier) : A.proj i (a + b) = A.proj i a + A.proj i b :=
  A.proj_add i a b
theorem pneg (i : Nat) (a : A.ring.Carrier) : A.proj i (-a) = -A.proj i a := A.proj_neg i a
theorem psum (i : Nat) {ι : Type} (s : Finset ι) (f : ι → A.ring.Carrier) :
    A.proj i (∑ j ∈ s, f j) = ∑ j ∈ s, A.proj i (f j) :=
  map_sum (projHom A i) f s
theorem pzsmul (i : Nat) (z : Int) (a : A.ring.Carrier) : A.proj i (z • a) = z • A.proj i a :=
  map_zsmul (projHom A i) z a
theorem pmul (i : Nat) (a b : A.ring.Carrier) (hi : i ≤ D) :
    A.proj i (a * b) = ∑ j ∈ Finset.range (i + 1), A.proj j a * A.proj (i - j) b := by
  have := A.proj_mul i a b hi
  simp only [emul, efin] at this
  rw [this, Fin.sum_univ_eq_sum_range (fun j => A.proj j a * A.proj (i - j) b)]
theorem pp (i j : Nat) (a : A.ring.Carrier) :
    A.proj i (A.proj j a) = if i = j then A.proj i a else 0 := A.proj_proj i j a
theorem p10 : A.proj 0 1 = 1 := A.proj_one_zero
theorem p1pos (i : Nat) (hi : 0 < i) : A.proj i 1 = 0 := A.proj_one_pos i hi

def bb (c : A.ring.Carrier) (n : Nat) : A.ring.Carrier := A.proj n (chernInvComp A c n)

theorem bb0 (c : A.ring.Carrier) : bb A c 0 = 1 := by
  rw [bb, chernInvComp]; exact p10 A

theorem comp_succ (c : A.ring.Carrier) (m : Nat) :
    chernInvComp A c (m + 1) =
      -(∑ j ∈ Finset.range (m + 1), A.proj (j + 1) c * chernInvComp A c (m - j)) := by
  rw [chernInvComp, eneg, efin]
  simp only [emul]
  rw [ Fin.sum_univ_eq_sum_range (fun j => A.proj (j + 1) c * chernInvComp A c (m - j))]

theorem bb_succ (c : A.ring.Carrier) (m : Nat) (hm : m + 1 ≤ D) :
    bb A c (m + 1) = -(∑ j ∈ Finset.range (m + 1), A.proj (j + 1) c * bb A c (m - j)) := by
  unfold bb
  rw [comp_succ, pneg, psum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [pmul A _ _ _ hm, Finset.sum_eq_single (j + 1)]
  · rw [pp, if_pos rfl]
    congr 2; omega
  · intro l _ hl; rw [pp, if_neg hl, zero_mul]
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

theorem inv_proj (c : A.ring.Carrier) (i : Nat) (hi : i ≤ D) :
    A.proj i (chernInv A c) = bb A c i := by
  show A.proj i (finSum A.ring (D+1) _) = _
  rw [efin, Fin.sum_univ_eq_sum_range (fun l => A.proj l (chernInvComp A c l)), psum,
    Finset.sum_eq_single i]
  · rw [pp, if_pos rfl]; rfl
  · intro l _ hl; rw [pp, if_neg (Ne.symm hl)]
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

theorem mul_inv (c : A.ring.Carrier) (hc : A.proj 0 c = 1) : c * chernInv A c = 1 := by
  apply A.ext_proj
  intro m hm
  show A.proj m (c * chernInv A c) = A.proj m 1
  rw [pmul A _ _ _ hm]
  have hs : ∀ j ∈ Finset.range (m + 1), A.proj j c * A.proj (m - j) (chernInv A c) =
      A.proj j c * bb A c (m - j) := by
    intro j hj; rw [inv_proj A c _ (by omega)]
  rw [Finset.sum_congr rfl hs]
  cases m with
  | zero => simp [hc, bb0, p10]
  | succ m =>
    rw [Finset.sum_range_succ', p1pos A _ (Nat.succ_pos m), hc, Nat.sub_zero, one_mul, bb_succ A c m hm]
    have : ∀ j ∈ Finset.range (m + 1), A.proj (j + 1) c * bb A c (m + 1 - (j + 1)) =
        A.proj (j + 1) c * bb A c (m - j) := by
      intro j _; congr 2; omega
    rw [Finset.sum_congr rfl this]; ring

theorem inv_unique (c b : A.ring.Carrier) (hc : A.proj 0 c = 1) (hb : c * b = 1) :
    b = chernInv A c := by
  have h := mul_inv A c hc
  calc b = b * (c * chernInv A c) := by rw [h, mul_one]
    _ = (c * b) * chernInv A c := by ring
    _ = chernInv A c := by rw [hb, one_mul]

theorem bb_low (c : A.ring.Carrier) (k : Nat) (hk : k ≤ D)
    (hz : ∀ i, 1 ≤ i → i < k → A.proj i c = 0) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ k) :
    bb A c n = -A.proj n c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [bb_succ A c m (by omega), Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [bb0]
  · intro j hj; rw [Finset.mem_range] at hj; rw [hz (j+1) (by omega) (by omega), zero_mul]

theorem proj0_mul (a b : A.ring.Carrier) : A.proj 0 (a * b) = A.proj 0 a * A.proj 0 b := by
  rw [pmul A 0 a b (Nat.zero_le _)]; simp

theorem proj1_mul (hD : 1 ≤ D) (a b : A.ring.Carrier) :
    A.proj 1 (a * b) = A.proj 0 a * A.proj 1 b + A.proj 1 a * A.proj 0 b := by
  rw [pmul A 1 a b hD]; simp [Finset.sum_range_succ]

theorem proj2_mul (hD : 2 ≤ D) (a b : A.ring.Carrier) :
    A.proj 2 (a * b) = A.proj 0 a * A.proj 2 b + A.proj 1 a * A.proj 1 b +
      A.proj 2 a * A.proj 0 b := by
  rw [pmul A 2 a b hD]; simp [Finset.sum_range_succ]

theorem proj0_inv (x : A.ring.Carrier) : A.proj 0 (chernInv A x) = 1 := by
  rw [inv_proj A x 0 (Nat.zero_le _), bb0]

theorem proj1_inv (hD : 1 ≤ D) (x : A.ring.Carrier) :
    A.proj 1 (chernInv A x) = -A.proj 1 x := by
  rw [inv_proj A x 1 hD, bb_succ A x 0 hD]; simp [bb0]

theorem proj2_inv (hD : 2 ≤ D) (x : A.ring.Carrier) :
    A.proj 2 (chernInv A x) = -(A.proj 1 x * (-A.proj 1 x) + A.proj 2 x) := by
  rw [inv_proj A x 2 hD, bb_succ A x 1 hD]
  have h1 : bb A x 1 = -A.proj 1 x := by rw [bb_succ A x 0 (by omega)]; simp [bb0]
  simp [Finset.sum_range_succ, bb0, h1]

theorem twist_eq (h : A.ring.Carrier) (d : Nat) : twistChern A h d = 1 - (d : Int) • h := by
  show A.ring.add A.ring.one (A.ring.neg (intSmul A.ring (Int.ofNat d) h)) = _
  simp [sub_eq_add_neg]

theorem proj_twist (h : A.ring.Carrier) (hh : IsDegOne A h) (d : Nat) (i : Nat) :
    A.proj i (twistChern A h d) =
      (if i = 0 then 1 else 0) - (if i = 1 then (d : Int) • A.proj 1 h else 0) := by
  rw [twist_eq, sub_eq_add_neg, padd, pneg, pzsmul]
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · rw [p10, hh 0 (by omega)]; simp
    · rw [p1pos A 1 (by omega)]; simp
  · rw [p1pos A i (by omega), hh i (by omega)]
    simp [show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem proj0_sumTwist (h : A.ring.Carrier) (hh : IsDegOne A h) (ds : List Nat) :
    A.proj 0 (sumTwistChern A h ds) = 1 := by
  induction ds with
  | nil => exact p10 A
  | cons d ds ih =>
    show A.proj 0 (twistChern A h d * sumTwistChern A h ds) = 1
    rw [proj0_mul, ih, proj_twist A h hh]; simp

theorem proj0_res (h : A.ring.Carrier) (hh : IsDegOne A h) (L : List (List Nat)) :
    A.proj 0 (resChern A h L) = 1 := by
  cases L with
  | nil => exact p10 A
  | cons ds rest =>
    show A.proj 0 (sumTwistChern A h ds * chernInv A (resChern A h rest)) = 1
    rw [proj0_mul, proj0_sumTwist A h hh, proj0_inv]; simp

theorem inv_one : chernInv A 1 = 1 :=
  (inv_unique A 1 1 (p10 A) (mul_one 1)).symm

theorem resM_eq (h : A.ring.Carrier) (L : List (List Nat)) :
    resChern A h ([] :: L) = chernInv A (resChern A h L) := by
  show A.ring.mul A.ring.one _ = _; exact A.ring.one_mul _

theorem sumTwist_zeros (h : A.ring.Carrier) (n : Nat) (L : List Nat) :
    sumTwistChern A h (List.replicate n 0 ++ L) = sumTwistChern A h L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show twistChern A h 0 * sumTwistChern A h (List.replicate n 0 ++ L) = _
    rw [ih, twist_eq]; simp

end TG

theorem dom_cancel (R : CRing) (hdom : IsDomain R) (a b c : R.Carrier) (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  have h2 : R.mul a (b - c) = R.zero := by simp [mul_sub, h]
  rcases hdom.2 _ _ h2 with h3 | h3
  · exact absurd h3 ha
  · exact sub_eq_zero.mp h3

theorem tf_dsum (R : CRing) (M N : RMod R) (hM : IsTorsionFree R M) (hN : IsTorsionFree R N) :
    IsTorsionFree R (directSum R M N) := by
  intro r m hr hm
  have h1 : M.smul r m.1 = M.zero := congrArg Prod.fst hm
  have h2 : N.smul r m.2 = N.zero := congrArg Prod.snd hm
  exact Prod.ext (hM r m.1 hr h1) (hN r m.2 hr h2)

theorem tf_free (R : CRing) (hdom : IsDomain R) (n : Nat) : IsTorsionFree R (freeMod R n) := by
  intro r m hr hm
  funext i
  have h1 : R.mul r (m i) = R.zero := congrFun hm i
  rcases hdom.2 _ _ h1 with h | h
  · exact absurd h hr
  · exact h

theorem tf_ker (R : CRing) {M N : RMod R} (f : RModHom R M N) (hM : IsTorsionFree R M) :
    IsTorsionFree R (kerMod R f) := by
  intro r m hr hm
  exact Subtype.ext (hM r m.1 hr (congrArg Subtype.val hm))

theorem tf_euler {N : Nat} (X : ProjCoordRing N) (d : Nat) :
    IsTorsionFree X.ring (eulerQuotMod X d) := by
  intro r q hr
  refine Quotient.inductionOn (motive := fun q : Quotient (eulerSetoid X d) =>
    (eulerQuotMod X d).smul r q = (eulerQuotMod X d).zero → q = (eulerQuotMod X d).zero) q ?_
  intro v hv
  have hv2 : Quotient.mk (eulerSetoid X d) (fun i => X.ring.mul r (v i)) =
      Quotient.mk (eulerSetoid X d) (fun _ => X.ring.zero) := hv
  have hv3 : eulerRel X d (fun i => X.ring.mul r (v i)) (fun _ => X.ring.zero) :=
    Quotient.exact hv2
  apply Quotient.sound
  intro i j
  have := hv3 i j
  simp only [eadd, eneg, ezero, emul, erpow, neg_zero, add_zero] at this ⊢
  apply dom_cancel X.ring X.isDomain r _ _ hr
  linear_combination this

theorem tf_list {N : Nat} (X : ProjCoordRing N) (ds : List Nat) :
    IsTorsionFree X.ring (listDirectSum X.ring (ds.map (eulerQuotMod X))) := by
  induction ds with
  | nil => exact tf_free X.ring X.isDomain 0
  | cons d ds ih => exact tf_dsum _ _ _ (tf_euler X d) ih

theorem part3 : ∀ (D : Nat) (A : TruncGradedRing D) (c : A.ring.Carrier),
      A.proj 0 c = A.ring.one →
      (A.ring.mul c (chernInv A c) = A.ring.one ∧
       ∀ b, A.ring.mul c b = A.ring.one → b = chernInv A c) ∧
      (∀ k, 1 ≤ k → k ≤ D →
        (∀ i, 1 ≤ i → i < k → A.proj i c = A.ring.zero) →
        (∀ i, 1 ≤ i → i < k → A.proj i (chernInv A c) = A.ring.zero) ∧
        A.proj k (chernInv A c) = A.ring.neg (A.proj k c)) := by
  intro D A c hc
  simp only [emul, eone, ezero, eneg] at *
  refine ⟨⟨mul_inv A c hc, fun b hb => inv_unique A c b hc hb⟩, ?_⟩
  intro k hk1 hkD hz
  refine ⟨fun i hi1 hik => ?_, ?_⟩
  · rw [inv_proj A c i (by omega), bb_low A c k hkD hz i hi1 hik.le, hz i hi1 hik, neg_zero]
  · rw [inv_proj A c k hkD, bb_low A c k hkD hz k hk1 le_rfl]

theorem part2 : ∀ (N D : Nat) (X : ProjCoordRing N) (A : TruncGradedRing D) (h : A.ring.Carrier)
      (I : RMod X.ring) (ds : List Nat) (rest : List (List Nat))
      (pi : RModHom X.ring (freeMod X.ring ds.length) I)
      (k : Nat) (n : Int) (z : A.ring.Carrier),
      IsDegOne A h →
      1 ≤ k → k ≤ D →
      (∀ i, 1 ≤ i → i < k → A.proj i (resChern A h (ds :: rest)) = A.ring.zero) →
      A.proj k (resChern A h (ds :: rest)) = intSmul A.ring n z →
      ∃ (M : RMod X.ring) (resM : List (List Nat)),
        IsTorsionFree X.ring M ∧
        M = directSum X.ring (kerMod X.ring pi) (listDirectSum X.ring (ds.map (eulerQuotMod X))) ∧
        A.ring.mul (resChern A h resM) (resChern A h (ds :: rest)) = A.ring.one ∧
        (∀ i, 1 ≤ i → i < k → A.proj i (resChern A h resM) = A.ring.zero) ∧
        A.proj k (resChern A h resM) = intSmul A.ring (-n) z := by
  intro N D X A h I ds rest pi k n z hh hk1 hkD hz hk
  have hc := proj0_res A h hh (ds :: rest)
  obtain ⟨⟨hmul, -⟩, hlow⟩ := part3 D A (resChern A h (ds :: rest)) hc
  obtain ⟨hl1, hl2⟩ := hlow k hk1 hkD hz
  refine ⟨_, [] :: ds :: rest,
    tf_dsum _ _ _ (tf_ker _ pi (tf_free X.ring X.isDomain _)) (tf_list X ds), rfl, ?_, ?_, ?_⟩
  · rw [resM_eq]; simp only [emul, eone] at *; rw [mul_comm]; exact hmul
  · intro i hi1 hik; rw [resM_eq]; exact hl1 i hi1 hik
  · rw [resM_eq, hl2, hk]; simp

theorem chern1 (N d D : Nat) (A : TruncGradedRing D) (h : A.ring.Carrier) (hh : IsDegOne A h) :
    A.ring.mul (resChern A h (eulerRes N d)) (twistChern A h d) = A.ring.one := by
  have e1 : resChern A h (eulerRes N d) = sumTwistChern A h (List.replicate (N+1) 0) *
      chernInv A (twistChern A h d * 1 * chernInv A 1) := rfl
  have e2 : sumTwistChern A h (List.replicate (N+1) 0) = 1 := by
    have := sumTwist_zeros A h (N+1) []; rw [List.append_nil] at this; exact this
  rw [emul, eone, e1, e2, inv_one, mul_one, mul_one, one_mul, mul_comm]
  apply mul_inv
  rw [proj_twist A h hh]; simp

theorem part4abs (D : Nat) (A : TruncGradedRing D) (h : A.ring.Carrier) (hh : IsDegOne A h)
    (hD : 2 ≤ D) (n : Nat) :
    A.proj 1 (resChern A h [[1,1],[2]]) = 0 ∧
    A.proj 2 (resChern A h [[1,1],[2]]) = A.proj 1 h * A.proj 1 h ∧
    A.proj 1 (resChern A h [2 :: List.replicate n 0, [1,1]]) = 0 ∧
    A.proj 2 (resChern A h [2 :: List.replicate n 0, [1,1]]) = -(A.proj 1 h * A.proj 1 h) := by
  have r1 : resChern A h [[1,1],[2]] = (twistChern A h 1 * (twistChern A h 1 * 1)) *
      chernInv A (twistChern A h 2 * 1 * chernInv A 1) := rfl
  have r2 : resChern A h [2 :: List.replicate n 0, [1,1]] =
      (twistChern A h 2 * sumTwistChern A h (List.replicate n 0)) *
      chernInv A ((twistChern A h 1 * (twistChern A h 1 * 1)) * chernInv A 1) := rfl
  have e2 : sumTwistChern A h (List.replicate n 0) = 1 := by
    have := sumTwist_zeros A h n []; rw [List.append_nil] at this; exact this
  rw [r1, r2, e2, inv_one]
  simp only [mul_one]
  have hD1 : 1 ≤ D := by omega
  simp only [proj1_mul A hD1, proj2_mul A hD, proj0_mul, proj1_inv A hD1, proj2_inv A hD,
    proj0_inv, proj_twist A h hh]
  simp [zsmul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem part4 : ∀ (N : Nat), 2 ≤ N →
      let A := projSpaceChowRing N
      let h := hyperplaneClass N
      let resI : List (List Nat) := [[1, 1], [2]]
      let resM : List (List Nat) :=
        directSumRes [[2]] (listDirectSumRes [eulerRes N 1, eulerRes N 1])
      let h2 := A.ring.mul h h
      A.proj 1 (resChern A h resI) = A.ring.zero ∧
      A.proj 2 (resChern A h resI) = h2 ∧
      A.proj 1 (resChern A h resM) = A.ring.zero ∧
      A.proj 2 (resChern A h resM) = A.ring.neg h2 := by
  intro N hN A h resI resM h2
  have hh : IsDegOne A h := by
    intro i hi
    funext m
    show (if m.1 = i then (if m.1 = 1 then (1 : Int) else 0) else 0) = 0
    split_ifs <;> first | rfl | omega
  have he : A.proj 1 h = h := by
    funext m
    show (if m.1 = 1 then (if m.1 = 1 then (1 : Int) else 0) else 0) = (if m.1 = 1 then 1 else 0)
    split_ifs <;> rfl
  have hM : resM = [2 :: List.replicate (N + 1 + (N + 1)) 0, [1,1]] := by
    rw [← List.replicate_append_replicate]; rfl
  obtain ⟨a1, a2, a3, a4⟩ := part4abs N A h hh hN (N + 1 + (N + 1))
  rw [he] at a2 a4
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [hM]; exact a3
  · rw [hM]; exact a4


section Iso
variable {N : Nat} (X : ProjCoordRing N) (d : Nat) (j : Fin (N+1)) (hj : X.coord j ≠ X.ring.zero)

def qmk (v : Fin (N+1) → X.ring.Carrier) : (eulerQuotMod X d).Carrier :=
  Quotient.mk (eulerSetoid X d) v

theorem qmk_surj (q : (eulerQuotMod X d).Carrier) : ∃ v, qmk X d v = q :=
  Quotient.exists_rep (s := eulerSetoid X d) q

theorem qmk_eq (v w : Fin (N+1) → X.ring.Carrier) :
    qmk X d v = qmk X d w ↔ eulerRel X d v w := Quotient.eq (r := eulerSetoid X d)

theorem qmk_add (v w : Fin (N+1) → X.ring.Carrier) :
    (eulerQuotMod X d).add (qmk X d v) (qmk X d w) = qmk X d (fun i => v i + w i) := rfl

theorem qmk_smul (c : X.ring.Carrier) (v : Fin (N+1) → X.ring.Carrier) :
    (eulerQuotMod X d).smul c (qmk X d v) = qmk X d (fun i => c * v i) := rfl

def gv (v : Fin (N+1) → X.ring.Carrier) (i : Fin (N+1)) : X.ring.Carrier :=
  v i * X.coord j ^ d - v j * X.coord i ^ d

theorem gv_resp (v w : Fin (N+1) → X.ring.Carrier) (h : eulerRel X d v w) (i : Fin (N+1)) :
    gv X d j v i = gv X d j w i := by
  have := h i j
  simp only [eadd, eneg, emul, erpow] at this
  unfold gv; linear_combination this

def gq (q : (eulerQuotMod X d).Carrier) (i : Fin (N+1)) : X.ring.Carrier :=
  Quotient.lift (s := eulerSetoid X d) (fun v => gv X d j v i)
    (fun v w h => gv_resp X d j v w h i) q

theorem gq_mk (v : Fin (N+1) → X.ring.Carrier) (i : Fin (N+1)) :
    gq X d j (qmk X d v) i = gv X d j v i := rfl

theorem gq_add (a b : (eulerQuotMod X d).Carrier) (i : Fin (N+1)) :
    gq X d j ((eulerQuotMod X d).add a b) i = gq X d j a i + gq X d j b i := by
  obtain ⟨v, rfl⟩ := qmk_surj X d a
  obtain ⟨w, rfl⟩ := qmk_surj X d b
  rw [qmk_add, gq_mk, gq_mk, gq_mk]; unfold gv; ring

theorem gq_smul (c : X.ring.Carrier) (a : (eulerQuotMod X d).Carrier) (i : Fin (N+1)) :
    gq X d j ((eulerQuotMod X d).smul c a) i = c * gq X d j a i := by
  obtain ⟨v, rfl⟩ := qmk_surj X d a
  rw [qmk_smul, gq_mk, gq_mk]; unfold gv; ring

def lmk (a : X.ring.Carrier) (n : Nat) : (locRing X.ring X.isDomain (X.coord j) hj).Carrier :=
  Quotient.mk (locRingSetoid X.ring X.isDomain (X.coord j) hj) (a, n)

theorem lmk_surj (x : (locRing X.ring X.isDomain (X.coord j) hj).Carrier) :
    ∃ a n, lmk X j hj a n = x := by
  obtain ⟨⟨a, n⟩, h⟩ := Quotient.exists_rep (s := locRingSetoid X.ring X.isDomain (X.coord j) hj) x
  exact ⟨a, n, h⟩

theorem lmk_eq (a b : X.ring.Carrier) (n m : Nat) (h : a * X.coord j ^ m = b * X.coord j ^ n) :
    lmk X j hj a n = lmk X j hj b m := by
  apply Quotient.sound
  show X.ring.mul a (rpow X.ring (X.coord j) m) = X.ring.mul b (rpow X.ring (X.coord j) n)
  simpa using h

theorem lmk_add (a b : X.ring.Carrier) (n m : Nat) :
    (locRing X.ring X.isDomain (X.coord j) hj).add (lmk X j hj a n) (lmk X j hj b m) =
      lmk X j hj (a * X.coord j ^ m + b * X.coord j ^ n) (n + m) := by
  show lmk X j hj (X.ring.add (X.ring.mul a (rpow X.ring (X.coord j) m))
    (X.ring.mul b (rpow X.ring (X.coord j) n))) (n + m) = _
  simp

theorem lmk_mul (a b : X.ring.Carrier) (n m : Nat) :
    (locRing X.ring X.isDomain (X.coord j) hj).mul (lmk X j hj a n) (lmk X j hj b m) =
      lmk X j hj (a * b) (n + m) := rfl

abbrev LMod := locMod X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (tf_euler X d)

def lmm (q : (eulerQuotMod X d).Carrier) (n : Nat) : (LMod X d j hj).Carrier :=
  Quotient.mk (locModSetoid X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (tf_euler X d)) (q, n)

theorem lmm_surj (x : (LMod X d j hj).Carrier) : ∃ q n, lmm X d j hj q n = x := by
  obtain ⟨⟨a, n⟩, h⟩ := Quotient.exists_rep
    (s := locModSetoid X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (tf_euler X d)) x
  exact ⟨a, n, h⟩

theorem lmm_eq (q q' : (eulerQuotMod X d).Carrier) (n n' : Nat) :
    lmm X d j hj q n = lmm X d j hj q' n' ↔
      (eulerQuotMod X d).smul (rpow X.ring (X.coord j) n') q =
        (eulerQuotMod X d).smul (rpow X.ring (X.coord j) n) q' :=
  Quotient.eq (r := locModSetoid X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (tf_euler X d))

theorem lmm_add (q q' : (eulerQuotMod X d).Carrier) (n n' : Nat) :
    (LMod X d j hj).add (lmm X d j hj q n) (lmm X d j hj q' n') =
      lmm X d j hj ((eulerQuotMod X d).add
        ((eulerQuotMod X d).smul (rpow X.ring (X.coord j) n') q)
        ((eulerQuotMod X d).smul (rpow X.ring (X.coord j) n) q')) (n + n') := rfl

theorem lmm_smul (r : X.ring.Carrier) (m : Nat) (q : (eulerQuotMod X d).Carrier) (n : Nat) :
    (LMod X d j hj).smul (lmk X j hj r m) (lmm X d j hj q n) =
      lmm X d j hj ((eulerQuotMod X d).smul r q) (m + n) := rfl

def phi0 (p : (eulerQuotMod X d).Carrier × Nat) (l : Fin N) :
    (locRing X.ring X.isDomain (X.coord j) hj).Carrier :=
  lmk X j hj (gq X d j p.1 (j.succAbove l)) (p.2 + d)

theorem phi0_resp (p p' : (eulerQuotMod X d).Carrier × Nat)
    (h : (eulerQuotMod X d).smul (rpow X.ring (X.coord j) p'.2) p.1 =
        (eulerQuotMod X d).smul (rpow X.ring (X.coord j) p.2) p'.1) :
    phi0 X d j hj p = phi0 X d j hj p' := by
  funext l
  have h2 := congrArg (fun q => gq X d j q (j.succAbove l)) h
  simp only [gq_smul, erpow] at h2
  apply lmk_eq
  rw [pow_add, pow_add]
  linear_combination (X.coord j ^ d) * h2

def phi (x : (LMod X d j hj).Carrier) : Fin N → (locRing X.ring X.isDomain (X.coord j) hj).Carrier :=
  Quotient.lift (s := locModSetoid X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) (tf_euler X d))
    (phi0 X d j hj) (fun p p' h => phi0_resp X d j hj p p' h) x

theorem phi_mk (q : (eulerQuotMod X d).Carrier) (n : Nat) :
    phi X d j hj (lmm X d j hj q n) = fun l => lmk X j hj (gq X d j q (j.succAbove l)) (n + d) := rfl

theorem fadd_apply (R : CRing) (n : Nat) (u w : Fin n → R.Carrier) (l : Fin n) :
    (freeMod R n).add u w l = R.add (u l) (w l) := rfl

theorem fsmul_apply (R : CRing) (n : Nat) (c : R.Carrier) (u : Fin n → R.Carrier) (l : Fin n) :
    (freeMod R n).smul c u l = R.mul c (u l) := rfl

def phiHom : RModHom (locRing X.ring X.isDomain (X.coord j) hj) (LMod X d j hj)
    (freeMod (locRing X.ring X.isDomain (X.coord j) hj) N) where
  toFun := phi X d j hj
  map_add := by
    intro a b
    obtain ⟨q, n, rfl⟩ := lmm_surj X d j hj a
    obtain ⟨q', n', rfl⟩ := lmm_surj X d j hj b
    rw [lmm_add, phi_mk, phi_mk, phi_mk]
    funext l
    rw [fadd_apply]
    rw [lmk_add]
    apply lmk_eq
    simp only [gq_add, gq_smul, erpow]
    ring
  map_smul := by
    intro c a
    obtain ⟨r, m, rfl⟩ := lmk_surj X j hj c
    obtain ⟨q, n, rfl⟩ := lmm_surj X d j hj a
    rw [lmm_smul, phi_mk, phi_mk]
    funext l
    rw [fsmul_apply]
    rw [lmk_mul]
    apply lmk_eq
    simp only [gq_smul]
    ring

end Iso

theorem dom_pow_ne (R : CRing) (hdom : IsDomain R) (a : R.Carrier) (ha : a ≠ 0) (n : Nat) :
    a ^ n ≠ 0 := by
  induction n with
  | zero => exact hdom.1
  | succ n ih =>
    intro h
    rcases hdom.2 (a ^ n) a (by rw [pow_succ] at h; exact h) with h1 | h1
    · exact ih h1
    · exact ha h1

section Iso2
variable {N : Nat} (X : ProjCoordRing N) (d : Nat) (j : Fin (N+1)) (hj : X.coord j ≠ X.ring.zero)

theorem lmk_exact (a b : X.ring.Carrier) (n m : Nat) (h : lmk X j hj a n = lmk X j hj b m) :
    a * X.coord j ^ m = b * X.coord j ^ n := by
  have h2 := Quotient.exact (s := locRingSetoid X.ring X.isDomain (X.coord j) hj) h
  have h3 : X.ring.mul a (rpow X.ring (X.coord j) m) = X.ring.mul b (rpow X.ring (X.coord j) n) := h2
  simpa using h3

theorem phi_inj : Function.Injective (phi X d j hj) := by
  intro a b hab
  obtain ⟨q, n, rfl⟩ := lmm_surj X d j hj a
  obtain ⟨q', n', rfl⟩ := lmm_surj X d j hj b
  obtain ⟨v, rfl⟩ := qmk_surj X d q
  obtain ⟨v', rfl⟩ := qmk_surj X d q'
  rw [phi_mk, phi_mk] at hab
  rw [lmm_eq, qmk_smul, qmk_smul, qmk_eq]
  have hsd : X.coord j ^ d ≠ 0 := dom_pow_ne X.ring X.isDomain _ hj d
  have hkey : ∀ i, (X.coord j ^ n' * v i - X.coord j ^ n * v' i) * X.coord j ^ d =
      (X.coord j ^ n' * v j - X.coord j ^ n * v' j) * X.coord i ^ d := by
    intro i
    by_cases hij : i = j
    · subst hij; ring
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
      have h1 := lmk_exact X j hj _ _ _ _ (congrFun hab l)
      rw [gq_mk, gq_mk] at h1
      unfold gv at h1
      apply dom_cancel X.ring X.isDomain (X.coord j ^ d) _ _ hsd
      rw [pow_add, pow_add] at h1
      linear_combination h1
  intro a b
  simp only [eadd, eneg, emul, erpow]
  apply dom_cancel X.ring X.isDomain (X.coord j ^ d) _ _ hsd
  linear_combination (X.coord b ^ d) * hkey a - (X.coord a ^ d) * hkey b

theorem phi_surj : Function.Surjective (phi X d j hj) := by
  intro f
  have hf : ∀ l, ∃ p : X.ring.Carrier × Nat, lmk X j hj p.1 p.2 = f l := fun l => by
    obtain ⟨a, n, h⟩ := lmk_surj X j hj (f l); exact ⟨(a, n), h⟩
  choose p hp using hf
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ l, (p l).2 := ⟨_, rfl⟩
  let v : Fin (N+1) → X.ring.Carrier :=
    Fin.insertNth (α := fun _ => X.ring.Carrier) j 0 (fun l => (p l).1 * X.coord j ^ (T - (p l).2))
  refine ⟨lmm X d j hj (qmk X d v) T, ?_⟩
  rw [phi_mk]; funext l; rw [← hp l, gq_mk]; apply lmk_eq
  unfold gv
  simp only [v, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hle : (p l).2 ≤ T := by
    rw [hT]; exact Finset.single_le_sum (f := fun l => (p l).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  obtain ⟨k, hk⟩ : ∃ k, T = (p l).2 + k := ⟨T - (p l).2, by omega⟩
  rw [hk, show (p l).2 + k - (p l).2 = k by omega]; ring

theorem iso_exists : Nonempty (RModIso (locRing X.ring X.isDomain (X.coord j) hj)
    (LMod X d j hj) (freeMod (locRing X.ring X.isDomain (X.coord j) hj) N)) := by
  have hi : Function.Injective (phiHom X d j hj).toFun := phi_inj X d j hj
  have hs : Function.Surjective (phiHom X d j hj).toFun := phi_surj X d j hj
  refine ⟨{ toHom := phiHom X d j hj
            invHom := { toFun := Function.surjInv hs
                        map_add := ?_
                        map_smul := ?_ }
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro a b
    apply hi
    have h := (phiHom X d j hj).map_add (Function.surjInv hs a) (Function.surjInv hs b)
    rw [h, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]
  · intro c a
    apply hi
    have h := (phiHom X d j hj).map_smul c (Function.surjInv hs a)
    rw [h, Function.surjInv_eq hs, Function.surjInv_eq hs]
  · intro x
    apply hi
    exact Function.surjInv_eq hs ((phiHom X d j hj).toFun x)
  · intro y
    exact Function.surjInv_eq hs y

end Iso2

end OMA.P345818

theorem OMA.solution : type_of% @OMA.S_mo_345818.main := by
  refine ⟨?_, OMA.P345818.part2, OMA.P345818.part3, OMA.P345818.part4⟩
  intro N X d
  exact ⟨OMA.P345818.tf_euler X d, fun j hj => OMA.P345818.iso_exists X d j hj,
    fun D A h hh => OMA.P345818.chern1 N d D A h hh⟩
