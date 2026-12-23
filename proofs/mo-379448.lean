import OMAStatements.S_mo_379448
import Mathlib

-- Problem: mo-379448
-- Upstream: https://mathoverflow.net/questions/379448
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_379448
namespace OMA.Aux_mo_379448
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

instance : Zero M.carrier := ⟨M.zero⟩
instance : Add M.carrier := ⟨M.add⟩
instance : Neg M.carrier := ⟨M.neg⟩
instance : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel x := (M.add_comm (M.neg x) x).trans (M.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec

def scale (a : R.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.smul a) (M.smul_add a)

def action (a : G.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.act a) (M.act_add a)

lemma sz (a : R.carrier) : M.smul a M.zero = M.zero := map_zero (scale M a)
lemma az (a : G.carrier) : M.act a M.zero = M.zero := map_zero (action M a)

lemma listSum (l : List M.carrier) : modSum M l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [modSum, ih, List.sum_cons]; rfl

lemma shift (a : G.carrier) (f : G.carrier → M.carrier) :
    sumOverG M (fun x => f (G.mul a x)) = sumOverG M f := by
  have inj : Function.Injective (G.mul a) := by
    intro x y h
    simpa only [← G.mul_assoc, G.inv_mul, G.one_mul] using congrArg (G.mul (G.inv a)) h
  have p : (G.elems.map (G.mul a)).Perm G.elems := by
    apply (List.perm_ext_iff_of_nodup (G.nodup_elems.map inj) G.nodup_elems).mpr
    intro x
    exact iff_of_true (List.mem_map.mpr ⟨G.mul (G.inv a) x, G.mem_elems _,
      by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩) (G.mem_elems x)
  unfold sumOverG
  rw [listSum, listSum]
  simpa only [List.map_map, Function.comp_def] using (p.map f).sum_eq

lemma sumAdd (f g : G.carrier → M.carrier) :
    sumOverG M (fun x => M.add (f x) (g x)) = M.add (sumOverG M f) (sumOverG M g) := by
  unfold sumOverG
  induction G.elems with
  | nil => exact (M.zero_add _).symm
  | cons x l ih =>
    simp only [List.map_cons, modSum, ih]
    exact add_add_add_comm (f x) (g x) _ _

lemma sumMap {N : RGMod R G} (u : M.carrier →+ N.carrier) (f : G.carrier → M.carrier) :
    sumOverG N (fun x => u (f x)) = u (sumOverG M f) := by
  unfold sumOverG
  induction G.elems with
  | nil => exact (map_zero u).symm
  | cons x l ih =>
    simp only [List.map_cons, modSum, ih]
    exact (map_add u _ _).symm

lemma constSum (x : M.carrier) :
    sumOverG M (fun _ => x) = M.smul (R.ofNat G.order) x := by
  unfold sumOverG FinGroup.order
  induction G.elems with
  | nil =>
    have h := M.add_smul R.zero R.zero x
    rw [R.zero_add] at h
    exact add_left_cancel ((add_zero (M.smul R.zero x)).trans h)
  | cons a l ih =>
    rw [List.map_cons, modSum, ih, List.length_cons, CommRingR.ofNat, M.add_smul,
      M.one_smul, M.add_comm]

def signH (i : Nat) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (altSign M i) (by
    intro x y
    unfold altSign
    split
    · rfl
    · exact neg_add x y)

lemma signMap (u : M.carrier →+ M.carrier) (i : Nat) (x : M.carrier) :
    altSign M i (u x) = u (altSign M i x) := by
  unfold altSign
  split
  · rfl
  · exact (map_neg u x).symm

lemma diffMap (u : M.carrier →+ M.carrier)
    (hu : ∀ a x, M.act a (u x) = u (M.act a x))
    (s : Nat) (f : (Fin s → G.carrier) → M.carrier) (g : Fin (s+1) → G.carrier) :
    coboundary M s (fun t => u (f t)) g = u (coboundary M s f g) := by
  have ha (x y) : M.add (u x) (u y) = u (M.add x y) := (map_add u x y).symm
  have mid (k) : coboundaryMid M s (fun t => u (f t)) g k =
      u (coboundaryMid M s f g k) := by
    induction k with
    | zero => exact (map_zero u).symm
    | succ k ih => rw [coboundaryMid, coboundaryMid, ih, signMap, ha]
  unfold coboundary
  rw [hu, mid, signMap, ha, ha]

variable {s : Nat} (f : (Fin (s+1) → G.carrier) → M.carrier)
  (g : Fin (s+1) → G.carrier)

def av (t : Fin s → G.carrier) := sumOverG M (fun x => f (snocG t x))

lemma middle (k : Nat) (hk : k ≤ s) :
    sumOverG M (fun x => coboundaryMid M (s+1) f (snocG g x) k) =
      coboundaryMid M s (av M f) g k := by
  induction k with
  | zero =>
    simp only [coboundaryMid, constSum, sz]
  | succ k ih =>
    have e (x : G.carrier) :
        faceMid (k+1) (snocG g x) = snocG (faceMid (k+1) g) x := by
      funext j
      simp only [faceMid, snocG]
      split_ifs <;> first | rfl | omega
    simp only [coboundaryMid, sumAdd, ih (by omega), e]
    exact congrArg (M.add _) (sumMap M (signH M (k+1)) (fun x =>
      f (snocG (faceMid (k+1) g) x)))

lemma summed :
    sumOverG M (fun x => coboundary M (s+1) f (snocG g x)) =
    M.add (coboundary M s (av M f) g)
      (altSign M (s+2) (M.smul (R.ofNat G.order) (f g))) := by
  have e0 (x : G.carrier) : face0 (snocG g x) = snocG (face0 g) x := by
    funext j
    simp only [face0, snocG]
    split_ifs <;> first | rfl | omega
  have el (x : G.carrier) : faceLast (snocG g x) = g := by
    funext j
    exact dif_pos j.isLt
  have em (x : G.carrier) : faceMid (s+1) (snocG g x) =
      snocG (faceLast g) (G.mul (g (Fin.last s)) x) := by
    funext j
    unfold faceMid snocG faceLast
    by_cases hj : j.val < s
    · rw [dif_pos (by omega), dif_pos j.isLt, dif_pos hj]
    · have h : j = Fin.last s := Fin.ext (by simp; omega)
      subst j
      simp
      rfl
  have last : sumOverG M (fun x => altSign M (s+1)
      (f (snocG (faceLast g) (G.mul (g (Fin.last s)) x)))) =
      altSign M (s+1) (av M f (faceLast g)) := by
    exact (shift M (g (Fin.last s)) (fun y =>
      altSign M (s+1) (f (snocG (faceLast g) y)))).trans
        (sumMap M (signH M (s+1)) (fun y => f (snocG (faceLast g) y)))
  unfold coboundary
  simp only [coboundaryMid, e0, el, em, sumAdd, middle M f g s le_rfl, last]
  have firstTerm := sumMap M (action M (g 0)) (fun x => f (snocG (face0 g) x))
  have finalTerm := sumMap M (signH M (s+2)) (fun _ => f g)
  rw [constSum M (f g)] at finalTerm
  rw [M.add_assoc (M.act _ _) (coboundaryMid M s _ _ s)]
  exact congrArg₂ M.add (congrArg (fun t => M.add t (M.add
    (coboundaryMid M s (av M f) g s) (altSign M (s+1) (av M f (faceLast g))))) firstTerm)
    finalTerm

lemma cancelSigns (i : Nat) (x y : M.carrier) :
    M.add (altSign M i x) (altSign M (i+1) (M.add x (altSign M (i+1) y))) = y := by
  simp only [altSign, beq_iff_eq]
  split_ifs <;> first | omega | change _ + _ = y
  · change x + -(x + -y) = y
    abel
  · change -x + (x + y) = y
    abel

lemma contract :
    M.add (coboundary M s (avgHomotopy M s f) g)
      (avgHomotopy M (s+1) (coboundary M (s+1) f) g) =
      M.smul (R.ofNat G.order) (f g) := by
  have h := diffMap M (signH M (s+1)) (fun a x => (signMap M (action M a) (s+1) x).symm)
    s (av M f) g
  change coboundary M s (avgHomotopy M s f) g =
    altSign M (s+1) (coboundary M s (av M f) g) at h
  rw [h, avgHomotopy, summed]
  exact cancelSigns M (s+1) _ _

lemma invert {v : R.carrier} (hv : R.mul (R.ofNat G.order) v = R.one) (x : M.carrier) :
    M.smul v (M.smul (R.ofNat G.order) x) = x := by
  rw [← M.mul_smul, R.mul_comm, hv, M.one_smul]

lemma proj (v : R.carrier) (x : M.carrier) : IsGInv M (reynolds M v x) := by
  intro a
  rw [reynolds, M.act_smul]
  apply congrArg (M.smul v)
  exact (sumMap M (action M a) (fun b => M.act b x)).symm.trans
    ((congrArg (sumOverG M) (funext fun b => (M.act_mul a b x).symm)).trans
      (shift M a (fun b => M.act b x)))

lemma fixInv {v : R.carrier} (hv : R.mul (R.ofNat G.order) v = R.one)
    (x : M.carrier) (hx : IsGInv M x) : reynolds M v x = x := by
  unfold reynolds
  simp only [show ∀ a, M.act a x = x from hx, constSum, invert M hv]

variable (C : RGComplex R G) (v : R.carrier) (r : Nat)

def delta : (C.obj r).carrier →+ (C.obj (r+1)).carrier :=
  AddMonoidHom.mk' (C.d r) (C.d_add r)

lemma commute (x : (C.obj r).carrier) :
    C.d r (reynolds (C.obj r) v x) = reynolds (C.obj (r+1)) v (C.d r x) := by
  unfold reynolds
  rw [C.d_smul]
  apply congrArg
  exact (sumMap (C.obj r) (delta C r) (fun a => (C.obj r).act a x)).symm.trans
    (congrArg (sumOverG _) (funext fun a => C.d_act r a x))

lemma difference (hv : R.mul (R.ofNat G.order) v = R.one) (x : M.carrier) :
    M.sub (reynolds M v x) x =
    M.smul v (sumOverG M (fun a => M.sub (M.act a x) x)) := by
  unfold RGMod.sub reynolds
  rw [sumAdd, constSum, M.smul_add, invert M hv]

lemma boundarySum (t : G.carrier → (C.obj r).carrier)
    (ht : ∀ a, IsComplexCoboundary C r (t a)) :
    IsComplexCoboundary C r ((C.obj r).smul v (sumOverG (C.obj r) t)) := by
  cases r with
  | zero =>
    simp only [IsComplexCoboundary] at ht ⊢
    rw [funext ht, constSum, sz, sz]
  | succ n =>
    simp only [IsComplexCoboundary] at ht ⊢
    choose b hb using ht
    refine ⟨(C.obj n).smul v (sumOverG (C.obj n) b), ?_⟩
    rw [C.d_smul]
    exact congrArg ((C.obj _).smul v) ((sumMap (C.obj n) (delta C n) b).symm.trans
      (congrArg (sumOverG _) (funext hb)))

end OMA.Aux_mo_379448
open OMA.Aux_mo_379448

theorem OMA.solution : type_of% @OMA.S_mo_379448.main := by
  refine ⟨fun _ _ M _ f g => contract M f g, ?_, ?_, ?_⟩
  · rintro R G M ⟨v,hv⟩ s f hf
    refine ⟨fun t => M.smul v (avgHomotopy M s f t), fun g => ?_⟩
    have h := contract M f g
    have hz : avgHomotopy M (s+1) (coboundary M (s+1) f) g = M.zero := by
      unfold avgHomotopy
      simp only [show ∀ t, coboundary M (s+1) f t = M.zero from hf, constSum, sz]
      exact map_zero (signH M _)
    rw [hz, M.add_comm, M.zero_add] at h
    exact (diffMap M (scale M v) (fun a x => M.act_smul a v x) s
      (avgHomotopy M s f) g).trans ((congrArg (M.smul v) h).trans (invert M hv _))
  · intro R G C v hv r
    refine ⟨proj _ v, fixInv _ hv, commute C v r, ?_, ?_⟩
    · intro z hz hb
      cases r with
      | zero => exact hb
      | succ n =>
        rw [IsComplexCoboundary] at hb
        obtain ⟨b,hb⟩ := hb
        rw [IsInvCoboundary]
        exact ⟨reynolds _ v b, proj _ v b, by rw [commute, hb, fixInv _ hv _ hz]⟩
    · intro z hz hb
      refine ⟨reynolds _ v z, proj _ v z, ?_, ?_⟩
      · rw [commute, hz]
        exact fixInv _ hv _ (fun a => az _ a)
      · rw [difference _ v hv]
        exact boundarySum C v r _ hb
  · intro ell hell
    let M := ZModTrivMod ell hell
    refine ⟨fun t => t 0, ?_, ?_⟩
    · intro t
      change M.add (M.add (t 1) (M.add M.zero (M.neg (M.add (t 0) (t 1))))) (t 0) = M.zero
      rw [M.zero_add, M.add_comm _ (t 0)]
      exact (M.add_assoc (t 0) (t 1) _).symm.trans (M.add_neg _)
    · rintro ⟨c,hc⟩
      let x : Fin ell := ⟨1, by omega⟩
      let t : Fin 1 → (ZModGroup ell hell).carrier := fun _ => x
      have h := hc t
      change M.add (M.add (c (face0 t)) M.zero) (M.neg (c (faceLast t))) = x at h
      rw [show face0 t = faceLast t from Subsingleton.elim _ _, M.add_comm _ M.zero,
        M.zero_add, M.add_neg] at h
      exact Nat.zero_ne_one (congrArg (fun y : Fin ell => y.val) h)
