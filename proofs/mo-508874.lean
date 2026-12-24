import OMAStatements.S_mo_508874
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_508874

namespace OMA.P_mo_508874

variable {K : CRing} (D : DMCoarseChowData K)

abbrev KMod.group (M : KMod K) : AddGroup M.carrier :=
  @AddGroup.ofLeftAxioms _ ⟨M.add⟩ ⟨M.neg⟩ ⟨M.zero⟩
    M.add_assoc M.zero_add M.add_left_neg

abbrev CRing.group (K : CRing) : AddGroup K.carrier :=
  @AddGroup.ofLeftAxioms _ ⟨K.add⟩ ⟨K.neg⟩ ⟨K.zero⟩
    K.add_assoc K.zero_add K.add_left_neg

lemma difference {G H : Type} [AddGroup G] [AddGroup H] (f : G → H)
    (hf : ∀ a b, f (a + b) = f a + f b) (a b : G) :
    f (a + -b) = 0 ↔ f a = f b := by
  let g : G →+ H := AddMonoidHom.mk' f hf
  change g (a + -b) = 0 ↔ g a = g b
  rw [← sub_eq_add_neg, map_sub, sub_eq_zero]

lemma stackRel (a b : D.A_stack_k.carrier) :
    StackNumRel D a b ↔ ∀ y, D.interDeg a y = D.interDeg b y :=
  forall_congr' fun y => @difference _ _ (KMod.group D.A_stack_k) (CRing.group K)
    (fun x => D.interDeg x y) (fun u v => D.interDeg_add_left u v y) a b

lemma compRel (a b : D.A_stack_c.carrier) :
    CompNumRel D a b ↔ ∀ x, D.interDeg x a = D.interDeg x b :=
  forall_congr' fun x => @difference _ _ (KMod.group D.A_stack_c) (CRing.group K)
    (D.interDeg x) (D.interDeg_add_right x) a b

lemma coarseRel (a b : D.A_coarse_k.carrier) :
    CoarseNumRel D a b ↔ ∀ c, D.opDeg c a = D.opDeg c b :=
  forall_congr' fun c => @difference _ _ (KMod.group D.A_coarse_k) (CRing.group K)
    (D.opDeg c) (D.opDeg_add_right c) a b

lemma factorZero (x : K.carrier) : K.mul D.degFactor x = K.zero ↔ x = K.zero := by
  letI := CRing.group K
  have mz (r : K.carrier) : K.mul r K.zero = K.zero :=
    (AddMonoidHom.mk' (K.mul r) (K.left_distrib r)).map_zero
  constructor
  · intro h
    calc
      x = K.mul D.degFactorInv (K.mul D.degFactor x) := by
        rw [← K.mul_assoc, D.degFactor_inv, K.one_mul]
      _ = K.zero := by rw [h, mz]
  · rintro rfl
    exact mz _

lemma coarseTriv (a : D.A_stack_k.carrier) :
    IsCoarseNumTriv D (D.piPush.toHom.fn a) ↔
      ∀ c, D.interDeg a (D.piPull.fn c) = K.zero := by
  change (∀ c, D.opDeg c (D.piPush.toHom.fn a) = K.zero) ↔ _
  simp only [D.proj_formula, factorZero]

lemma forward (a : D.A_stack_k.carrier) (h : IsStackNumTriv D a) :
    IsCoarseNumTriv D (D.piPush.toHom.fn a) :=
  (coarseTriv D a).2 fun c => h (D.piPull.fn c)

lemma pushDiff (a b : D.A_stack_k.carrier) :
    D.piPush.toHom.fn (D.A_stack_k.add a (D.A_stack_k.neg b)) =
      D.A_coarse_k.add (D.piPush.toHom.fn a) (D.A_coarse_k.neg (D.piPush.toHom.fn b)) := by
  letI := KMod.group D.A_stack_k
  letI := KMod.group D.A_coarse_k
  let f : D.A_stack_k.carrier →+ D.A_coarse_k.carrier :=
    AddMonoidHom.mk' D.piPush.toHom.fn D.piPush.toHom.map_add
  change f (a + -b) = f a + -(f b)
  rw [map_add, map_neg]

lemma pullRel (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a)
    (a b : D.A_stack_k.carrier)
    (hr : CoarseNumRel D (D.piPush.toHom.fn a) (D.piPush.toHom.fn b)) :
    StackNumRel D a b := by
  apply h
  rwa [pushDiff]

def intPair : NInt D → NIntComp D → K.carrier :=
  Quot.lift (fun a => Quot.lift (D.interDeg a) (fun b b' h => (compRel D b b').1 h a))
    (by
      intro a a' h
      funext y
      induction y using Quot.ind with
      | mk b => exact (stackRel D a a').1 h b)

lemma intPair_eval (a : D.A_stack_k.carrier) (b : D.A_stack_c.carrier) :
    intPair D (Quot.mk _ a) (Quot.mk _ b) = D.interDeg a b := by
  unfold intPair
  rfl

def opPair (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a) :
    NOp D → NIntComp D → K.carrier :=
  Quot.lift (fun x => intPair D (Quot.mk _ (D.piPush.invHom.fn x))) (by
    intro x x' hr
    apply congrArg (intPair D)
    apply Quot.sound
    apply pullRel D h
    simpa only [D.piPush.right_inv] using hr)

lemma opPair_eval (h : ∀ a, IsCoarseNumTriv D (D.piPush.toHom.fn a) → IsStackNumTriv D a)
    (a : D.A_stack_k.carrier) (b : D.A_stack_c.carrier) :
    opPair D h (Quot.mk _ (D.piPush.toHom.fn a)) (Quot.mk _ b) = D.interDeg a b := by
  unfold opPair
  change intPair D (Quot.mk _ (D.piPush.invHom.fn (D.piPush.toHom.fn a))) (Quot.mk _ b) = _
  rw [D.piPush.left_inv, intPair_eval]

lemma separates (h : ∃ p : NOp D → NIntComp D → K.carrier, ∀ a b,
    p (Quot.mk _ (D.piPush.toHom.fn a)) (Quot.mk _ b) = D.interDeg a b)
    (a : D.A_stack_k.carrier) (ha : IsCoarseNumTriv D (D.piPush.toHom.fn a)) :
    IsStackNumTriv D a := by
  obtain ⟨p, hp⟩ := h
  letI := KMod.group D.A_stack_k
  letI := CRing.group K
  have iz (b : D.A_stack_c.carrier) : D.interDeg D.A_stack_k.zero b = K.zero :=
    (AddMonoidHom.mk'
      (fun x => D.interDeg x b) (fun u v => D.interDeg_add_left u v b)).map_zero
  have e : (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn a)) =
      Quot.mk _ (D.piPush.toHom.fn D.A_stack_k.zero) := by
    apply Quot.sound
    apply (coarseRel D _ _).2
    intro c
    rw [ha c, D.proj_formula, iz, (factorZero D _).2 rfl]
  intro b
  rw [← hp, e, hp, iz]

lemma surjSeparates (hs : ∀ b, ∃ c, D.piPull.fn c = b) (a : D.A_stack_k.carrier)
    (ha : IsCoarseNumTriv D (D.piPush.toHom.fn a)) : IsStackNumTriv D a := by
  intro b
  obtain ⟨c, rfl⟩ := hs b
  exact (coarseTriv D a).1 ha c

abbrev f3Mod : KMod f3Ring where
  carrier := f3Ring.carrier
  zero := f3Ring.zero
  add := f3Ring.add
  neg := f3Ring.neg
  smul := f3Ring.mul
  add_assoc := f3Ring.add_assoc
  add_comm := f3Ring.add_comm
  zero_add := f3Ring.zero_add
  add_left_neg := f3Ring.add_left_neg
  one_smul := f3Ring.one_mul
  mul_smul := f3Ring.mul_assoc
  smul_add := f3Ring.left_distrib
  add_smul := by unfold f3Ring; decide

abbrev f3Data (full : Bool) : DMCoarseChowData f3Ring where
  A_stack_k := f3Mod
  A_stack_c := f3Mod
  A_coarse_k := f3Mod
  Op_coarse_k := f3Mod
  piPush := ⟨⟨id, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  piPull := ⟨fun c => if full then c else f3Ring.zero,
    by cases full <;> unfold f3Mod f3Ring <;> decide, by cases full <;> unfold f3Mod f3Ring <;> decide⟩
  interDeg := f3Ring.mul
  interDeg_add_left := by unfold f3Mod f3Ring; decide
  interDeg_add_right := by unfold f3Mod f3Ring; decide
  interDeg_smul_left := by unfold f3Mod f3Ring; decide
  interDeg_smul_right := by unfold f3Mod f3Ring; decide
  opDeg := fun c x => f3Ring.mul (2 : Fin 3) (f3Ring.mul x (if full then c else f3Ring.zero))
  opDeg_add_right := by cases full <;> unfold f3Mod f3Ring <;> decide
  degFactor := (2 : Fin 3)
  degFactorInv := (2 : Fin 3)
  degFactor_inv := by unfold f3Ring; decide
  proj_formula := fun _ _ => rfl

end OMA.P_mo_508874

open OMA.P_mo_508874

theorem OMA.solution : type_of% @OMA.S_mo_508874.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K D
    refine ⟨forward D, ⟨Quot.lift (fun a => Quot.mk _ (D.piPush.toHom.fn a)) ?_, ?_, ?_⟩,
      ⟨intPair D, intPair_eval D, ?_, ?_⟩⟩
    · intro a b h
      apply Quot.sound
      apply (coarseRel D _ _).2
      intro c
      rw [D.proj_formula, D.proj_formula, (stackRel D a b).1 h]
    · intro a
      rfl
    · intro y
      induction y using Quot.ind with
      | mk x =>
        exact ⟨Quot.mk _ (D.piPush.invHom.fn x), congrArg (Quot.mk _) (D.piPush.right_inv x)⟩
    · intro x x'
      induction x using Quot.ind with
      | mk a =>
        induction x' using Quot.ind with
        | mk a' =>
          exact fun h => Quot.sound ((stackRel D a a').2 fun b => by
            simpa only [intPair_eval] using h (Quot.mk _ b))
    · intro y y'
      induction y using Quot.ind with
      | mk b =>
        induction y' using Quot.ind with
        | mk b' =>
          exact fun h => Quot.sound ((compRel D b b').2 fun a => by
            simpa only [intPair_eval] using h (Quot.mk _ a))
  · intro K D
    exact ⟨⟨fun h => ⟨opPair D h, opPair_eval D h⟩, separates D⟩,
      ⟨fun h a ha => h a ((coarseTriv D a).2 ha),
        fun h a ha => h a ((coarseTriv D a).1 ha)⟩, surjSeparates D⟩
  · let D := f3Data true
    have h := surjSeparates D (fun b => ⟨b, rfl⟩)
    refine ⟨D, fun a => ⟨h a, forward D a⟩, opPair D h, opPair_eval D h, ?_, ?_⟩
    · intro x x'
      induction x using Quot.ind with
      | mk a =>
        induction x' using Quot.ind with
        | mk a' =>
          intro he
          apply Quot.sound
          apply (coarseRel D a a').2
          intro c
          have eq := he (Quot.mk (CompNumRel D) c)
          change opPair D h (Quot.mk _ (D.piPush.toHom.fn a)) (Quot.mk _ c) =
            opPair D h (Quot.mk _ (D.piPush.toHom.fn a')) (Quot.mk _ c) at eq
          rw [opPair_eval, opPair_eval] at eq
          change f3Ring.mul a c = f3Ring.mul a' c at eq
          exact congrArg (f3Ring.mul (2 : Fin 3)) eq
    · refine ⟨Quot.mk _ f3Ring.one, Quot.mk _ f3Ring.one, ?_⟩
      change opPair D h (Quot.mk _ (D.piPush.toHom.fn f3Ring.one)) (Quot.mk _ f3Ring.one) ≠ _
      rw [opPair_eval]
      change f3Ring.mul f3Ring.one f3Ring.one ≠ f3Ring.zero
      unfold f3Ring
      decide
  · let D := f3Data false
    have h₁ : IsCoarseNumTriv D (D.piPush.toHom.fn f3Ring.one) :=
      (coarseTriv D _).2 (fun _ => rfl)
    have h₂ : ¬ IsStackNumTriv D f3Ring.one := fun h => by
      have eq := h f3Ring.one
      exact (by unfold f3Ring; decide : f3Ring.mul f3Ring.one f3Ring.one ≠ f3Ring.zero) eq
    exact ⟨D, ⟨f3Ring.one, h₁, h₂⟩, fun h => h₂ (separates D h _ h₁)⟩
