import OMAStatements.S_mo_480928
import Mathlib

-- Problem: mo-480928
-- Upstream: https://mathoverflow.net/questions/480928
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_480928
open OMA.S_mo_480928

variable {K : TTCat}

lemma iext {I J : ThickTensorIdeal K} (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  have e := funext fun a => propext (h a)
  cases I
  cases J
  congr

lemma pext {P Q : PrimeIdeal K} (h : ∀ a, P.ideal.mem a ↔ Q.ideal.mem a) : P = Q := by
  have e := iext h
  cases P
  cases Q
  congr

def point {X : Type} (s : SupportData K X) (x : X) : PrimeIdeal K where
  ideal := {
    mem := fun a => s.vanish a x
    mem_zero := s.vanish_zero x
    mem_shift := fun a => (s.vanish_shift a x).mpr
    mem_unshift := fun a h => (s.vanish_shift _ x).mp (by rwa [K.shift_unshift])
    mem_cone := fun a b c => s.vanish_cone a b c x
    mem_summand_left := fun a b h => ((s.vanish_biproduct a b x).mp h).1
    mem_summand_right := fun a b h => ((s.vanish_biproduct a b x).mp h).2
    mem_biproduct := fun a b h k => (s.vanish_biproduct a b x).mpr ⟨h,k⟩
    mem_tensor := fun a b h => (s.vanish_tensor a b x).mpr (.inl h) }
  proper := s.vanish_one x
  prime := fun a b => (s.vanish_tensor a b x).mp

def dataOf (K : TTCat) : SupportData K (PrimeIdeal K) where
  vanish a P := P.ideal.mem a
  vanish_zero P := P.ideal.mem_zero
  vanish_one P := P.proper
  vanish_shift a P := ⟨fun h => by simpa only [K.unshift_shift] using P.ideal.mem_unshift _ h, P.ideal.mem_shift a⟩
  vanish_biproduct a b P := ⟨fun h => ⟨P.ideal.mem_summand_left a b h,
    P.ideal.mem_summand_right a b h⟩, fun h => P.ideal.mem_biproduct a b h.1 h.2⟩
  vanish_tensor a b P := ⟨P.prime a b, fun e => e.elim (P.ideal.mem_tensor a b)
    (fun h => by rw [K.tensor_comm]; exact P.ideal.mem_tensor b a h)⟩
  vanish_cone a b c P := P.ideal.mem_cone a b c

def pull {L : TTCat} (F : TTFunctor K L) (s : SupportData L (PrimeIdeal L)) :
    SupportData K (PrimeIdeal L) where
  vanish a := s.vanish (F.map a)
  vanish_zero := by rw [F.map_zero]; exact s.vanish_zero
  vanish_one := by rw [F.map_one]; exact s.vanish_one
  vanish_shift a x := by rw [F.map_shift]; exact s.vanish_shift _ _
  vanish_biproduct a b x := by rw [F.map_biproduct]; exact s.vanish_biproduct _ _ _
  vanish_tensor a b x := by rw [F.map_tensor]; exact s.vanish_tensor _ _ _
  vanish_cone a b c x h := s.vanish_cone _ _ _ x (F.map_cone a b c h)

lemma step (K : TTCat) (n : Int) :
    shiftInt K (n+1) K.one = K.shift (shiftInt K n K.one) := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (K.shift_unshift K.one).symm
    | succ n => exact (K.shift_unshift (unshiftNat K (n+1) K.one)).symm

lemma addShift (K : TTCat) (m n : Int) :
    shiftInt K (m+n) K.one = K.tensor (shiftInt K m K.one) (shiftInt K n K.one) := by
  induction m using Int.induction_on with
  | zero => rw [zero_add]; exact (K.tensor_one_left _).symm
  | succ i ih => rw [show (↑i + 1 : Int) + n = ↑i + n + 1 by omega, step, ih, step, K.tensor_shift_left]
  | pred i ih =>
    apply (Function.LeftInverse.injective (show Function.LeftInverse K.unshift K.shift from K.unshift_shift))
    rw [← K.tensor_shift_left, ← step, ← step,
      show (-(↑i : Int) - 1 + n + 1) = -↑i + n by omega,
      show (-(↑i : Int) - 1 + 1) = -↑i by omega, ih]

abbrev model : TTCat where
  Obj := Set Bool × (Int × Int)
  zero := (∅, 0)
  one := (Set.univ, 0)
  shift := id
  unshift := id
  shift_unshift _ := rfl
  unshift_shift _ := rfl
  biproduct a b := (a.1 ∪ b.1, 0)
  tensor a b := (a.1 ∩ b.1, a.2 + b.2)
  tensor_assoc _ _ _ := Prod.ext (Set.inter_assoc _ _ _) (add_assoc _ _ _)
  tensor_comm _ _ := Prod.ext (Set.inter_comm _ _) (add_comm _ _)
  tensor_one_left _ := Prod.ext (Set.univ_inter _) (zero_add _)
  tensor_shift_left _ _ := rfl
  cone _ _ _ := False

def pt (i : Bool) : PrimeIdeal model where
  ideal := {
    mem := fun a => i ∉ a.1
    mem_zero := id
    mem_shift := fun _ h => h
    mem_unshift := fun _ h => h
    mem_cone := fun _ _ _ h => h.elim
    mem_summand_left := fun _ _ h e => h (.inl e)
    mem_summand_right := fun _ _ h e => h (.inr e)
    mem_biproduct := fun _ _ h k e => e.elim h k
    mem_tensor := fun _ _ h e => h e.1 }
  proper := fun h => h trivial
  prime := fun a _ h => by
    by_cases e : i ∈ a.1
    · exact .inr fun k => h ⟨e,k⟩
    · exact .inl e

def atom (i : Bool) : model.Obj := ({i}, 0)

lemma classify (P : PrimeIdeal model) (i j : Bool) (hne : i ≠ j)
    (hj : P.ideal.mem (atom j)) : P = pt i := by
  have cover : ∀ b : Bool, b = i ∨ b = j := by
    intro b
    cases i <;> cases j <;> cases b <;> simp_all
  apply pext
  intro a
  change P.ideal.mem a ↔ i ∉ a.1
  constructor
  · intro ha hi
    apply P.proper
    have e : model.biproduct a (atom j) = model.one := by
      refine Prod.ext ?_ rfl
      exact Set.eq_univ_of_forall fun b => (cover b).elim
        (fun h => Or.inl (h.symm ▸ hi : b ∈ a.1)) (fun h => Or.inr h)
    rw [← e]
    exact P.ideal.mem_biproduct _ _ ha hj
  · intro hi
    have e : model.tensor (atom j) a = a := by
      apply Prod.ext _ (zero_add a.2)
      exact Set.inter_eq_self_of_subset_right (fun b hb =>
        (cover b).resolve_left (fun h => hi (h ▸ hb)))
    exact e ▸ P.ideal.mem_tensor _ a hj

def unitAt (p : Int × Int) : PicardElem model :=
  ⟨(Set.univ, p), (Set.univ, -p), Prod.ext (Set.univ_inter _) (add_neg_cancel p)⟩

end OMA.Aux_mo_480928
open OMA.S_mo_480928 OMA.Aux_mo_480928

theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    refine ⟨⟨dataOf K, fun _ _ => Iff.rfl⟩, ?_⟩
    intro X s
    exact ⟨point s, fun _ _ => Iff.rfl, fun g h => funext fun x =>
      pext fun a => (h a x).symm⟩
  · intro K
    refine ⟨fun C a h P hp => (P.prime a a (h P hp)).elim id id, ?_, ?_⟩
    · exact fun I C => ⟨fun h a ha P hp => h P hp a ha, fun h P hp a ha => h a ha P hp⟩
    · exact fun I h => iext fun a => ⟨h a, fun ha P hp => hp a ha⟩
  · exact fun K L F => ⟨point (pull F (dataOf L)), fun _ _ => Iff.rfl⟩
  · intro K
    have full : ∀ (u : PicardElem K) (P : PrimeIdeal K), balmerSupp K u.obj P := by
      intro u P h
      apply P.proper
      rw [← u.mul_inv]
      exact P.ideal.mem_tensor _ _ h
    refine ⟨fun u v w => ⟨K.tensor_assoc _ _ _, K.tensor_comm _ _, K.tensor_one_left _, u.mul_inv⟩,
      full, ?_, ?_⟩
    · intro u a P
      exact ⟨fun h ha => h (((dataOf K).vanish_tensor _ _ P).mpr (.inr ha)),
        fun h e => (P.prime _ _ e).elim (full u P) h⟩
    · refine ⟨fun n => ⟨shiftInt K n K.one, shiftInt K (-n) K.one, ?_⟩,
        fun _ => rfl, addShift K⟩
      rw [← addShift, add_neg_cancel]
      rfl
  · refine ⟨model, pt false, pt true, ?_, ?_, unitAt, ?_, ?_, ?_⟩
    · intro h
      have e : (pt true).ideal.mem (atom false) := by change true ≠ false; decide
      rw [← h] at e
      exact e rfl
    · intro P
      have e : model.tensor (atom false) (atom true) = model.zero := by
        apply Prod.ext _ (zero_add (0 : Int × Int))
        change ({false} : Set Bool) ∩ {true} = ∅
        ext b
        cases b <;> simp
      rcases P.prime _ _ (e.symm ▸ P.ideal.mem_zero : P.ideal.mem (model.tensor (atom false) (atom true))) with h|h
      · exact .inr (classify P true false (by decide) h)
      · exact .inl (classify P false true (by decide) h)
    · exact fun p q => Prod.ext (Set.univ_inter _).symm rfl
    · exact fun p q h => congrArg Prod.snd h
    · intro u
      refine ⟨u.obj.2, Prod.ext ?_ rfl⟩
      have h : u.obj.1 ∩ u.inv.1 = Set.univ := congrArg Prod.fst u.mul_inv
      exact (Set.eq_univ_of_forall fun b => (show b ∈ u.obj.1 ∩ u.inv.1 from
        h.symm ▸ Set.mem_univ b).1).symm
