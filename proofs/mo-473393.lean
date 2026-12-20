import OMAStatements.S_mo_473393
import Mathlib

-- Problem: mo-473393
-- Upstream: https://mathoverflow.net/questions/473393
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_473393
namespace OMA.Aux_mo_473393

def bij {A B : Type} (e : A ≃ B) : Bijection A B :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

noncomputable def paths : Bijection (Unit → Bool)
    (Bijection (Unit → Bool) (Unit → Bool)) := by
  let A := Unit → Bool
  let e : A ≃ Equiv.Perm A := Fintype.equivOfCardEq (by
    rw [Fintype.card_perm, Fintype.card_congr (Equiv.funUnique Unit Bool)]
    decide)
  let f : Equiv.Perm A ≃ Bijection A A :=
    ⟨bij, fun b => ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact bij (e.trans f)

noncomputable def model : ComputableHoTTModel := by
  classical
  exact {
    Con := Type
    Sub := fun G D => G → D
    idSub := fun _ => id
    compSub := fun f g => g ∘ f
    id_compSub := by intros; rfl
    compSub_id := by intros; rfl
    compSub_assoc := by intros; rfl
    emptyCon := Unit
    toEmpty := fun _ _ => ()
    toEmpty_uniq := by intros; rfl
    Ty := fun _ => Type
    Tm := fun G A => G → A
    subTy := fun A _ => A
    subTm := fun t f => t ∘ f
    subTy_id := by intros; rfl
    subTy_comp := by intros; rfl
    subTm_id := by intros; rfl
    subTm_comp := by intros; rfl
    ext := Prod
    proj := fun _ => Prod.fst
    var := fun _ => Prod.snd
    pairSub := fun f t g => (f g, t g)
    proj_pairSub := by intros; rfl
    var_pairSub := by intros; rfl
    pairSub_eta := by intros; rfl
    pairSub_comp := by intros; rfl
    Pi := fun A B => A → B
    lam := fun t g a => t (g,a)
    unlam := fun t p => t p.1 p.2
    Pi_beta := by intros; rfl
    Pi_eta := by intros; rfl
    Sigma := fun A B => A × B
    mkPair := fun a b g => (a g,b g)
    fst := fun p g => (p g).1
    snd := fun p g => (p g).2
    Sigma_beta1 := by intros; rfl
    Sigma_beta2 := by intros; rfl
    Sigma_eta := by intros; rfl
    IdTy := fun _ _ _ => Bool
    reflTm := fun _ _ => true
    J_elim := fun _ _ _ _ _ d _ _ _ _ _ => d
    J_beta := by intros; rfl
    NatTy := fun _ => ℕ
    zeroTm := fun _ _ => 0
    succTm := fun n g => (n g).succ
    natRec := fun {G} _ z s n => if h : Nonempty G then s^[n h.some] z else z
    natRec_zero := by intros; split <;> rfl
    natRec_succ := by
      intro G C z s n
      by_cases h : Nonempty G
      · simp only [dif_pos h, Function.iterate_succ_apply']
      · exact funext fun g => (h ⟨g⟩).elim
    BoolTy := fun _ => Bool
    trueTm := fun _ _ => true
    falseTm := fun _ _ => false
    true_ne_false := fun h => (by decide : true ≠ false) (congrFun h ())
    UTy := fun _ => Unit
    ElTy := fun _ => Bool
    codeBool := fun _ _ => ()
    El_codeBool := bij (Equiv.refl _)
    univalence := fun _ _ => paths
    not_uip := ⟨fun _ => true, fun _ => false, fun h => (by decide : true ≠ false) (congrFun h ())⟩
    decNat := inferInstance
    decBool := inferInstance
    decU := inferInstance
    decIdU := fun _ _ => inferInstance
    encU := fun _ => 0
    encU_inj := by intros; exact Subsingleton.elim _ _
    encIdU := fun p => (p ()).toNat
    encIdU_inj := by
      intro a b p q h
      funext u
      cases u
      change (p ()).toNat = (q ()).toNat at h
      cases hp : p () <;> cases hq : q () <;> simp_all
  }

lemma uniqueOut {E : StepEval} {e x : ℕ} {a b : Bool}
    (h : E.HaltsWith e x a) (k : E.HaltsWith e x b) : a = b := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact Option.some.inj ((E.mono e x i _ a (le_max_left i j) hi).symm.trans
    (E.mono e x j _ b (le_max_right i j) hj))

lemma undec (E : StepEval) (T : RosserSystem E) (e : ℕ) :
    ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)) := by
  rintro ⟨total, yes, no⟩
  obtain ⟨x, ht, hf⟩ := T.rosser_diag e
  obtain ⟨b,h⟩ := total x
  cases b
  · exact Bool.noConfusion (uniqueOut h (yes x (hf h)))
  · exact Bool.noConfusion (uniqueOut h (no x (ht h)))

def flipN (n : ℕ) := if n % 2 = 0 then n + 1 else n - 1

def truth (E : StepEval) (n : ℕ) :=
  E.HaltsWith (n / 2) (2 * (n / 2)) (decide (n % 2 = 1))

lemma consistentN (E : StepEval) (n : ℕ) : ¬ (truth E n ∧ truth E (flipN n)) := by
  have he : flipN n / 2 = n / 2 := by unfold flipN; split <;> omega
  unfold truth
  rw [he]
  rintro ⟨a,b⟩
  have h := uniqueOut a b
  simp only [decide_eq_decide] at h
  unfold flipN at h
  split at h <;> omega

noncomputable def systemN (E : StepEval) : RosserSystem E := by
  classical
  exact {
    proofCheck := fun _ n => decide (truth E n)
    neg := flipN
    consistent := by
      rintro n ⟨⟨_,h⟩,⟨_,k⟩⟩
      exact consistentN E n ⟨of_decide_eq_true h, of_decide_eq_true k⟩
    rosser_diag := by
      intro e
      refine ⟨2 * e, fun h => ⟨0, decide_eq_true ?_⟩, fun h => ⟨0, decide_eq_true ?_⟩⟩
      · have h1 : flipN (2 * e) / 2 = e := by unfold flipN; split <;> omega
        have h2 : flipN (2 * e) % 2 = 1 := by unfold flipN; split <;> omega
        simp only [truth, h1, h2, decide_true]
        exact h
      · have h1 : 2 * e / 2 = e := by omega
        have h2 : 2 * e % 2 = 0 := by omega
        simp only [truth, h1, h2]
        exact h
  }

def readN (t : model.Tm model.emptyCon (model.NatTy model.emptyCon)) : ℕ := t ()

lemma read_num (n : ℕ) : readN (model.numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

lemma soundN (E : StepEval) (n : ℕ) (h : (systemN E).Provable n) : truth E n := by
  obtain ⟨_,hp⟩ := h
  classical
  exact of_decide_eq_true (p := truth E n) hp

end OMA.Aux_mo_473393

open OMA.Aux_mo_473393

theorem OMA.solution : type_of% @OMA.S_mo_473393.main := by
  refine ⟨⟨model⟩, undec, fun E => ⟨model, fun t => truth E (readN t), systemN E,
    ?_, ?_, undec E (systemN E)⟩⟩
  · intro n
    simp only [read_num]
    exact consistentN E n
  · intro n h
    rw [read_num]
    exact soundN E n h
