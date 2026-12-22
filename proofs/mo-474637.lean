import OMAStatements.S_mo_474637

open FirstOrder OMA.S_mo_474637

section

private abbrev L := Language.empty
private abbrev M := Unit

local instance : L.Structure M := Language.emptyStructure

private def zeroPreserving : BoolOpFam := fun _ => {f | f (fun _ => false) = false}
private def allOps : BoolOpFam := fun _ => Set.univ
private def selfDual : BoolOpFam :=
  fun _ => {f | ∀ x, f (fun i => !(x i)) = !(f x)}

private theorem zeroPreserving_clone : IsClone zeroPreserving := by
  constructor
  · intro n i
    rfl
  · intro m n f hf g hg
    change f (fun i => g i (fun _ => false)) = false
    rw [show (fun i => g i (fun _ => false)) = (fun _ => false) from funext hg]
    exact hf

private theorem allOps_clone : IsClone allOps := by
  constructor <;> intros <;> trivial

private theorem selfDual_clone : IsClone selfDual := by
  constructor
  · intro n i x
    rfl
  · intro m n f hf g hg x
    change f (fun i => g i (fun j => !(x j))) = !(f (fun i => g i x))
    rw [show (fun i => g i (fun j => !(x j))) = (fun i => !(g i x)) from
      funext (fun i => hg i x)]
    exact hf _

private def truth {C : BoolOpFam} {k : ℕ} : FOLCloneFormula L M C k :=
  .eq (.var (.inl ())) (.var (.inl ()))

private theorem eval_truth {C : BoolOpFam} {k : ℕ} (v : Fin k → M) :
    evalFOLClone (truth (C := C)) v = true := by
  simp [truth, evalFOLClone]

private theorem defines_all_of_false {C : BoolOpFam}
    (hfalse : ∀ k, ∃ phi : FOLCloneFormula L M C k, ∀ v, evalFOLClone phi v = false)
    (k : ℕ) (S : Set (Fin k → M)) : IsFOLCloneDefinable L M C S := by
  let v₀ : Fin k → M := fun _ => ()
  by_cases hv : v₀ ∈ S
  · refine ⟨truth, fun v => ?_⟩
    rw [eval_truth]
    exact ⟨fun _ => rfl, fun _ => Subsingleton.elim v₀ v ▸ hv⟩
  · obtain ⟨phi, hphi⟩ := hfalse k
    refine ⟨phi, fun v => ?_⟩
    rw [hphi, Subsingleton.elim v v₀]
    simp [hv]

private theorem eval_meet_true {k : ℕ}
    (phi : FOLCloneFormula L M (cloneMeet zeroPreserving selfDual) k) (v : Fin k → M) :
    evalFOLClone phi v = true := by
  induction phi with
  | eq a b => simp [evalFOLClone]
  | rel R ts => exact R.elim
  | conn f hf fs ih =>
    change f (fun i => evalFOLClone (fs i) v) = true
    rw [show (fun i => evalFOLClone (fs i) v) = (fun _ => true) from funext (fun i => ih i v)]
    have hzero : f (fun _ => false) = false := hf.1
    have hdual : f (fun _ => true) = !(f (fun _ => false)) := hf.2 (fun _ => false)
    simpa [hzero] using hdual
  | all phi ih => simp [evalFOLClone, ih]
  | ex phi ih => simp [evalFOLClone, ih]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro h
  have he : EquiExpressive L M zeroPreserving allOps := by
    intro k S
    constructor
    · intro _
      apply defines_all_of_false
      intro j
      exact ⟨.conn (m := 0) (fun _ => false) (Set.mem_univ _) Fin.elim0, fun _ => rfl⟩
    · intro _
      apply defines_all_of_false
      intro j
      exact ⟨.conn (m := 0) (fun _ => false) rfl Fin.elim0, fun _ => rfl⟩
  have hm := (h L M zeroPreserving allOps selfDual selfDual zeroPreserving_clone
    allOps_clone selfDual_clone selfDual_clone he (fun _ _ => Iff.rfl)).1
  have hnot : (fun x : Fin 1 → Bool => !(x 0)) ∈ cloneMeet allOps selfDual 1 := by
    refine ⟨Set.mem_univ _, ?_⟩
    intro x
    rfl
  have hempty : IsFOLCloneDefinable L M (cloneMeet allOps selfDual) (∅ : Set (Fin 0 → M)) := by
    refine ⟨.conn (fun x : Fin 1 → Bool => !(x 0)) hnot (fun _ => truth), fun v => ?_⟩
    change v ∈ (∅ : Set (Fin 0 → M)) ↔
      (!(evalFOLClone (truth (C := cloneMeet allOps selfDual)) v)) = true
    simp [eval_truth]
  obtain ⟨phi, hphi⟩ := (hm 0 ∅).mpr hempty
  exact (hphi Fin.elim0).mpr (eval_meet_true phi Fin.elim0)

end
