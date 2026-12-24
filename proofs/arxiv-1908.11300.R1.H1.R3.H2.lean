import OMAReductions.R_arxiv_1908_11300_R1_H1_R3
import Mathlib

-- Credit: @longvvy

/-!
# Graceful difference labelings for long odd circuits

We give a marked pentagon construction for every count from five onwards,
then stretch the marked edges to attain the prescribed lengths.

The permutation and lengthening arguments are adapted from @Andyi955,
reductions/arxiv-1908.11300.R2.lean in lefttosolve2/open-math-agents.
The finite verifier and the underlying two-group pentagon patterns are
from the same author's proofs/arxiv-1908.11300.R2.H3.lean. Here we isolate
the case without triangles, give a direct cover by count progressions,
and supply separate witnesses for the six exceptional counts.
-/

namespace LongOddCircuits

open Classical
open OMA.S_arxiv_1908_11300
lemma card_vert_eq_sum (ks : List ℕ) :
    Fintype.card (Vert ks) = ks.sum := by
  simp [Vert, Fintype.card_sigma, Fin.sum_univ_def]
def HasCycleGDL (ks : List ℕ) : Prop :=
  ∃ f : Vert ks ≃ Fin ks.sum,
    Function.Injective fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)
lemma hasCycleGDL_iff_hasGDL (ks : List ℕ) : HasCycleGDL ks ↔ HasGDL ks := by
  have hc : Fintype.card (Vert ks) = ks.sum := card_vert_eq_sum ks
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc.symm), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h
  · rintro ⟨f, hf⟩
    refine ⟨f.trans (finCongr hc), ?_⟩
    intro v₁ v₂ h
    apply hf
    simpa [finCongr] using h
lemma vertEquivOfPerm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Vert ks₁ ≃ Vert ks₂, ∀ v, e (next v) = next (e v) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let toF : Vert (x :: l₁) → Vert (x :: l₂) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₁)[i] → Vert (x :: l₂))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    let invF : Vert (x :: l₂) → Vert (x :: l₁) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: l₂)[i] → Vert (x :: l₁))
        (fun j => ⟨⟨0, by simp⟩, j⟩)
        (fun i' j => let p := e.symm ⟨i', j⟩; ⟨p.1.succ, p.2⟩) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e ⟨i', j⟩).1, (e ⟨i', j⟩).2⟩ : Vert l₂) = e ⟨i', j⟩ := rfl
          rw [h1, Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩) ?_ ?_ i j
        · intro j; rfl
        · intro i' j
          simp only [toF, invF, Fin.cases_succ]
          have h1 : (⟨(e.symm ⟨i', j⟩).1, (e.symm ⟨i', j⟩).2⟩ : Vert l₁) = e.symm ⟨i', j⟩ := rfl
          rw [h1, Equiv.apply_symm_apply]
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩)) ?_ ?_ i j
    · intro j; rfl
    · intro i' j
      have h1 := he ⟨i', j⟩
      simp only [toF, next, Fin.cases_succ] at h1 ⊢
      exact congrArg (fun p : Vert l₂ => (⟨p.1.succ, p.2⟩ : Vert (x :: l₂))) h1
  | @swap x y l =>
    let toF : Vert (y :: x :: l) → Vert (x :: y :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (y :: x :: l)[i] → Vert (x :: y :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (y :: x :: l)[i₁.succ] → Vert (x :: y :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    let invF : Vert (x :: y :: l) → Vert (y :: x :: l) := fun ⟨i, j⟩ =>
      Fin.cases (motive := fun i => Fin (x :: y :: l)[i] → Vert (y :: x :: l))
        (fun j => ⟨⟨1, by simp⟩, j⟩)
        (fun i₁ => Fin.cases (motive := fun i₁ => Fin (x :: y :: l)[i₁.succ] → Vert (y :: x :: l))
          (fun j => ⟨⟨0, by simp⟩, j⟩)
          (fun i₂ j => ⟨i₂.succ.succ, j⟩) i₁) i j
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, invF (toF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, invF (toF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
      right_inv := by
        rintro ⟨i, j⟩
        refine Fin.cases (motive := fun i => ∀ j, toF (invF ⟨i, j⟩) = ⟨i, j⟩)
          (fun _ => rfl)
          (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (invF ⟨i₁.succ, j⟩) = ⟨i₁.succ, j⟩)
            (fun _ => rfl) (fun _ _ => rfl) i₁) i j
    }, ?_⟩
    rintro ⟨i, j⟩
    refine Fin.cases (motive := fun i => ∀ j, toF (next ⟨i, j⟩) = next (toF ⟨i, j⟩))
      (fun _ => rfl)
      (fun i₁ => Fin.cases (motive := fun i₁ => ∀ j, toF (next ⟨i₁.succ, j⟩) = next (toF ⟨i₁.succ, j⟩))
        (fun _ => rfl) (fun _ _ => rfl) i₁) i j
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun v => by simp [he₁, he₂]⟩
lemma hasCycleGDL_of_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    HasCycleGDL ks₁ → HasCycleGDL ks₂ := by
  rintro ⟨f, hf⟩
  rcases vertEquivOfPerm hp with ⟨e, he⟩
  have hs : ks₁.sum = ks₂.sum := hp.sum_eq
  refine ⟨e.symm.trans (f.trans (finCongr hs)), ?_⟩
  intro v₁ v₂ h
  have h1 : ∀ v, e.symm (next v) = next (e.symm v) := by
    intro v; apply e.injective; simp [he]
  have hf_eq : ((f (next (e.symm v₁)) : ℕ) : ℤ) - (f (e.symm v₁) : ℕ) =
               ((f (next (e.symm v₂)) : ℕ) : ℤ) - (f (e.symm v₂) : ℕ) := by
    simpa [h1, finCongr] using h
  exact e.symm.injective (hf hf_eq)
def HasStateU (ks_free ks_act : List ℕ) : Prop :=
  ∃ (h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i])
    (f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum),
    Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
    ∀ i : Fin ks_act.length,
      let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
      have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
        simpa [idx, List.getElem_append_right] using h2 i
      (f ⟨idx, ⟨0, by omega⟩⟩ : ℕ) = i.1 ∧
      (f ⟨idx, ⟨1, by omega⟩⟩ : ℕ) = (ks_free ++ ks_act).sum - 2 - i.1
lemma finRotate_val_eq (n : ℕ) (x : Fin n) :
    (finRotate n x : ℕ) = if x.1 + 1 < n then x.1 + 1 else 0 := by
  rcases n with _ | m
  · exact Fin.elim0 x
  · by_cases h : x.1 + 1 < m + 1
    · rw [if_pos h]
      simp only [finRotate_apply, Fin.val_add, Fin.val_one']
      rcases m with _ | m'
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < m' + 2), Nat.mod_eq_of_lt h]
    · rw [if_neg h]
      have heq : x = Fin.last m := by ext; simp [Fin.last]; omega
      subst heq
      simp [finRotate_apply]
def checkCycleArcs (M first cur : ℕ) (rest : List ℕ) (vm dm : ℕ) : Option (ℕ × ℕ) :=
  if cur ≥ M || vm.testBit cur then none
  else
    let vm' := vm ||| (1 <<< cur)
    match rest with
    | [] =>
      let di := first + M - cur
      if dm.testBit di then none else some (vm', dm ||| (1 <<< di))
    | nxt :: tl =>
      let di := nxt + M - cur
      if dm.testBit di then none
      else checkCycleArcs M first nxt tl vm' (dm ||| (1 <<< di))
def checkAllCycles (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ) : Bool :=
  match cs with
  | [] => true
  | [] :: _ => false
  | (h :: t) :: rest =>
    match checkCycleArcs M h h t vm dm with
    | none => false
    | some (vm', dm') => checkAllCycles M rest vm' dm'
def verifyTableBool (M : ℕ) (cs : List (List ℕ)) : Bool :=
  (cs.map List.length).sum == M && checkAllCycles M cs 0 0
def checkStateUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  let act := cs.drop (cs.length - k)
  k ≤ cs.length &&
  (List.range k).all fun i =>
    match act[i]? with
    | some (a :: b :: _) => a == i && b == M - 2 - i
    | _ => false
def verifyTableUBool (M k : ℕ) (cs : List (List ℕ)) : Bool :=
  verifyTableBool M cs && checkStateUBool M k cs
lemma testBit_or_shiftLeft (m a b : ℕ) :
    (m ||| (1 <<< a)).testBit b = (m.testBit b || decide (a = b)) := by
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hlt : a ≤ b
    · have hne : b - a ≠ 0 := by omega
      have htb : Nat.testBit 1 (b - a) = false := by
        cases h1 : Nat.testBit 1 (b - a)
        · rfl
        · exfalso; exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
      simp [h, hlt, htb]
    · simp [h, hlt]
def cycleArcPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | h :: t => go h h t
where
  go (first cur : ℕ) : List ℕ → List (ℕ × ℕ)
    | [] => [(cur, first)]
    | nxt :: tl => (cur, nxt) :: go first nxt tl
lemma checkCycleArcs_sound (M first cur : ℕ) (rest : List ℕ) (vm dm vm' dm' : ℕ)
    (hok : checkCycleArcs M first cur rest vm dm = some (vm', dm')) :
    (∀ b, vm.testBit b = true → vm'.testBit b = true) ∧
    (∀ b, dm.testBit b = true → dm'.testBit b = true) ∧
    (∀ p ∈ cycleArcPairs.go first cur rest,
      p.1 < M ∧ vm.testBit p.1 = false ∧ vm'.testBit p.1 = true ∧
      dm.testBit (p.2 + M - p.1) = false ∧ dm'.testBit (p.2 + M - p.1) = true) ∧
    ((cycleArcPairs.go first cur rest).map Prod.fst).Nodup ∧
    ((cycleArcPairs.go first cur rest).map (fun p => p.2 + M - p.1)).Nodup := by
  induction rest generalizing cur vm dm with
  | nil =>
    unfold checkCycleArcs at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    split_ifs at hok with h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    push Not at h1
    have hlt : cur < M := by omega
    have hvm : vm.testBit cur = false := by cases h : vm.testBit cur <;> simp_all
    have hdm : dm.testBit (first + M - cur) = false := by
      cases h : dm.testBit (first + M - cur) <;> simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb; rw [testBit_or_shiftLeft, hb]; rfl
    · intro b hb; rw [testBit_or_shiftLeft, hb]; rfl
    · intro p hp
      simp only [cycleArcPairs.go, List.mem_singleton] at hp
      subst hp
      refine ⟨hlt, hvm, ?_, hdm, ?_⟩
      · rw [testBit_or_shiftLeft]; simp
      · rw [testBit_or_shiftLeft]; simp
    · simp [cycleArcPairs.go]
    · simp [cycleArcPairs.go]
  | cons nxt tl ih =>
    unfold checkCycleArcs at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
    split_ifs at hok with h1 h2
    push Not at h1
    have hlt : cur < M := by omega
    have hvm : vm.testBit cur = false := by cases h : vm.testBit cur <;> simp_all
    have hdm : dm.testBit (nxt + M - cur) = false := by
      cases h : dm.testBit (nxt + M - cur) <;> simp_all
    rcases ih nxt (vm ||| (1 <<< cur)) (dm ||| (1 <<< (nxt + M - cur))) hok with
      ⟨hvm_mono, hdm_mono, hmem, hnd_v, hnd_d⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb; apply hvm_mono; rw [testBit_or_shiftLeft, hb]; rfl
    · intro b hb; apply hdm_mono; rw [testBit_or_shiftLeft, hb]; rfl
    · intro p hp
      simp only [cycleArcPairs.go, List.mem_cons] at hp
      rcases hp with rfl | hp
      · refine ⟨hlt, hvm, hvm_mono _ (by rw [testBit_or_shiftLeft]; simp),
                hdm, hdm_mono _ (by rw [testBit_or_shiftLeft]; simp)⟩
      · rcases hmem p hp with ⟨hp1, hpv0, hpv1, hpd0, hpd1⟩
        refine ⟨hp1, ?_, hpv1, ?_, hpd1⟩
        · rw [testBit_or_shiftLeft] at hpv0; simpa using (Bool.or_eq_false_iff.mp hpv0).1
        · rw [testBit_or_shiftLeft] at hpd0; simpa using (Bool.or_eq_false_iff.mp hpd0).1
    · simp only [cycleArcPairs.go, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_v⟩
      intro hmem_cur
      rw [List.mem_map] at hmem_cur
      rcases hmem_cur with ⟨p, hp, rfl⟩
      have := (hmem p hp).2.1
      rw [testBit_or_shiftLeft] at this
      simp at this
    · simp only [cycleArcPairs.go, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_d⟩
      intro hmem_d
      rw [List.mem_map] at hmem_d
      rcases hmem_d with ⟨p, hp, hpeq⟩
      have := (hmem p hp).2.2.2.1
      rw [hpeq, testBit_or_shiftLeft] at this
      simp at this
lemma checkAllCycles_sound (M : ℕ) (cs : List (List ℕ)) (vm dm : ℕ)
    (hok : checkAllCycles M cs vm dm = true) :
    (∀ c ∈ cs, c ≠ []) ∧
    (∀ p ∈ cs.flatMap cycleArcPairs, p.1 < M ∧ vm.testBit p.1 = false ∧ dm.testBit (p.2 + M - p.1) = false) ∧
    ((cs.flatMap cycleArcPairs).map Prod.fst).Nodup ∧
    ((cs.flatMap cycleArcPairs).map (fun p => p.2 + M - p.1)).Nodup := by
  induction cs generalizing vm dm with
  | nil => simp
  | cons c rest ih =>
    cases c with
    | nil => simp [checkAllCycles] at hok
    | cons h t =>
      simp only [checkAllCycles] at hok
      cases hca : checkCycleArcs M h h t vm dm with
      | none => simp [hca] at hok
      | some vd =>
        rcases vd with ⟨vm', dm'⟩
        simp only [hca] at hok
        rcases checkCycleArcs_sound M h h t vm dm vm' dm' hca with
          ⟨hvm_m, hdm_m, hmem1, hndv1, hndd1⟩
        rcases ih vm' dm' hok with ⟨hne2, hmem2, hndv2, hndd2⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.cons_ne_nil _ _
          · exact hne2 x hx
        · intro p hp
          simp only [List.flatMap_cons, List.mem_append, cycleArcPairs] at hp
          rcases hp with hp | hp
          · rcases hmem1 p hp with ⟨h1, h2, _, h4, _⟩
            exact ⟨h1, h2, h4⟩
          · rcases hmem2 p hp with ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, ?_⟩
            · cases hv : vm.testBit p.1
              · rfl
              · exact absurd (hvm_m _ hv) (by simp [h2])
            · cases hd : dm.testBit (p.2 + M - p.1)
              · rfl
              · exact absurd (hdm_m _ hd) (by simp [h3])
        · simp only [List.flatMap_cons, List.map_append, List.nodup_append, cycleArcPairs]
          refine ⟨hndv1, hndv2, ?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1, hp1, rfl⟩
          rcases hy2 with ⟨p2, hp2, hp12⟩
          have h1 := (hmem1 p1 hp1).2.2.1
          have h2 := (hmem2 p2 hp2).2.1
          rw [hp12] at h2
          simp [h1] at h2
        · simp only [List.flatMap_cons, List.map_append, List.nodup_append, cycleArcPairs]
          refine ⟨hndd1, hndd2, ?_⟩
          intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1 hy2
          rcases hx1 with ⟨p1, hp1, rfl⟩
          rcases hy2 with ⟨p2, hp2, hp12⟩
          have h1 := (hmem1 p1 hp1).2.2.2.2
          have h2 := (hmem2 p2 hp2).2.2
          rw [hp12] at h2
          simp [h1] at h2
lemma cycleArcPairs_go_length (first cur : ℕ) (rest : List ℕ) :
    (cycleArcPairs.go first cur rest).length = rest.length + 1 := by
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt tl ih => simp [cycleArcPairs.go, ih]
lemma cycleArcPairs_length (c : List ℕ) :
    (cycleArcPairs c).length = c.length := by
  cases c with
  | nil => rfl
  | cons h t => simp [cycleArcPairs, cycleArcPairs_go_length]
lemma cycleArcPairs_go_getElem (first cur : ℕ) (rest : List ℕ) (j : ℕ) (hj : j < rest.length + 1) :
    (cycleArcPairs.go first cur rest)[j]'(by rw [cycleArcPairs_go_length]; exact hj) =
    ((cur :: rest)[j]'(by simpa using hj),
     if hlt : j + 1 < rest.length + 1 then (cur :: rest)[j + 1]'(by simpa using hlt) else first) := by
  induction rest generalizing cur j with
  | nil =>
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [cycleArcPairs.go]
  | cons nxt tl ih =>
    cases j with
    | zero => simp [cycleArcPairs.go]
    | succ j' =>
      have hj' : j' < tl.length + 1 := by simp at hj; omega
      simp only [cycleArcPairs.go, List.getElem_cons_succ]
      rw [ih nxt j' hj']
      by_cases hlt : j' + 1 < tl.length + 1
      · have hlt2 : j' + 1 + 1 < (nxt :: tl).length + 1 := by simp; omega
        rw [dif_pos hlt, dif_pos hlt2]
        rfl
      · have hlt2 : ¬ (j' + 1 + 1 < (nxt :: tl).length + 1) := by simp; omega
        rw [dif_neg hlt, dif_neg hlt2]
lemma cycleArcPairs_getElem (cyc : List ℕ) (j : ℕ) (hj : j < cyc.length) :
    (cycleArcPairs cyc)[j]'(by rw [cycleArcPairs_length]; exact hj) =
    (cyc[j], cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))) := by
  cases cyc with
  | nil => simp at hj
  | cons h t =>
    simp only [cycleArcPairs]
    rw [cycleArcPairs_go_getElem h h t j (by simpa using hj)]
    congr 1
    by_cases hlt : j + 1 < t.length + 1
    · have hmod : (j + 1) % (t.length + 1) = j + 1 := Nat.mod_eq_of_lt hlt
      simp [hlt, hmod]
    · have heq : j + 1 = t.length + 1 := by simp at hj ⊢; omega
      have hmod : (j + 1) % (t.length + 1) = 0 := by rw [heq, Nat.mod_self]
      simp [hlt, hmod]
lemma gdl_of_verifyTableBool (M : ℕ) (cs : List (List ℕ))
    (hok : verifyTableBool M cs = true) :
    ∃ (_hsum : (cs.map List.length).sum = M)
      (f : Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum),
      Function.Injective (fun v => ((f (next v) : ℕ) : ℤ) - (f v : ℕ)) ∧
      ∀ v : Vert (cs.map List.length),
        (f v : ℕ) = (cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) := by
  unfold verifyTableBool at hok
  rw [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hsum, hall⟩
  rcases checkAllCycles_sound M cs 0 0 hall with ⟨hne, hmem, hndv, hndd⟩
  let pairs := cs.flatMap cycleArcPairs
  have hplen : pairs.length = (cs.map List.length).sum := by
    simp [pairs, List.length_flatMap, cycleArcPairs_length]
  have hflat_get : ∀ (i : ℕ) (hi : i < cs.length) (j : ℕ) (hj : j < cs[i].length),
      ∃ (pidx : ℕ) (hpidx : pidx < pairs.length),
        pidx = ((cs.take i).map List.length).sum + j ∧
        pairs[pidx]'hpidx = (cs[i][j], cs[i][(j + 1) % cs[i].length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi j hj
    have hsplit : cs = cs.take i ++ cs[i] :: cs.drop (i + 1) := by
      have h1 : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [← h1, List.take_append_drop]
    have hlt_p : ((cs.take i).map List.length).sum + j < pairs.length := by
      rw [hplen]
      conv_rhs => rw [hsplit]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    refine ⟨((cs.take i).map List.length).sum + j, hlt_p, rfl, ?_⟩
    have htake_len : ((cs.take i).flatMap cycleArcPairs).length = ((cs.take i).map List.length).sum := by
      simp [List.length_flatMap, cycleArcPairs_length]
    have hp_eq : pairs = (cs.take i).flatMap cycleArcPairs ++
        (cycleArcPairs cs[i] ++ (cs.drop (i + 1)).flatMap cycleArcPairs) := by
      dsimp [pairs]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hle_t : ((cs.take i).flatMap cycleArcPairs).length ≤ ((cs.take i).map List.length).sum + j := by
      rw [htake_len]; omega
    have hsub_t : ((cs.take i).map List.length).sum + j - ((cs.take i).flatMap cycleArcPairs).length = j := by
      rw [htake_len]; omega
    have hget1 : pairs[((cs.take i).map List.length).sum + j]'hlt_p =
        (cycleArcPairs cs[i] ++ (cs.drop (i + 1)).flatMap cycleArcPairs)[j]'(by
          rw [List.length_append, cycleArcPairs_length]; omega) := by
      simp only [hp_eq]
      rw [List.getElem_append_right hle_t]
      simp only [hsub_t]
    rw [hget1, List.getElem_append_left (by rw [cycleArcPairs_length]; exact hj)]
    exact cycleArcPairs_getElem cs[i] j hj
  have hpidx_inj : ∀ v₁ v₂ : Vert (cs.map List.length),
      ((cs.take v₁.1.1).map List.length).sum + v₁.2.1 =
      ((cs.take v₂.1.1).map List.length).sum + v₂.2.1 → v₁ = v₂ := by
    rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
    dsimp only at heq
    have hi₁' : i₁ < cs.length := by simpa using hi₁
    have hi₂' : i₂ < cs.length := by simpa using hi₂
    have hj₁' : j₁ < cs[i₁].length := by simpa using hj₁
    have hj₂' : j₂ < cs[i₂].length := by simpa using hj₂
    have hmono : ∀ (a b : ℕ) (hab : a < b) (hb : b < cs.length),
        ((cs.take a).map List.length).sum + (cs[a]'(by omega)).length ≤ ((cs.take b).map List.length).sum := by
      intro a b hab hb
      have ha : a < cs.length := by omega
      have h1 : (cs.take b) = cs.take a ++ cs[a]'ha :: (cs.drop (a + 1)).take (b - a - 1) := by
        have htake_add : cs.take b = cs.take a ++ (cs.drop a).take (b - a) := by
          have hb_eq : b = a + (b - a) := by omega
          conv_lhs => rw [hb_eq, List.take_add]
        rw [htake_add]
        congr 1
        have hdrop : cs.drop a = cs[a]'ha :: cs.drop (a + 1) := List.drop_eq_getElem_cons ha
        rw [hdrop]
        cases hba : b - a with
        | zero => omega
        | succ d => rfl
      rw [h1]; simp
    by_cases hlt : i₁ < i₂
    · have := hmono i₁ i₂ hlt hi₂'; omega
    · by_cases hgt : i₂ < i₁
      · have := hmono i₂ i₁ hgt hi₁'; omega
      · have hi : i₁ = i₂ := by omega
        subst hi
        have hj : j₁ = j₂ := by omega
        subst hj; rfl
  have hg_lt : ∀ v : Vert (cs.map List.length),
      (cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2) < (cs.map List.length).sum := by
    intro v
    rcases hflat_get v.1.1 (by simpa using v.1.2) v.2.1 (by simpa using v.2.2) with ⟨pidx, hpidx, _, hpeq⟩
    have hpm : pairs[pidx]'hpidx ∈ pairs := List.getElem_mem hpidx
    have h1 := (hmem _ hpm).1
    rw [hpeq] at h1
    omega
  let g : Vert (cs.map List.length) → Fin (cs.map List.length).sum :=
    fun v => ⟨(cs[v.1.1]'(by simpa using v.1.2))[v.2.1]'(by simpa using v.2.2), hg_lt v⟩
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hgv
    rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁, hp₁, he₁, hpe₁⟩
    rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂, hp₂, he₂, hpe₂⟩
    have hfst : (pairs.map Prod.fst)[p₁]'(by simpa using hp₁) = (pairs.map Prod.fst)[p₂]'(by simpa using hp₂) := by
      simp only [List.getElem_map, hpe₁, hpe₂]
      exact congrArg Fin.val hgv
    have hp12 : p₁ = p₂ := (List.Nodup.getElem_inj_iff hndv).mp hfst
    exact hpidx_inj v₁ v₂ (by omega)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by rw [card_vert_eq_sum, Fintype.card_fin]⟩
  let f : Vert (cs.map List.length) ≃ Fin (cs.map List.length).sum := Equiv.ofBijective g hg_bij
  refine ⟨hsum, f, ?_, fun v => rfl⟩
  intro v₁ v₂ hdiff
  have hnext_val : ∀ v : Vert (cs.map List.length),
      (f (next v) : ℕ) = (cs[v.1.1]'(by simpa using v.1.2))[(v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length]'(Nat.mod_lt _ (by
        have := v.2.2; simp at this; omega)) := by
    intro v
    simp only [f, Equiv.ofBijective_apply, g, next]
    have hfr := finRotate_val_eq (cs.map List.length)[v.1] v.2
    congr 1
    by_cases hlt : v.2.1 + 1 < (cs[v.1.1]'(by simpa using v.1.2)).length
    · have hmod : (v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length = v.2.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hfr, hmod]; split_ifs <;> simp_all
    · have heq : v.2.1 + 1 = (cs[v.1.1]'(by simpa using v.1.2)).length := by have := v.2.2; simp at this; omega
      have hmod : (v.2.1 + 1) % (cs[v.1.1]'(by simpa using v.1.2)).length = 0 := by rw [heq, Nat.mod_self]
      rw [hfr, hmod]; split_ifs <;> simp_all
  rcases hflat_get v₁.1.1 (by simpa using v₁.1.2) v₁.2.1 (by simpa using v₁.2.2) with ⟨p₁, hp₁, he₁, hpe₁⟩
  rcases hflat_get v₂.1.1 (by simpa using v₂.1.2) v₂.2.1 (by simpa using v₂.2.2) with ⟨p₂, hp₂, he₂, hpe₂⟩
  have hdeq : (pairs.map (fun p => p.2 + M - p.1))[p₁]'(by simpa using hp₁) =
              (pairs.map (fun p => p.2 + M - p.1))[p₂]'(by simpa using hp₂) := by
    simp only [List.getElem_map, hpe₁, hpe₂]
    dsimp only at hdiff
    rw [hnext_val v₁, hnext_val v₂] at hdiff
    have h1 := hg_lt v₁; have h2 := hg_lt v₂
    simp only [f, Equiv.ofBijective_apply, g] at hdiff
    omega
  have hp12 : p₁ = p₂ := (List.Nodup.getElem_inj_iff hndd).mp hdeq
  exact hpidx_inj v₁ v₂ (by omega)
lemma hasCycleGDL_of_verifyTableBool (ks : List ℕ) (cs : List (List ℕ))
    (hlen : cs.map List.length = ks) (hok : verifyTableBool ks.sum cs = true) :
    HasCycleGDL ks := by
  subst hlen
  rcases gdl_of_verifyTableBool (cs.map List.length).sum cs hok with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩
lemma hasStateU_of_verifyTableUBool (ks_free ks_act : List ℕ) (cs : List (List ℕ))
    (hlen : cs.map List.length = ks_free ++ ks_act)
    (hok : verifyTableUBool (ks_free ++ ks_act).sum ks_act.length cs = true) :
    HasStateU ks_free ks_act := by
  unfold verifyTableUBool at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hvt, hsu⟩
  rcases gdl_of_verifyTableBool (ks_free ++ ks_act).sum cs hvt with ⟨hsum, f0, hf0_inj, hf0_eq⟩
  unfold checkStateUBool at hsu
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsu
  rcases hsu with ⟨hk_le, hall_u⟩
  have hclen : cs.length = ks_free.length + ks_act.length := by
    have := congrArg List.length hlen; simpa using this
  have hdrop_eq : cs.length - ks_act.length = ks_free.length := by omega
  have hact_check : ∀ i : Fin ks_act.length,
      ∃ (h2i : 2 ≤ ks_act[i]) (hlt : ks_free.length + i.1 < cs.length)
        (h0 : 0 < (cs[ks_free.length + i.1]'hlt).length)
        (h1 : 1 < (cs[ks_free.length + i.1]'hlt).length),
        (cs[ks_free.length + i.1]'hlt)[0]'h0 = i.1 ∧
        (cs[ks_free.length + i.1]'hlt)[1]'h1 = (ks_free ++ ks_act).sum - 2 - i.1 := by
    intro i
    have hlt : ks_free.length + i.1 < cs.length := by omega
    have hi_chk := hall_u i.1 (List.mem_range.mpr i.2)
    rw [hdrop_eq] at hi_chk
    have hget : (cs.drop ks_free.length)[i.1]? = some (cs[ks_free.length + i.1]'hlt) := by
      simp [List.getElem?_drop]
    rw [hget] at hi_chk
    have hlen_i : (cs[ks_free.length + i.1]'hlt).length = ks_act[i] := by
      have h1 : (cs.map List.length)[ks_free.length + i.1]'(by simpa using hlt) =
          (ks_free ++ ks_act)[ks_free.length + i.1]'(by simp) := by
        simp only [hlen]
      simp only [List.getElem_map, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h1
      exact h1
    cases hc : cs[ks_free.length + i.1]'hlt with
    | nil => simp [hc] at hi_chk
    | cons a tl =>
      cases tl with
      | nil => simp [hc] at hi_chk
      | cons b tl2 =>
        simp only [hc, Bool.and_eq_true, beq_iff_eq] at hi_chk
        have hlen_ge : 2 ≤ ks_act[i] := by rw [← hlen_i, hc]; simp
        refine ⟨hlen_ge, hlt, by rw [hc]; simp, by rw [hc]; simp, ?_, ?_⟩
        · simp [hc, hi_chk.1]
        · simp [hc, hi_chk.2]
  have h2 : ∀ i : Fin ks_act.length, 2 ≤ ks_act[i] := fun i => (hact_check i).1
  have hcast : ∀ l₁ l₂ : List ℕ, l₁ = l₂ →
      ∃ e : Vert l₁ ≃ Vert l₂, (∀ v, e (next v) = next (e v)) ∧
        ∀ v : Vert l₂, (e.symm v).1.1 = v.1.1 ∧ (e.symm v).2.1 = v.2.1 := by
    rintro l _ rfl
    exact ⟨Equiv.refl _, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  rcases hcast (cs.map List.length) (ks_free ++ ks_act) hlen with ⟨e, he, he_idx⟩
  let f : Vert (ks_free ++ ks_act) ≃ Fin (ks_free ++ ks_act).sum :=
    e.symm.trans (f0.trans (finCongr (congrArg List.sum hlen)))
  refine ⟨h2, f, ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have h1 : ∀ v, e.symm (next v) = next (e.symm v) := fun v => by apply e.injective; simp [he]
    have hdiff' : ((f0 (next (e.symm v₁)) : ℕ) : ℤ) - (f0 (e.symm v₁) : ℕ) =
                  ((f0 (next (e.symm v₂)) : ℕ) : ℤ) - (f0 (e.symm v₂) : ℕ) := by
      simpa [f, h1, finCongr] using hdiff
    exact e.symm.injective (hf0_inj hdiff')
  · intro i
    rcases hact_check i with ⟨_, hlt, h0, h1, ha0, ha1⟩
    let idx : Fin (ks_free ++ ks_act).length := ⟨ks_free.length + i.1, by simp⟩
    have hgt : 2 ≤ (ks_free ++ ks_act)[idx] := by
      simpa [idx, List.getElem_append_right] using h2 i
    constructor
    · simp only [f, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [hf0_eq]
      rcases he_idx ⟨idx, ⟨0, by omega⟩⟩ with ⟨hi_eq, hj_eq⟩
      simp only [idx] at hi_eq hj_eq
      simp only [hi_eq, hj_eq]
      exact ha0
    · simp only [f, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      rw [hf0_eq]
      rcases he_idx ⟨idx, ⟨1, by omega⟩⟩ with ⟨hi_eq, hj_eq⟩
      simp only [idx] at hi_eq hj_eq
      simp only [hi_eq, hj_eq]
      exact ha1
lemma getElem_cons_zero_of_eq {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i = 0) : (a :: l)[i]'hi = a := by
  subst h0; rfl
lemma getElem_cons_succ_of_ne {α : Type*} (a : α) (l : List α) (i : ℕ)
    (hi : i < (a :: l).length) (h0 : i ≠ 0) :
    (a :: l)[i]'hi = l[i - 1]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n => rfl
lemma getElem_cons2_of_ge2 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (a :: b :: l)[i]'hi = l[i - 2]'(by simp at hi; omega) := by
  cases i with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => rfl
lemma getElem_cons2_of_eq1 {α : Type*} (a b : α) (l : List α) (i : ℕ)
    (hi : i < (a :: b :: l).length) (h1 : i = 1) :
    (a :: b :: l)[i]'hi = b := by
  subst h1; rfl
lemma vert_ext {ks : List ℕ} {a b : Vert ks} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) :
    a = b := by
  rcases a with ⟨⟨c₁, hc₁⟩, ⟨p₁, hp₁⟩⟩
  rcases b with ⟨⟨c₂, hc₂⟩, ⟨p₂, hp₂⟩⟩
  dsimp only at h1 h2
  subst h1; subst h2; rfl

private lemma list_getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma list_sum_map_add_const (l : List ℕ) (c : ℕ) :
    (l.map (· + c)).sum = l.sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma dropWhile_head_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (z : α) (tl : List α), l.dropWhile p = z :: tl → p z = false := by
  intro l
  induction l with
  | nil => intro _ _ h; simp at h
  | cons a as ih =>
    intro z tl h
    simp only [List.dropWhile_cons] at h
    cases hp : p a
    · simp only [hp] at h; cases h; exact hp
    · simp only [hp] at h; exact ih z tl h

private lemma length_takeWhile_le_self {α : Type*} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length ≤ l.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := l))
  simp only [List.length_append] at h; omega

private lemma hasStateU_toGDL {ks_free ks_act : List ℕ} (hU : HasStateU ks_free ks_act) :
    HasCycleGDL (ks_free ++ ks_act) := by
  rcases hU with ⟨_, f, hf, _⟩
  exact ⟨f, hf⟩

-- ============================================================================
-- 2.1. Theorem U: Freeze tail + Single Layer + Full Lengthening Induction
-- ============================================================================

/-- Move the rightmost active cycles `ks_z` to `ks_free` without relabeling any vertex. -/
private lemma hasStateU_freeze_right {ks_free ks_q ks_z : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_z)) :
    HasStateU (ks_free ++ ks_z) ks_q := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  have h2q : ∀ i : Fin ks_q.length, 2 ≤ ks_q[i] := fun i => by
    have h := h2 ⟨i.1, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left i.2] at h ⊢
    exact h
  have hsum : ((ks_free ++ ks_z) ++ ks_q).sum = (ks_free ++ (ks_q ++ ks_z)).sum := by
    simp; omega
  let nf := ks_free.length
  let nq := ks_q.length
  let nz := ks_z.length
  let idxVal : ℕ → ℕ := fun c =>
    if c < nf then c else if c < nf + nz then c + nq else c - nz
  have hidx_lt : ∀ c < ((ks_free ++ ks_z) ++ ks_q).length,
      idxVal c < (ks_free ++ (ks_q ++ ks_z)).length := by
    intro c hc
    simp only [List.length_append] at hc ⊢
    dsimp only [idxVal]; split_ifs <;> omega
  let idxMap : Fin ((ks_free ++ ks_z) ++ ks_q).length → Fin (ks_free ++ (ks_q ++ ks_z)).length :=
    fun c => ⟨idxVal c.1, hidx_lt c.1 c.2⟩
  have hlen_eq : ∀ c : Fin ((ks_free ++ ks_z) ++ ks_q).length,
      ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 =
      (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) := by
    intro c
    have hc := c.2
    simp only [List.length_append] at hc
    by_cases h1 : c.1 < nf
    · have hval : idxVal c.1 = c.1 := by dsimp only [idxVal]; rw [if_pos h1]
      have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_free[c.1]'h1 := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) = ks_free[c.1]'h1 := by
        have hlt1 : c.1 < (ks_free ++ (ks_q ++ ks_z)).length := by simp; omega
        rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval, List.getElem_append_left h1]
      exact hl.trans hr.symm
    · by_cases h2c : c.1 < nf + nz
      · have hval : idxVal c.1 = c.1 + nq := by dsimp only [idxVal]; rw [if_neg h1, if_pos h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_z[c.1 - nf]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)]
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_z[c.1 - nf]'(by omega) := by
          have hlt1 : c.1 + nq < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 + nq := by dsimp only [nf, nq] at *; omega
          have hge2 : ks_q.length ≤ c.1 + nq - ks_free.length := by dsimp only [nf, nq] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_right hge2]
          exact list_getElem_eq_of_eq ks_z _ _ (by dsimp only [nf, nq]; omega)
        exact hl.trans hr.symm
      · have hval : idxVal c.1 = c.1 - nz := by dsimp only [idxVal]; rw [if_neg h1, if_neg h2c]
        have hl : ((ks_free ++ ks_z) ++ ks_q)[c.1]'c.2 = ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hge : (ks_free ++ ks_z).length ≤ c.1 := by
            simp only [List.length_append]; dsimp only [nf, nz] at *; omega
          rw [List.getElem_append_right hge]
          exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, nf, nz])
        have hr : (ks_free ++ (ks_q ++ ks_z))[idxVal c.1]'(hidx_lt c.1 c.2) =
            ks_q[c.1 - (nf + nz)]'(by omega) := by
          have hlt1 : c.1 - nz < (ks_free ++ (ks_q ++ ks_z)).length := by
            simp only [List.length_append]; dsimp only [nf, nq, nz] at *; omega
          have hge1 : ks_free.length ≤ c.1 - nz := by dsimp only [nf, nz] at *; omega
          have hlt2 : c.1 - nz - ks_free.length < ks_q.length := by dsimp only [nf, nq, nz] at *; omega
          rw [list_getElem_eq_of_eq _ (hidx_lt c.1 c.2) hlt1 hval,
            List.getElem_append_right hge1, List.getElem_append_left hlt2]
          exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf, nz]; omega)
        exact hl.trans hr.symm
  let vmap : Vert ((ks_free ++ ks_z) ++ ks_q) → Vert (ks_free ++ (ks_q ++ ks_z)) :=
    fun v => ⟨idxMap v.1, ⟨v.2.1, by
      have hv2 := v.2.2
      simp only [Fin.getElem_fin] at hv2 ⊢
      dsimp only [idxMap]
      rw [← hlen_eq v.1]; exact hv2⟩⟩
  have hvmap_inj : Function.Injective vmap := by
    intro v₁ v₂ heq
    have h1 : idxVal v₁.1.1 = idxVal v₂.1.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.1.1) heq
    have h2v : v₁.2.1 = v₂.2.1 :=
      congrArg (fun x : Vert (ks_free ++ (ks_q ++ ks_z)) => x.2.1) heq
    have hc1 := v₁.1.2; have hc2 := v₂.1.2
    simp only [List.length_append] at hc1 hc2
    dsimp only [idxVal] at h1
    have h1eq : v₁.1.1 = v₂.1.1 := by split_ifs at h1 <;> omega
    exact vert_ext h1eq h2v
  have hvmap_next : ∀ v, vmap (next v) = next (vmap v) := by
    intro v
    refine vert_ext (a := vmap (next v)) (b := next (vmap v)) rfl ?_
    dsimp only [vmap, next]
    simp only [finRotate_val_eq, Fin.getElem_fin, idxMap]
    by_cases hlt : v.2.1 + 1 < ((ks_free ++ ks_z) ++ ks_q)[v.1.1]'v.1.2
    · rw [if_pos hlt, if_pos (by rw [← hlen_eq v.1]; exact hlt)]
    · rw [if_neg hlt, if_neg (by rw [← hlen_eq v.1]; exact hlt)]
  have hcard : Fintype.card (Vert ((ks_free ++ ks_z) ++ ks_q)) =
      Fintype.card (Vert (ks_free ++ (ks_q ++ ks_z))) := by
    rw [card_vert_eq_sum, card_vert_eq_sum, hsum]
  let eVert : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Vert (ks_free ++ (ks_q ++ ks_z)) :=
    Equiv.ofBijective vmap ((Fintype.bijective_iff_injective_and_card vmap).mpr ⟨hvmap_inj, hcard⟩)
  let f' : Vert ((ks_free ++ ks_z) ++ ks_q) ≃ Fin ((ks_free ++ ks_z) ++ ks_q).sum :=
    eVert.trans (f.trans (finCongr hsum.symm))
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : ((f (next (vmap v₁)) : ℕ) : ℤ) - (f (vmap v₁) : ℕ) =
                  ((f (next (vmap v₂)) : ℕ) : ℤ) - (f (vmap v₂) : ℕ) := by
      simp only [f', Equiv.trans_apply, eVert, Equiv.ofBijective_apply, finCongr_apply,
        Fin.val_cast, hvmap_next] at hdiff
      exact hdiff
    exact hvmap_inj (hf_inj hdiff')
  · intro i
    have hact_i := hact ⟨i.1, by simp; omega⟩
    let cnew : Fin ((ks_free ++ ks_z) ++ ks_q).length := ⟨(ks_free ++ ks_z).length + i.1, by simp; omega⟩
    let cold : Fin (ks_free ++ (ks_q ++ ks_z)).length := ⟨ks_free.length + i.1, by simp; omega⟩
    have hidx_val : idxVal cnew.1 = cold.1 := by
      dsimp only [idxVal, cnew, cold]
      have hn1 : ¬ ((ks_free ++ ks_z).length + i.1 < nf) := by simp only [List.length_append, nf]; omega
      have hn2 : ¬ ((ks_free ++ ks_z).length + i.1 < nf + nz) := by simp only [List.length_append]; omega
      rw [if_neg hn1, if_neg hn2]
      simp only [List.length_append, nz]; omega
    have h2_cnew : 2 ≤ ((ks_free ++ ks_z) ++ ks_q)[cnew] := by
      have hi := h2q i
      simp only [Fin.getElem_fin, cnew, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have h2_cold : 2 ≤ (ks_free ++ (ks_q ++ ks_z))[cold] := by
      have hi := h2 ⟨i.1, by simp; omega⟩
      simp only [Fin.getElem_fin, cold, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hi ⊢
      exact hi
    have hvm0 : vmap ⟨cnew, ⟨0, by omega⟩⟩ = ⟨cold, ⟨0, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    have hvm1 : vmap ⟨cnew, ⟨1, by omega⟩⟩ = ⟨cold, ⟨1, by omega⟩⟩ :=
      vert_ext hidx_val rfl
    constructor
    · change (f (vmap ⟨cnew, ⟨0, _⟩⟩) : ℕ) = i.1
      rw [hvm0]
      exact hact_i.1
    · change (f (vmap ⟨cnew, ⟨1, _⟩⟩) : ℕ) = ((ks_free ++ ks_z) ++ ks_q).sum - 2 - i.1
      rw [hvm1, hsum]
      exact hact_i.2

private lemma theorem_u_none_inj
    (M K nf nm nq c1 p1 L1 c2 p2 L2 g : ℕ)
    (hK : K = nm + 2 * nq) (hM : 2 * (nq + nm) ≤ M)
    (ha : (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ g = i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ g = M + K + nm + (nq - 1 - i)))
    (hb : (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ g = M + K + (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ g = 2 * nq + j) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ g = i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ g = M + 2 * K - 2 - i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ g = nq + i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ g = M + 2 * K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ g = M + K + nm + (nq - 1 - i))) :
    c1 = c2 ∧ (p1 = p2 ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2)) := by
  rcases ha with ⟨j1, hj1, hc1, hp1, hg1⟩ | ⟨j1, hj1, hc1, hp1, hg1⟩ |
    ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hc1, hp1, hg1⟩ |
    ⟨hnq1, hc1, hp1, hg1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hg1⟩ <;>
  rcases hb with ⟨j2, hj2, hc2, hp2, hg2⟩ | ⟨j2, hj2, hc2, hp2, hg2⟩ |
    ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hc2, hp2, hg2⟩ |
    ⟨hnq2, hc2, hp2, hg2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hg2⟩ <;> omega

private lemma theorem_u_arc_inj
    (M K k nf nm nq c1 p1 L1 c2 p2 L2 : ℕ) (d : ℤ)
    (hk : k = nq + nm) (hK : K = nm + 2 * nq) (hM : 2 * k ≤ M)
    (ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c1 = nf + j ∧ p1 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c1 = nf + nm + i ∧ p1 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 2 = L1 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c1 = nf + nm + i ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c1 = nf + nm ∧ p1 + 1 = L1 ∧ d = -((M : ℤ) + 2 * K - 1)))
    (hb : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 0 ∧ d = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 1 ∧ d = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
          (∃ j < nm, c2 = nf + j ∧ p2 = 2 ∧ d = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 0 ∧ d = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 1 ∧ d = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
          (∃ i < nq, c2 = nf + nm + i ∧ p2 = 2 ∧ d = (M : ℤ) + K - 2 - nq - 2 * i) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 2 = L2 ∧ d = (M : ℤ) + K - 1) ∨
          (∃ i < nq, 0 < i ∧ c2 = nf + nm + i ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
          (0 < nq ∧ c2 = nf + nm ∧ p2 + 1 = L2 ∧ d = -((M : ℤ) + 2 * K - 1))) :
    (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ d = (b : ℤ) - a) ∨
    (c1 = c2 ∧ (p1 = p2 ∨ (p1 + 2 = L1 ∧ p2 + 2 = L2) ∨ (p1 + 1 = L1 ∧ p2 + 1 = L2))) := by
  rcases ha with ⟨a1, b1, ha1, hb1, hge1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨j1, hj1, hc1, hp1, hd1⟩ | ⟨j1, hj1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hc1, hp1, hd1⟩ |
      ⟨i1, hi1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩ | ⟨i1, hi1, hpos1, hc1, hp1, hd1⟩ |
      ⟨hnq1, hc1, hp1, hd1⟩
  · exact Or.inl ⟨a1, b1, ha1, hb1, hge1, hd1⟩
  all_goals
    rcases hb with ⟨a2, b2, ha2, hb2, hge2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨j2, hj2, hc2, hp2, hd2⟩ | ⟨j2, hj2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hc2, hp2, hd2⟩ |
        ⟨i2, hi2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩ | ⟨i2, hi2, hpos2, hc2, hp2, hd2⟩ |
        ⟨hnq2, hc2, hp2, hd2⟩
    · exact Or.inl ⟨a2, b2, ha2, hb2, hge2, hd2⟩
    all_goals omega

set_option maxHeartbeats 800000 in
/-- **Theorem U (Single Layer):**
Given `HasStateU ks_free (ks_q ++ ks_m)`, lengthen every cycle in `ks_m` by `+2`
(freezing it into `ks_free`) and every cycle in `ks_q` by `+4` (preserving exact `HasStateU`!). -/
private lemma theorem_u_layer {ks_free ks_q ks_m : List ℕ}
    (hU : HasStateU ks_free (ks_q ++ ks_m)) :
    HasStateU (ks_free ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
  rcases hU with ⟨h2, f, hf_inj, hact⟩
  let nf := ks_free.length
  let nq := ks_q.length
  let nm := ks_m.length
  let k := nq + nm
  let K := nm + 2 * nq
  let M := (ks_free ++ (ks_q ++ ks_m)).sum
  let ks' := (ks_free ++ ks_m.map (· + 2)) ++ ks_q.map (· + 4)
  have hM' : ks'.sum = M + 2 * K := by
    have hm_sum : (ks_m.map (· + 2)).sum = ks_m.sum + 2 * nm := list_sum_map_add_const ks_m 2
    have hq_sum : (ks_q.map (· + 4)).sum = ks_q.sum + 4 * nq := list_sum_map_add_const ks_q 4
    simp only [ks', M, K, List.sum_append, hm_sum, hq_sum]
    omega
  have h2q : ∀ i : Fin (ks_q.map (· + 4)).length, 2 ≤ (ks_q.map (· + 4))[i] := by
    intro i; simp
  have h2_q : ∀ i (hi : i < nq), 2 ≤ ks_q[i]'hi := fun i hi => by
    have h := h2 ⟨i, by simp; omega⟩
    simp only [Fin.getElem_fin, List.getElem_append_left hi] at h
    exact h
  have h2_m : ∀ j (hj : j < nm), 2 ≤ ks_m[j]'hj := fun j hj => by
    have h := h2 ⟨nq + j, by simp [nq]; omega⟩
    simp only [Fin.getElem_fin, nq, List.getElem_append_right (Nat.le_add_right ks_q.length j),
      Nat.add_sub_cancel_left] at h
    exact h
  have h2k_le_M : 2 * k ≤ M := by
    have hact_sum : 2 * (ks_q ++ ks_m).length ≤ (ks_q ++ ks_m).sum := by
      have : ∀ (l : List ℕ), (∀ i : Fin l.length, 2 ≤ l[i]) → 2 * l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have h0 : 2 ≤ a := hl ⟨0, by simp⟩
          have htl : ∀ i : Fin tl.length, 2 ≤ tl[i] := fun i => hl ⟨i.1 + 1, by simp⟩
          have := ih htl
          simp at this ⊢; omega
      exact this (ks_q ++ ks_m) h2
    simp only [M, k, nq, nm, List.sum_append, List.length_append] at hact_sum ⊢
    omega
  have hks'_b0 : ∀ (c : Fin ks'.length) (h1 : c.1 < nf),
      ks'[c] = ks_free[c.1]'h1 := fun c h1 => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_left h1]
  have hks'_b1 : ∀ (c : Fin ks'.length) (h1 : ¬ c.1 < nf) (h2c : c.1 < nf + nm),
      ks'[c] = ks_m[c.1 - nf]'(by omega) + 2 := fun c h1 h2c => by
    have hlt1 : c.1 < (ks_free ++ ks_m.map (· + 2)).length := by simp; omega
    have hge1 : ks_free.length ≤ c.1 := by dsimp only [nf] at h1; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_left hlt1, List.getElem_append_right hge1, List.getElem_map]
  have hks'_b2 : ∀ (c : Fin ks'.length) (h2c : ¬ c.1 < nf + nm),
      ks'[c] = ks_q[c.1 - (nf + nm)]'(by have := c.2; simp [ks'] at this; omega) + 4 := by
    intro c h2c
    have hge1 : (ks_free ++ ks_m.map (· + 2)).length ≤ c.1 := by
      simp only [List.length_append, List.length_map]; dsimp only [nf, nm] at *; omega
    simp only [Fin.getElem_fin, ks']
    rw [List.getElem_append_right hge1, List.getElem_map]
    congr 1
    exact list_getElem_eq_of_eq ks_q _ _ (by simp only [List.length_append, List.length_map]; dsimp only [nf, nm])
  have hold_b0 : ∀ (c : ℕ) (h1 : c < nf),
      (ks_free ++ (ks_q ++ ks_m))[c]'(by simp; omega) = ks_free[c]'h1 := fun c h1 =>
    List.getElem_append_left h1
  have hold_bm : ∀ (j : ℕ) (hj : j < nm),
      (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'(by simp [nf, nq]; omega) = ks_m[j]'hj := fun j hj => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length _)]
    have hge2 : ks_q.length ≤ nf + (nq + j) - ks_free.length := by dsimp only [nf, nq]; omega
    rw [List.getElem_append_right hge2]
    exact list_getElem_eq_of_eq ks_m _ _ (by dsimp only [nf, nq]; omega)
  have hold_bq : ∀ (i : ℕ) (hi : i < nq),
      (ks_free ++ (ks_q ++ ks_m))[nf + i]'(by simp [nf]; omega) = ks_q[i]'hi := fun i hi => by
    rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
    have hlt2 : nf + i - ks_free.length < ks_q.length := by dsimp only [nf]; omega
    rw [List.getElem_append_left hlt2]
    exact list_getElem_eq_of_eq ks_q _ _ (by dsimp only [nf]; omega)
  have hact_old : ∀ (i : ℕ) (hi : i < k),
      ∃ (hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc),
        (f ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = i ∧
        (f ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ : ℕ) = M - 2 - i := by
    intro i hi
    have hi' : i < (ks_q ++ ks_m).length := by simp [k, nq, nm] at hi ⊢; exact hi
    have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
    have hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc := by
      have h := h2 ⟨i, hi'⟩
      simp only [Fin.getElem_fin] at h
      rw [List.getElem_append_right (Nat.le_add_right ks_free.length i)]
      rwa [list_getElem_eq_of_eq (ks_q ++ ks_m) _ hi' (by simp)]
    have ha := hact ⟨i, hi'⟩
    exact ⟨hc, hL, ha.1, ha.2⟩
  have hlt_k_eq : ∀ v : Vert (ks_free ++ (ks_q ++ ks_m)), (f v : ℕ) < k →
      ∃ (hc : nf + (f v : ℕ) < (ks_free ++ (ks_q ++ ks_m)).length)
        (hL : 2 ≤ (ks_free ++ (ks_q ++ ks_m))[nf + (f v : ℕ)]'hc),
        v = ⟨⟨nf + (f v : ℕ), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
    intro v hv
    rcases hact_old (f v : ℕ) hv with ⟨hc, hL, h0, _⟩
    refine ⟨hc, hL, ?_⟩
    apply f.injective
    ext; exact h0.symm
  let oldVert_of : Vert ks' → Option (Vert (ks_free ++ (ks_q ++ ks_m))) := fun v =>
    if h1 : v.1.1 < nf then
      some ⟨⟨v.1.1, by simp; omega⟩,
        ⟨v.2.1, by
          have hv2 := v.2.2
          have ha := hks'_b0 v.1 h1
          have hb := hold_b0 v.1.1 h1
          simp only [Fin.getElem_fin] at ha hv2 ⊢; omega⟩⟩
    else if h2c : v.1.1 < nf + nm then
      let j := v.1.1 - nf
      have hj : j < nm := by omega
      have hLm := h2_m j hj
      have ha := hks'_b1 v.1 h1 h2c
      have hb := hold_bm j hj
      if v.2.1 = 0 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else if 3 ≤ v.2.1 then
        some ⟨⟨nf + (nq + j), by simp [nf, nq]; omega⟩,
          ⟨v.2.1 - 2, by have hv2 : v.2.1 < ks'[v.1] := v.2.2; simp only [Fin.getElem_fin]; rw [hb]; dsimp only [j] at *; omega⟩⟩
      else none
    else
      let i := v.1.1 - (nf + nm)
      have hi : i < nq := by have := v.1.2; simp [ks'] at this; omega
      have hLq := h2_q i hi
      have ha := hks'_b2 v.1 h2c
      have hb := hold_bq i hi
      if hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; rw [hb]; dsimp only [i] at *; omega⟩⟩
      else if v.2.1 + 2 = ks'[v.1] then
        some ⟨⟨nf + i, by simp [nf]; omega⟩,
          ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩
      else none
  let gVal : Vert ks' → ℕ := fun v =>
    match oldVert_of v with
    | some u => (f u : ℕ) + K
    | none =>
      if v.1.1 < nf + nm then
        let j := v.1.1 - nf
        if v.2.1 = 1 then M + K + (nm - 1 - j)
        else 2 * nq + j
      else
        let i := v.1.1 - (nf + nm)
        if v.2.1 = 0 then i
        else if v.2.1 = 1 then M + 2 * K - 2 - i
        else if v.2.1 = 2 then nq + i
        else if i = 0 then M + 2 * K - 1
        else M + K + nm + (nq - 1 - i)
  have hK_def : K = nm + 2 * nq := rfl
  have hk_def : k = nq + nm := rfl
  have hold_cases : ∀ v : Vert ks',
      (∃ u, oldVert_of v = some u ∧
        ((v.1.1 < nf ∧ u.1.1 = v.1.1 ∧ u.2.1 = v.2.1) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ v.2.1 = 0 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = 0) ∨
         (nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ 3 ≤ v.2.1 ∧ u.1.1 = nf + nq + (v.1.1 - nf) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = v.2.1 - 2) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧ v.2.1 + 2 = ks'[v.1] ∧
           u.1.1 = nf + (v.1.1 - (nf + nm)) ∧ u.2.1 = 0))) ∨
      (oldVert_of v = none ∧
        ((nf ≤ v.1.1 ∧ v.1.1 < nf + nm ∧ (v.2.1 = 1 ∨ v.2.1 = 2)) ∨
         (nf + nm ≤ v.1.1 ∧ v.1.1 < nf + nm + nq ∧
           (v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 + 1 = ks'[v.1])))) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_pos h1], Or.inl ⟨h1, rfl, rfl⟩⟩
    · by_cases h2c : v.1.1 < nf + nm
      · by_cases hp0 : v.2.1 = 0
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0],
            Or.inr (Or.inl ⟨by omega, h2c, hp0, by dsimp only; omega, rfl⟩)⟩
        · by_cases hp3 : 3 ≤ v.2.1
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3],
              Or.inr (Or.inr (Or.inl ⟨by omega, h2c, hp3, by dsimp only; omega, rfl⟩))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg hp3],
              Or.inl ⟨by omega, h2c, by omega⟩⟩
      · have hv_hi : v.1.1 < nf + nm + nq := by dsimp only [nf, nm, nq]; omega
        by_cases hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1]
        · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hv_hi, hp3.1, hp3.2, rfl, rfl⟩)))⟩
        · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
          · left; refine ⟨_, by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_pos hpL2],
              Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv_hi, hpL2, rfl, rfl⟩)))⟩
          · right; refine ⟨by dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg hp3, if_neg hpL2],
              Or.inr ⟨by omega, hv_hi, by omega⟩⟩
  have hgVal_lt : ∀ v : Vert ks', gVal v < M + 2 * K := by
    intro v; dsimp only [gVal]
    rcases hold_cases v with ⟨u, ho, _⟩ | ⟨ho, ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩⟩
    · rw [ho]; dsimp only; have hu : (f u : ℕ) < M := (f u).2; omega
    · rw [ho]; dsimp only; rw [if_pos hb]; split_ifs <;> omega
    · rw [ho]; dsimp only; rw [if_neg (by omega)]; split_ifs <;> omega
  have hold_inj : ∀ v₁ v₂ u, oldVert_of v₁ = some u → oldVert_of v₂ = some u → v₁ = v₂ := by
    intro v₁ v₂ u h₁ h₂
    rcases hold_cases v₁ with ⟨u₁, ho₁, hc₁⟩ | ⟨ho₁, _⟩
    · rcases hold_cases v₂ with ⟨u₂, ho₂, hc₂⟩ | ⟨ho₂, _⟩
      · have hu₁ : u₁ = u := Option.some.inj (ho₁.symm.trans h₁)
        have hu₂ : u₂ = u := Option.some.inj (ho₂.symm.trans h₂)
        subst hu₁; subst hu₂
        rcases hc₁ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        rcases hc₂ with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
        all_goals try omega
        all_goals
          have hceq : v₁.1.1 = v₂.1.1 := by omega
          have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by omega)
      · rw [ho₂] at h₂; cases h₂
    · rw [ho₁] at h₁; cases h₁
  have hnone_val : ∀ v : Vert ks', oldVert_of v = none →
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧ gVal v = M + K + (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧ gVal v = 2 * nq + j) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧ gVal v = i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧ gVal v = M + 2 * K - 2 - i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧ gVal v = nq + i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧ gVal v = M + 2 * K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        gVal v = M + K + nm + (nq - 1 - i)) := by
    intro v hv
    rcases hold_cases v with ⟨_, ho, _⟩ | ⟨_, ⟨ha, hb, hp | hp⟩ | ⟨ha, hb, hp | hp | hp | hp⟩⟩
    · rw [ho] at hv; cases hv
    · left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_pos hp]
    · right; left; refine ⟨v.1.1 - nf, by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_pos hb, if_neg (by omega)]
    · right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_pos hp]
    · right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_pos hp]
    · right; right; right; right; left; refine ⟨v.1.1 - (nf + nm), by omega, by omega, hp, ?_⟩
      dsimp only [gVal]; rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp]
    · have hLq := h2_q (v.1.1 - (nf + nm)) (by omega)
      have hL := hks'_b2 v.1 (by omega)
      by_cases hi0 : v.1.1 - (nf + nm) = 0
      · right; right; right; right; right; left
        refine ⟨by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
      · right; right; right; right; right; right
        refine ⟨v.1.1 - (nf + nm), by omega, by omega, by omega, hp, ?_⟩
        dsimp only [gVal]
        rw [hv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
  have hgVal_inj : Function.Injective gVal := by
    intro v₁ v₂ heq
    have hnone_range : ∀ v, oldVert_of v = none → gVal v < K ∨ M + K ≤ gVal v := by
      intro v hv
      rcases hnone_val v hv with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ | ⟨_, _, _, _, hg⟩ |
        ⟨_, _, _, hg⟩ | ⟨_, _, _, _, _, hg⟩ <;> omega
    cases ho₁ : oldVert_of v₁ with
    | some u₁ =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu : u₁ = u₂ := f.injective (by ext; omega)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      | none =>
        have hgv1 : gVal v₁ = (f u₁ : ℕ) + K := by dsimp only [gVal]; rw [ho₁]
        have hu1 : (f u₁ : ℕ) < M := (f u₁).2
        have hr := hnone_range v₂ ho₂
        omega
    | none =>
      cases ho₂ : oldVert_of v₂ with
      | some u₂ =>
        have hgv2 : gVal v₂ = (f u₂ : ℕ) + K := by dsimp only [gVal]; rw [ho₂]
        have hu2 : (f u₂ : ℕ) < M := (f u₂).2
        have hr := hnone_range v₁ ho₁
        omega
      | none =>
        have h1 := hnone_val v₁ ho₁
        have h2 := hnone_val v₂ ho₂
        have ⟨hceq, hpeq⟩ := theorem_u_none_inj M K nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          (gVal v₁) rfl h2k_le_M h1 (by rw [heq]; exact h2)
        have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
        exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ <;> omega)
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hM']; exact hgVal_lt v⟩
  have hgFin_inj : Function.Injective gFin := fun v₁ v₂ h => hgVal_inj (congrArg Fin.val h)
  have hcard' : Fintype.card (Vert ks') = Fintype.card (Fin ks'.sum) := by
    rw [card_vert_eq_sum, Fintype.card_fin]
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr ⟨hgFin_inj, hcard'⟩)
  have harc : ∀ v : Vert ks',
      (∃ u : Vert (ks_free ++ (ks_q ++ ks_m)),
        oldVert_of v = some u ∧ oldVert_of (next v) = some (next u) ∧
        k ≤ (f u : ℕ) ∧
        ((gVal (next v) : ℤ) - gVal v) = ((f (next u) : ℕ) : ℤ) - (f u : ℕ)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 1 + 2 * (nm - 1 - j)) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 1 + 2 * (nm - 1 - j))) ∨
      (∃ j < nm, v.1.1 = nf + j ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) - k + 2 * (nm - 1 - j)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 0 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + 2 * K - 2 - 2 * i) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 1 ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 2 - nq - 2 * i)) ∨
      (∃ i < nq, v.1.1 = nf + nm + i ∧ v.2.1 = 2 ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 2 - nq - 2 * i) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + nm + nq - 1 - 2 * i) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 2 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = (M : ℤ) + K - 1) ∨
      (∃ i < nq, 0 < i ∧ v.1.1 = nf + nm + i ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + K + nm + nq - 1 - 2 * i)) ∨
      (0 < nq ∧ v.1.1 = nf + nm ∧ v.2.1 + 1 = ks'[v.1] ∧
        ((gVal (next v) : ℤ) - gVal v) = -((M : ℤ) + 2 * K - 1)) := by
    intro v
    have hv1 := v.1.2; have hv2 := v.2.2
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    have hnv1 : (next v).1 = v.1 := rfl
    have hnv_c : (next v).1.1 = v.1.1 := rfl
    have hL_nv : ks'[(next v).1] = ks'[v.1] := rfl
    simp only [ks', List.length_append, List.length_map] at hv1
    by_cases h1 : v.1.1 < nf
    · left
      have hc_old : v.1.1 < (ks_free ++ (ks_q ++ ks_m)).length := by simp; omega
      have hlen_eq : ks'[v.1] = (ks_free ++ (ks_q ++ ks_m))[v.1.1]'hc_old :=
        (hks'_b0 v.1 h1).trans (hold_b0 v.1.1 h1).symm
      let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
        ⟨⟨v.1.1, hc_old⟩, ⟨v.2.1, by simp only [Fin.getElem_fin]; omega⟩⟩
      have ho1 : oldVert_of v = some u := by
        dsimp only [oldVert_of, u]; rw [dif_pos h1]
      have ho2 : oldVert_of (next v) = some (next u) := by
        dsimp only [oldVert_of, u, next]; rw [dif_pos h1]
        congr 1
        refine vert_ext (a := _) (b := _) rfl ?_
        simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1]
        · rw [if_pos (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_pos (by rw [← hlen_eq]; exact hlt)]
        · rw [if_neg (by simp only [Fin.getElem_fin] at hlt; exact hlt),
              if_neg (by rw [← hlen_eq]; exact hlt)]
      have hge : k ≤ (f u : ℕ) := by
        by_contra hlt; push Not at hlt
        rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
        have := congrArg (fun x : Vert _ => x.1.1) heq
        dsimp only [u] at this; omega
      refine ⟨u, ho1, ho2, hge, ?_⟩
      have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
      have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
      omega
    · by_cases h2c : v.1.1 < nf + nm
      · let j := v.1.1 - nf
        have hj : j < nm := by omega
        have hLm : 2 ≤ ks_m[j]'hj := h2_m j hj
        have hc : nf + (nq + j) < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf, nq]; omega
        have hL_ks' : ks'[v.1] = ks_m[j]'hj + 2 := hks'_b1 v.1 h1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + (nq + j)]'hc = ks_m[j]'hj := hold_bm j hj
        rcases hact_old (nq + j) (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = some ⟨⟨nf + (nq + j), hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_pos hp0]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
              if_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = (nq + j) + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
          have hgv2 : gVal (next v) = M + K + (nm - 1 - j) := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
          refine ⟨j, hj, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                if_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + K + (nm - 1 - j) := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_pos hp1]
            have hgv2 : gVal (next v) = 2 * nq + j := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_pos (show (next v).1.1 < nf + nm from h2c), if_neg (by omega)]; rfl
            refine ⟨j, hj, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + (nq + j), hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                  if_neg (by omega), if_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = 2 * nq + j := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_pos h2c, if_neg (by omega)]
              have hgv2 : gVal (next v) = (M - 2 - (nq + j)) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨j, hj, by omega, hp2, ?_⟩; omega
            · left
              have hp3 : 3 ≤ v.2.1 := by omega
              let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                ⟨⟨nf + (nq + j), hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
              have ho1 : oldVert_of v = some u := by
                dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_pos h2c, if_neg hp0, if_pos hp3]
              have ho2 : oldVert_of (next v) = some (next u) := by
                by_cases hlast : v.2.1 + 1 < ks'[v.1]
                · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_neg (by omega), if_pos (by omega)]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_pos (by omega), if_pos (by omega)]; omega
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg hlast]
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_pos (show (next v).1.1 < nf + nm from h2c),
                    if_pos hnp]
                  congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                  dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                  rw [if_neg (by omega)]
              have hge : k ≤ (f u : ℕ) := by
                by_contra hlt; push Not at hlt
                rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                have := congrArg (fun x : Vert _ => x.2.1) heq
                dsimp only [u] at this; omega
              have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
              have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
              refine ⟨u, ho1, ho2, hge, ?_⟩; omega
      · let i := v.1.1 - (nf + nm)
        have hi : i < nq := by omega
        have hLq : 2 ≤ ks_q[i]'hi := h2_q i hi
        have hc : nf + i < (ks_free ++ (ks_q ++ ks_m)).length := by simp [nf]; omega
        have hL_ks' : ks'[v.1] = ks_q[i]'hi + 4 := hks'_b2 v.1 h2c
        have hL_old : (ks_free ++ (ks_q ++ ks_m))[nf + i]'hc = ks_q[i]'hi := hold_bq i hi
        rcases hact_old i (by omega) with ⟨hc', hL', hf0, hf1⟩
        by_cases hp0 : v.2.1 = 0
        · right; right; right; right; left
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by omega)]; omega
          have ho1 : oldVert_of v = none := by
            dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
          have ho2 : oldVert_of (next v) = none := by
            dsimp only [oldVert_of]
            rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
              dif_neg (by omega), if_neg (by omega)]
          have hgv1 : gVal v = i := by dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_pos hp0]
          have hgv2 : gVal (next v) = M + 2 * K - 2 - i := by
            dsimp only [gVal]; rw [ho2]; dsimp only
            rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_pos hnp]; rfl
          refine ⟨i, hi, by omega, hp0, ?_⟩; omega
        · by_cases hp1 : v.2.1 = 1
          · right; right; right; right; right; left
            have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by omega)]; omega
            have ho1 : oldVert_of v = none := by
              dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
            have ho2 : oldVert_of (next v) = none := by
              dsimp only [oldVert_of]
              rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                dif_neg (by omega), if_neg (by omega)]
            have hgv1 : gVal v = M + 2 * K - 2 - i := by
              dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_pos hp1]
            have hgv2 : gVal (next v) = nq + i := by
              dsimp only [gVal]; rw [ho2]; dsimp only
              rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_pos hnp]; rfl
            refine ⟨i, hi, by omega, hp1, ?_⟩; omega
          · by_cases hp2 : v.2.1 = 2
            · right; right; right; right; right; right; left
              have hnp : (next v).2.1 = 3 := by rw [hnv, if_pos (by omega)]; omega
              have ho1 : oldVert_of v = none := by
                dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
              have ho2 : oldVert_of (next v) = some ⟨⟨nf + i, hc⟩, ⟨1, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                dsimp only [oldVert_of]
                rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                  dif_pos (by omega)]
                congr 1; exact vert_ext (by dsimp only; omega) (by dsimp only; omega)
              have hgv1 : gVal v = nq + i := by
                dsimp only [gVal]; rw [ho1]; dsimp only; rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_pos hp2]
              have hgv2 : gVal (next v) = (M - 2 - i) + K := by
                dsimp only [gVal]; rw [ho2]; dsimp only; exact congrArg (· + K) hf1
              refine ⟨i, hi, by omega, hp2, ?_⟩; omega
            · by_cases hpL2 : v.2.1 + 2 = ks'[v.1]
              · have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                have ho1 : oldVert_of v = some ⟨⟨nf + i, hc⟩, ⟨0, by simp only [Fin.getElem_fin]; omega⟩⟩ := by
                  dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_pos hpL2]
                have ho2 : oldVert_of (next v) = none := by
                  dsimp only [oldVert_of]
                  rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                    dif_neg (by omega), if_neg (by omega)]
                have hgv1 : gVal v = i + K := by dsimp only [gVal]; rw [ho1]; dsimp only; exact congrArg (· + K) hf0
                by_cases hi0 : i = 0
                · right; right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + 2 * K - 1 := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_pos (show (next v).1.1 - (nf + nm) = 0 from hi0)]
                  refine ⟨by omega, by omega, hpL2, ?_⟩; omega
                · right; right; right; right; right; right; right; left
                  have hgv2 : gVal (next v) = M + K + nm + (nq - 1 - i) := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                      if_neg (show ¬ (next v).1.1 - (nf + nm) = 0 from hi0)]; rfl
                  refine ⟨i, hi, by omega, by omega, hpL2, ?_⟩; omega
              · by_cases hpL3 : v.2.1 + 1 = ks'[v.1]
                · have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg (by omega)]
                  have ho1 : oldVert_of v = none := by
                    dsimp only [oldVert_of]; rw [dif_neg h1, dif_neg h2c, dif_neg (by omega), if_neg (by omega)]
                  have ho2 : oldVert_of (next v) = none := by
                    dsimp only [oldVert_of]
                    rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                      dif_neg (by omega), if_neg (by omega)]
                  have hgv2 : gVal (next v) = i := by
                    dsimp only [gVal]; rw [ho2]; dsimp only
                    rw [if_neg (show ¬ (next v).1.1 < nf + nm from h2c), if_pos hnp]; rfl
                  by_cases hi0 : i = 0
                  · right; right; right; right; right; right; right; right; right; right
                    have hgv1 : gVal v = M + 2 * K - 1 := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi0]
                    refine ⟨by omega, by omega, hpL3, ?_⟩; omega
                  · right; right; right; right; right; right; right; right; right; left
                    have hgv1 : gVal v = M + K + nm + (nq - 1 - i) := by
                      dsimp only [gVal]; rw [ho1]; dsimp only
                      rw [if_neg h2c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hi0]
                    refine ⟨i, hi, by omega, by omega, hpL3, ?_⟩; omega
                · left
                  have hp3 : 3 ≤ v.2.1 ∧ v.2.1 + 2 < ks'[v.1] := by omega
                  let u : Vert (ks_free ++ (ks_q ++ ks_m)) :=
                    ⟨⟨nf + i, hc⟩, ⟨v.2.1 - 2, by simp only [Fin.getElem_fin]; omega⟩⟩
                  have ho1 : oldVert_of v = some u := by
                    dsimp only [oldVert_of, u]; rw [dif_neg h1, dif_neg h2c, dif_pos hp3]
                  have ho2 : oldVert_of (next v) = some (next u) := by
                    have hnp : (next v).2.1 = v.2.1 + 1 := by rw [hnv, if_pos (by omega)]
                    by_cases hlast : v.2.1 + 3 = ks'[v.1]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_neg (by omega), if_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      rw [if_neg (by omega)]
                    · dsimp only [oldVert_of]
                      rw [dif_neg (show ¬ (next v).1.1 < nf from h1), dif_neg (show ¬ (next v).1.1 < nf + nm from h2c),
                        dif_pos (by omega)]
                      congr 1; refine vert_ext (a := _) (b := _) (by dsimp only [u, next]) ?_
                      dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin, hL_old]
                      have hL_v : ks'[v.1.1]'v.1.2 = ks_q[i]'hi + 4 := hL_ks'
                      have hlt1 : v.2.1 + 1 < ks'[v.1.1]'v.1.2 := by omega
                      have hlt2 : v.2.1 - 2 + 1 < ks_q[i]'hi := by omega
                      rw [if_pos hlt1, if_pos hlt2]; omega
                  have hge : k ≤ (f u : ℕ) := by
                    by_contra hlt; push Not at hlt
                    rcases hlt_k_eq u hlt with ⟨_, _, heq⟩
                    have := congrArg (fun x : Vert _ => x.2.1) heq
                    dsimp only [u] at this; omega
                  have hgv1 : gVal v = (f u : ℕ) + K := by dsimp only [gVal]; rw [ho1]
                  have hgv2 : gVal (next v) = (f (next u) : ℕ) + K := by dsimp only [gVal]; rw [ho2]
                  refine ⟨u, ho1, ho2, hge, ?_⟩; omega
  refine ⟨h2q, f', ?_, ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := by
      simp only [f', Equiv.ofBijective_apply, gFin] at hdiff; exact hdiff
    have h1 := harc v₁; have h2 := harc v₂
    rcases h1 with ⟨u₁, ho₁, _, hge₁, hd₁⟩ | h1r
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · have hu : u₁ = u₂ := hf_inj (by linarith)
        subst hu; exact hold_inj v₁ v₂ u₁ ho₁ ho₂
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₁) : ℤ) - gVal v₁) = (b : ℤ) - a) :=
          ⟨(f u₁ : ℕ), (f (next u₁) : ℕ), (f u₁).2, (f (next u₁)).2, hge₁, hd₁⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h2r with ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ | ⟨j, hj, _, _, hd2⟩ |
          ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ | ⟨i, hi, _, _, hd2⟩ |
          ⟨i, hi, hpos, _, _, hd2⟩ | ⟨hnq, _, _, hd2⟩ | ⟨i, hi, hpos, _, _, hd2⟩ |
          ⟨hnq, _, _, hd2⟩ <;> omega
    · rcases h2 with ⟨u₂, ho₂, _, hge₂, hd₂⟩ | h2r
      · exfalso
        have ha : (∃ a b : ℕ, a < M ∧ b < M ∧ k ≤ a ∧ ((gVal (next v₂) : ℤ) - gVal v₂) = (b : ℤ) - a) :=
          ⟨(f u₂ : ℕ), (f (next u₂) : ℕ), (f u₂).2, (f (next u₂)).2, hge₂, hd₂⟩
        rcases ha with ⟨a, b, haM, hbM, hge, hd⟩
        rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
          ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
          ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
          ⟨hnq, _, _, hd1⟩ <;> omega
      · have hres := theorem_u_arc_inj M K k nf nm nq v₁.1.1 v₁.2.1 ks'[v₁.1] v₂.1.1 v₂.2.1 ks'[v₂.1]
          ((gVal (next v₁) : ℤ) - gVal v₁) rfl rfl h2k_le_M
          (Or.inr h1r) (Or.inr (by rw [hdiff']; exact h2r))
        rcases hres with ⟨a, b, haM, hbM, hge, hd⟩ | ⟨hceq, hpeq⟩
        · exfalso
          rcases h1r with ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ | ⟨j, hj, _, _, hd1⟩ |
            ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ | ⟨i, hi, _, _, hd1⟩ |
            ⟨i, hi, hpos, _, _, hd1⟩ | ⟨hnq, _, _, hd1⟩ | ⟨i, hi, hpos, _, _, hd1⟩ |
            ⟨hnq, _, _, hd1⟩ <;> omega
        · have hL_eq : ks'[v₁.1] = ks'[v₂.1] := congrArg (fun c : Fin ks'.length => ks'[c]) (Fin.ext hceq)
          exact vert_ext hceq (by rcases hpeq with h | ⟨h1p, h2p⟩ | ⟨h1p, h2p⟩ <;> omega)
  · intro i
    have hi : i.1 < nq := by simpa [nq] using i.2
    let cidx : Fin ks'.length := ⟨(ks_free ++ ks_m.map (· + 2)).length + i.1, by have := i.2; simp [ks'] at this ⊢; omega⟩
    have hc1 : ¬ (cidx.1 < nf) := by simp [cidx, nf]; omega
    have hc2 : ¬ (cidx.1 < nf + nm) := by simp [cidx, nf, nm]
    have hL : ks'[cidx] = ks_q[i.1]'hi + 4 := by
      have := hks'_b2 cidx hc2
      have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
      simpa [hsub] using this
    have hsub : cidx.1 - (nf + nm) = i.1 := by simp [cidx, nf, nm]
    constructor
    · change gVal ⟨cidx, ⟨0, _⟩⟩ = i.1
      have ho : oldVert_of ⟨cidx, ⟨0, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_pos rfl]; exact hsub
    · change gVal ⟨cidx, ⟨1, _⟩⟩ = ks'.sum - 2 - i.1
      have ho : oldVert_of ⟨cidx, ⟨1, by omega⟩⟩ = none := by
        dsimp only [oldVert_of]; rw [dif_neg hc1, dif_neg hc2, dif_neg (by omega), if_neg (by omega)]
      dsimp only [gVal]; rw [ho]; dsimp only; rw [if_neg hc2, if_neg (by decide), if_pos rfl, hsub, hM']

/-- **Theorem U (Full Arbitrary Lengthening):** -/
private lemma theorem_u_lengthen : ∀ (N : ℕ) (ks_free ks_act es : List ℕ),
    es.sum ≤ N →
    es.length = ks_act.length →
    es.Pairwise (· ≥ ·) →
    HasStateU ks_free ks_act →
    HasCycleGDL (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
  intro N
  induction N with
  | zero =>
    intro ks_free ks_act es hsum hlen _ hU
    have hall0 : ∀ e ∈ es, e = 0 := fun e he => by
      have := List.le_sum_of_mem he; omega
    have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.getElem_zipWith]
      have he0 : es[i]'(by omega) = 0 := hall0 _ (List.getElem_mem _)
      omega
    rw [hzip]
    exact hasStateU_toGDL hU
  | succ N ih =>
    intro ks_free ks_act es hsum hlen hsorted hU
    let es_pos := es.takeWhile (· > 0)
    let es_zero := es.dropWhile (· > 0)
    have he_split : es = es_pos ++ es_zero := (List.takeWhile_append_dropWhile).symm
    have hzero_all : ∀ e ∈ es_zero, e = 0 := by
      intro e he
      cases hdw : es_zero with
      | nil => simp [hdw] at he
      | cons z tl =>
        have hz0 : z = 0 := by
          have hnz := dropWhile_head_false (fun x => decide (x > 0)) es z tl hdw
          simp at hnz; exact hnz
        have hpw_dw : (z :: tl).Pairwise (· ≥ ·) := by
          rw [← hdw]; have := hsorted; rw [he_split] at this
          exact (List.pairwise_append.mp this).2.1
        rw [hdw] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact hz0
        · have := (List.pairwise_cons.mp hpw_dw).1 e hmem; omega
    have hpos_all : ∀ e ∈ es_pos, 1 ≤ e := fun e he => by
      have := List.mem_takeWhile_imp he; simp at this; omega
    let p := es_pos.length
    let ks_pos := ks_act.take p
    let ks_zero := ks_act.drop p
    have hks_split : ks_act = ks_pos ++ ks_zero := (List.take_append_drop p ks_act).symm
    have hp_le : p ≤ ks_act.length := by
      have : p ≤ es.length := length_takeWhile_le_self _ _; omega
    have hU_pos : HasStateU (ks_free ++ ks_zero) ks_pos := by
      rw [hks_split] at hU; exact hasStateU_freeze_right hU
    cases hpos_eq : es_pos with
    | nil =>
      have hzip : List.zipWith (fun a e => a + 2 * e) ks_act es = ks_act := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp only [List.getElem_zipWith]
        have he0 : es[i]'(by omega) = 0 := by
          have : es = es_zero := by rw [he_split, hpos_eq]; rfl
          exact hzero_all _ (by rw [← this]; exact List.getElem_mem _)
        omega
      rw [hzip]; exact hasStateU_toGDL hU
    | cons _ _ =>
      let es_q := es_pos.takeWhile (· ≥ 2)
      let es_m := es_pos.dropWhile (· ≥ 2)
      have hpos_split : es_pos = es_q ++ es_m := (List.takeWhile_append_dropWhile).symm
      have hpw_pos : es_pos.Pairwise (· ≥ ·) := by
        have := hsorted; rw [he_split] at this
        exact (List.pairwise_append.mp this).1
      have hq_all : ∀ e ∈ es_q, 2 ≤ e := fun e he => by
        have := List.mem_takeWhile_imp he; simp at this; omega
      have hm_all : ∀ e ∈ es_m, e = 1 := by
        intro e he
        have hge1 : 1 ≤ e := hpos_all e (by rw [hpos_split]; exact List.mem_append_right _ he)
        cases hdw : es_m with
        | nil => simp [hdw] at he
        | cons z tl =>
          have hz_le1 : z ≤ 1 := by
            have hnz := dropWhile_head_false (fun x => decide (x ≥ 2)) es_pos z tl hdw
            simp at hnz; omega
          have hpw_m : (z :: tl).Pairwise (· ≥ ·) := by
            rw [← hdw]; rw [hpos_split] at hpw_pos
            exact (List.pairwise_append.mp hpw_pos).2.1
          rw [hdw] at he
          rcases List.mem_cons.mp he with rfl | hmem
          · omega
          · have := (List.pairwise_cons.mp hpw_m).1 e hmem; omega
      let q := es_q.length
      let ks_q := ks_pos.take q
      let ks_m := ks_pos.drop q
      have hks_pos_split : ks_pos = ks_q ++ ks_m := (List.take_append_drop q ks_pos).symm
      have hlen_pos : ks_pos.length = es_pos.length := by simp [ks_pos, p, hp_le]
      have hlen_q : ks_q.length = es_q.length := by
        have : q ≤ es_pos.length := length_takeWhile_le_self _ _
        simp [ks_q, q]; omega
      have hlen_m : ks_m.length = es_m.length := by
        have : es_pos.length = es_q.length + es_m.length := by
          rw [hpos_split, List.length_append]
        simp [ks_m, q]; omega
      have hU_next : HasStateU ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) := by
        rw [hks_pos_split] at hU_pos; exact theorem_u_layer hU_pos
      let es_q' := es_q.map (· - 2)
      have hlen_q' : es_q'.length = (ks_q.map (· + 4)).length := by simp [es_q', hlen_q]
      have hpw_q' : es_q'.Pairwise (· ≥ ·) := by
        have hpw_q : es_q.Pairwise (· ≥ ·) := by
          rw [hpos_split] at hpw_pos; exact (List.pairwise_append.mp hpw_pos).1
        exact List.Pairwise.map _ (fun {a b} hab => by omega) hpw_q
      have hsum_q' : es_q'.sum ≤ N := by
        have hsum_pos : es_pos.sum ≤ es.sum := by
          rw [he_split, List.sum_append]; omega
        have hq_drop : es_q'.sum + 2 * es_q.length = es_q.sum := by
          have : ∀ l : List ℕ, (∀ e ∈ l, 2 ≤ e) → (l.map (· - 2)).sum + 2 * l.length = l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp at this ⊢; omega
          exact this es_q hq_all
        have hpos_sum_eq : es_pos.sum = es_q.sum + es_m.sum := by
          rw [hpos_split, List.sum_append]
        have hm_sum_eq : es_m.sum = es_m.length := by
          have : ∀ l : List ℕ, (∀ e ∈ l, e = 1) → l.sum = l.length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ih =>
              have ha := hl a List.mem_cons_self
              have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              simp [ha, this]; omega
          exact this es_m hm_all
        have hne_both : 1 ≤ es_q.length + es_m.length := by
          have : es_pos.length = es_q.length + es_m.length := by
            rw [hpos_split, List.length_append]
          rw [hpos_eq] at this; simp at this; omega
        omega
      have hGDL_next := ih ((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) (ks_q.map (· + 4)) es_q'
        hsum_q' hlen_q' hpw_q' hU_next
      have hzip_q : List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q' =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q := by
        apply List.ext_getElem (by simp [hlen_q, es_q'])
        intro i hi1 hi2
        have hiq : i < es_q.length := by simp [es_q', hlen_q] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map, es_q']
        have := hq_all _ (List.getElem_mem hiq)
        omega
      have hzip_m : List.zipWith (fun a e => a + 2 * e) ks_m es_m = ks_m.map (· + 2) := by
        apply List.ext_getElem (by simp [hlen_m])
        intro i hi1 hi2
        have him : i < es_m.length := by simp [hlen_m] at hi1; exact hi1
        simp only [List.getElem_zipWith, List.getElem_map]
        have := hm_all _ (List.getElem_mem him)
        omega
      have hzip_z : List.zipWith (fun a e => a + 2 * e) ks_zero es_zero = ks_zero := by
        have hlen_z : ks_zero.length = es_zero.length := by
          have : es.length = es_pos.length + es_zero.length := by rw [he_split, List.length_append]
          simp [ks_zero, p]; omega
        apply List.ext_getElem (by simp [hlen_z])
        intro i hi1 hi2
        have hiz : i < es_zero.length := by simp [hlen_z] at hi1; exact hi1
        simp only [List.getElem_zipWith]
        have := hzero_all _ (List.getElem_mem hiz)
        omega
      have hzip_all : List.zipWith (fun a e => a + 2 * e) ks_act es =
          List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2) ++ ks_zero := by
        conv_lhs => rw [hks_split, he_split]
        rw [List.zipWith_append hlen_pos, hks_pos_split, hpos_split,
          List.zipWith_append hlen_q, hzip_m, hzip_z]
      have hperm : List.Perm
          (((ks_free ++ ks_zero) ++ ks_m.map (· + 2)) ++
            List.zipWith (fun a e => a + 2 * e) (ks_q.map (· + 4)) es_q')
          (ks_free ++ List.zipWith (fun a e => a + 2 * e) ks_act es) := by
        rw [hzip_q, hzip_all]
        simp only [List.append_assoc]
        apply List.Perm.append_left
        have h1 : List.Perm (ks_zero ++ (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q))
            ((ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q) ++ ks_zero) :=
          List.perm_append_comm
        have h2 : List.Perm (ks_m.map (· + 2) ++ List.zipWith (fun a e => a + 2 * e) ks_q es_q)
            (List.zipWith (fun a e => a + 2 * e) ks_q es_q ++ ks_m.map (· + 2)) :=
          List.perm_append_comm
        simpa only [List.append_assoc] using h1.trans (h2.append_right ks_zero)
      exact hasCycleGDL_of_perm hperm hGDL_next

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys
private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)
private lemma insertDesc_perm_cons (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)
private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact (insertDesc_perm_cons x (sortDesc xs)).trans (ih.cons x)
private lemma insertDesc_pairwise (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    rw [List.pairwise_cons] at hl
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h
      · exact le_trans (hl.1 z hz') h
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insertDesc_perm_cons x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · omega
      · exact hl.1 z hzy
private lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih => exact insertDesc_pairwise x ih
private lemma zipWith_rep5_eq (os : List ℕ) (hodd : ∀ k ∈ os, 5 ≤ k ∧ k % 2 = 1) :
    List.zipWith (fun a e => a + 2 * e) (List.replicate os.length 5) (os.map (fun k => (k - 5) / 2)) = os := by
  induction os with
  | nil => simp
  | cons a tl ih =>
    have ha := hodd a List.mem_cons_self
    have htl : ∀ k ∈ tl, 5 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (List.mem_cons_of_mem a hk)
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zipWith_cons_cons]
    congr 1
    · omega
    · exact ih htl
lemma lengthen_odds5 {ks_free odds5 : List ℕ}
    (hodd : ∀ k ∈ odds5, 5 ≤ k ∧ k % 2 = 1)
    (hU : HasStateU ks_free (List.replicate odds5.length 5)) :
    HasCycleGDL (ks_free ++ odds5) := by
  let os := sortDesc odds5
  have hperm : os.Perm odds5 := sortDesc_perm odds5
  have hlen : os.length = odds5.length := hperm.length_eq
  have hodd_os : ∀ k ∈ os, 5 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (hperm.subset hk)
  let es := os.map (fun k => (k - 5) / 2)
  have hpw : es.Pairwise (· ≥ ·) := by
    have hpw0 : os.Pairwise (· ≥ ·) := sortDesc_pairwise odds5
    rw [List.pairwise_map]
    exact hpw0.imp (fun {a b} hab => by omega)
  have hU' : HasStateU ks_free (List.replicate os.length 5) := by rwa [hlen]
  have hG := theorem_u_lengthen es.sum ks_free (List.replicate os.length 5) es
    (le_refl _) (by simp [es]) hpw hU'
  rw [zipWith_rep5_eq os hodd_os] at hG
  exact hasCycleGDL_of_perm (List.Perm.append_left ks_free hperm) hG

lemma hasCycleGDL_nil : HasCycleGDL [] := by
  let f : Vert [] ≃ Fin ([] : List ℕ).sum :=
    { toFun := fun v => Fin.elim0 v.1
      invFun := fun i => Fin.elim0 i
      left_inv := fun v => Fin.elim0 v.1
      right_inv := fun i => Fin.elim0 i }
  exact ⟨f, fun v => Fin.elim0 v.1⟩

/-! ## Separation of arithmetic progressions -/

structure APPiece where
  lo  : ℕ
  hi  : ℕ
  sl  : ℤ
  off : ℤ
def APPiece.minVal (p : APPiece) : ℤ :=
  if 0 ≤ p.sl then p.sl * (p.lo : ℤ) + p.off else p.sl * ((p.hi : ℤ) - 1) + p.off
def APPiece.maxVal (p : APPiece) : ℤ :=
  if 0 ≤ p.sl then p.sl * ((p.hi : ℤ) - 1) + p.off else p.sl * (p.lo : ℤ) + p.off
def APPiece.mem (p : APPiece) (d : ℤ) : Prop :=
  ∃ j : ℕ, p.lo ≤ j ∧ j < p.hi ∧ d = p.sl * (j : ℤ) + p.off
def APPiece.separated (p q : APPiece) : Prop :=
  (p.maxVal < q.minVal) ∨
  (q.maxVal < p.minVal) ∨
  (2 ∣ p.sl ∧ 2 ∣ q.sl ∧ p.off % 2 ≠ q.off % 2) ∨
  (3 ∣ p.sl ∧ 3 ∣ q.sl ∧ p.off % 3 ≠ q.off % 3)
def APPiece.absGe (p : APPiece) (h : ℕ) : Prop :=
  ((h : ℤ) ≤ p.minVal ∧ 1 ≤ p.minVal) ∨ (p.maxVal ≤ -(h : ℤ) ∧ p.maxVal ≤ -1)
def APPiece.injectiveOn (p : APPiece) : Prop :=
  p.sl ≠ 0 ∨ p.hi ≤ p.lo + 1
lemma APPiece.bounds_of_mem {p : APPiece} {d : ℤ} (h : p.mem d) :
    p.minVal ≤ d ∧ d ≤ p.maxVal := by
  rcases h with ⟨j, hlo, hhi, rfl⟩
  simp only [APPiece.minVal, APPiece.maxVal]
  split_ifs with hsl
  · constructor <;> nlinarith
  · constructor <;> nlinarith
lemma APPiece.disjoint_of_separated {p q : APPiece} (hsep : p.separated q)
    {d : ℤ} (hp : p.mem d) (hq : q.mem d) : False := by
  have hb1 := p.bounds_of_mem hp
  have hb2 := q.bounds_of_mem hq
  rcases hsep with hlt | hgt | ⟨⟨a, ha⟩, ⟨b, hb⟩, hmod⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, hmod⟩
  · omega
  · omega
  · rcases hp with ⟨j1, _, _, hd1⟩; rcases hq with ⟨j2, _, _, hd2⟩
    rw [ha] at hd1; rw [hb] at hd2
    have hm1 : (2 * a * (j1 : ℤ)) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
    have hm2 : (2 * b * (j2 : ℤ)) % 2 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 2 _
    omega
  · rcases hp with ⟨j1, _, _, hd1⟩; rcases hq with ⟨j2, _, _, hd2⟩
    rw [ha] at hd1; rw [hb] at hd2
    have hm1 : (3 * a * (j1 : ℤ)) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 _
    have hm2 : (3 * b * (j2 : ℤ)) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 _
    omega
lemma APPiece.abs_ge_of_absGe {p : APPiece} {h : ℕ} (ha : p.absGe h)
    {d : ℤ} (hp : p.mem d) : (h : ℤ) ≤ |d| ∧ d ≠ 0 := by
  have hb := p.bounds_of_mem hp
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rw [abs_of_nonneg (by omega)]; omega
    · omega
  · constructor
    · rw [abs_of_neg (by omega)]; omega
    · omega
lemma APPiece.index_eq_of_eval_eq {p : APPiece} (hinj : p.injectiveOn)
    {j1 j2 : ℕ} (h1lo : p.lo ≤ j1) (h1hi : j1 < p.hi)
    (h2lo : p.lo ≤ j2) (h2hi : j2 < p.hi)
    (heq : p.sl * (j1 : ℤ) + p.off = p.sl * (j2 : ℤ) + p.off) : j1 = j2 := by
  rcases hinj with hsl | hsing
  · have : p.sl * (j1 : ℤ) = p.sl * (j2 : ℤ) := by omega
    have hjeq : (j1 : ℤ) = (j2 : ℤ) := mul_left_cancel₀ hsl this
    omega
  · omega

/-! ## Permutations inside label intervals -/

def paulsRaw (p j : ℕ) : ℕ :=
  let h := p / 2
  if j < h then 2 * j + 1 else 2 * (j - h)
lemma paulsRaw_lt {p j : ℕ} (hj : j < p) : paulsRaw p j < p := by
  simp only [paulsRaw]; split_ifs <;> omega
lemma paulsRaw_inj {p j1 j2 : ℕ}
    (heq : paulsRaw p j1 = paulsRaw p j2) : j1 = j2 := by
  simp only [paulsRaw] at heq; split_ifs at heq <;> omega
def bernEvenRaw (p j : ℕ) : ℕ :=
  let m := p / 2
  let c := m / 2 + 1
  if j < c then 2 * j + (m - 1)
  else if j < m then 2 * j - (m + 1)
  else if j < p - c then 2 * j + 2 - m
  else 2 * j + 2 - 3 * m
lemma bernEvenRaw_lt {p j : ℕ} (_hp : 8 ≤ p) (hmod : p % 6 = 2) (hj : j < p) :
    bernEvenRaw p j < p := by
  simp only [bernEvenRaw]; split_ifs <;> omega
lemma bernEvenRaw_inj {p j1 j2 : ℕ} (hp : 8 ≤ p) (hmod : p % 6 = 2)
    (h1 : j1 < p) (h2 : j2 < p) (heq : bernEvenRaw p j1 = bernEvenRaw p j2) : j1 = j2 := by
  let m := p / 2
  let c := m / 2 + 1
  have hm2 : p = 2 * m := by omega
  have hcm : m + 1 ≤ 2 * c := by omega
  have hpc : 3 * m ≤ 2 * (p - c) + 2 := by omega
  have heq' : (if j1 < c then 2 * j1 + (m - 1)
               else if j1 < m then 2 * j1 - (m + 1)
               else if j1 < p - c then 2 * j1 + 2 - m
               else 2 * j1 + 2 - 3 * m) =
              (if j2 < c then 2 * j2 + (m - 1)
               else if j2 < m then 2 * j2 - (m + 1)
               else if j2 < p - c then 2 * j2 + 2 - m
               else 2 * j2 + 2 - 3 * m) := heq
  split_ifs at heq' <;> omega
def bernOddRaw (p j : ℕ) : ℕ :=
  if j < p - 1 then bernEvenRaw (p - 1) j else p - 1
lemma bernOddRaw_lt {p j : ℕ} (hp : 9 ≤ p) (hmod : p % 6 = 3) (hj : j < p) :
    bernOddRaw p j < p := by
  simp only [bernOddRaw]
  split_ifs with h
  · have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) h; omega
  · omega
lemma bernOddRaw_inj {p j1 j2 : ℕ} (hp : 9 ≤ p) (hmod : p % 6 = 3)
    (h1 : j1 < p) (h2 : j2 < p) (heq : bernOddRaw p j1 = bernOddRaw p j2) : j1 = j2 := by
  simp only [bernOddRaw] at heq
  by_cases ha : j1 < p - 1 <;> by_cases hb : j2 < p - 1
  · rw [if_pos ha, if_pos hb] at heq
    exact bernEvenRaw_inj (p := p - 1) (by omega) (by omega) ha hb heq
  · rw [if_pos ha, if_neg hb] at heq
    have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) ha; omega
  · rw [if_neg ha, if_pos hb] at heq
    have := bernEvenRaw_lt (p := p - 1) (by omega) (by omega) hb; omega
  · omega
def queensRawBase (p j : ℕ) : ℕ :=
  if p % 6 = 2 then bernEvenRaw p j
  else if p % 6 = 3 then bernOddRaw p j
  else paulsRaw p j
lemma queensRawBase_lt {p j : ℕ} (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : queensRawBase p j < p := by
  simp only [queensRawBase]
  split_ifs with h2 h3
  · exact bernEvenRaw_lt (hp2 h2) h2 hj
  · exact bernOddRaw_lt (hp3 h3) h3 hj
  · exact paulsRaw_lt hj
lemma queensRawBase_inj {p j1 j2 : ℕ} (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : queensRawBase p j1 = queensRawBase p j2) : j1 = j2 := by
  simp only [queensRawBase] at heq
  split_ifs at heq with h2m h3m
  · exact bernEvenRaw_inj (hp2 h2m) h2m h1 h2 heq
  · exact bernOddRaw_inj (hp3 h3m) h3m h1 h2 heq
  · exact paulsRaw_inj heq
def queensSym (p : ℕ) (s : Fin 4) (j : ℕ) : ℕ :=
  match s.1 with
  | 0 => queensRawBase p j
  | 1 => p - 1 - queensRawBase p j
  | 2 => queensRawBase p (p - 1 - j)
  | _ => p - 1 - queensRawBase p (p - 1 - j)
lemma queensSym_lt {p j : ℕ} (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : queensSym p s j < p := by
  have hlt1 := queensRawBase_lt hp2 hp3 hj
  have hlt2 := queensRawBase_lt hp2 hp3 (j := p - 1 - j) (by omega)
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact hlt1
  | 1 => simp only [queensSym]; omega
  | 2 => exact hlt2
  | 3 => simp only [queensSym]; omega
  | n + 4 => omega
lemma queensSym_inj {p j1 j2 : ℕ} (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : queensSym p s j1 = queensSym p s j2) : j1 = j2 := by
  have hlt1 := queensRawBase_lt hp2 hp3 h1
  have hlt2 := queensRawBase_lt hp2 hp3 h2
  have hlt1' := queensRawBase_lt hp2 hp3 (j := p - 1 - j1) (by omega)
  have hlt2' := queensRawBase_lt hp2 hp3 (j := p - 1 - j2) (by omega)
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 => exact queensRawBase_inj hp2 hp3 h1 h2 heq
  | 1 => simp only [queensSym] at heq; exact queensRawBase_inj hp2 hp3 h1 h2 (by omega)
  | 2 =>
    simp only [queensSym] at heq
    have := queensRawBase_inj hp2 hp3 (j1 := p - 1 - j1) (j2 := p - 1 - j2) (by omega) (by omega) heq
    omega
  | 3 =>
    simp only [queensSym] at heq
    have := queensRawBase_inj hp2 hp3 (j1 := p - 1 - j1) (j2 := p - 1 - j2) (by omega) (by omega) (by omega)
    omega
  | n + 4 => omega
def bandMap (p : ℕ) (md : Fin 3) (s : Fin 4) (j : ℕ) : ℕ :=
  match md.1 with
  | 0 => j
  | 1 => p - 1 - j
  | _ => queensSym p s j
lemma bandMap_lt {p j : ℕ} (md : Fin 3) (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) : bandMap p md s j < p := by
  rcases md with ⟨mv, hmv⟩
  match mv with
  | 0 => exact hj
  | 1 => simp only [bandMap]; omega
  | 2 => exact queensSym_lt s hp2 hp3 hj
  | n + 3 => omega
lemma bandMap_inj {p j1 j2 : ℕ} (md : Fin 3) (s : Fin 4) (hp2 : p % 6 = 2 → 8 ≤ p)
    (hp3 : p % 6 = 3 → 9 ≤ p) (h1 : j1 < p) (h2 : j2 < p)
    (heq : bandMap p md s j1 = bandMap p md s j2) : j1 = j2 := by
  rcases md with ⟨mv, hmv⟩
  match mv with
  | 0 => exact heq
  | 1 => simp only [bandMap] at heq; omega
  | 2 => exact queensSym_inj s hp2 hp3 h1 h2 heq
  | n + 3 => omega
def bandVal (p L Mm1 : ℕ) (isLast m1End : Bool) (md : Fin 3) (s : Fin 4) (j : ℕ) : ℕ :=
  if !isLast then L + bandMap p md s j
  else match md.1 with
  | 2 =>
    let v := queensSym p s j
    if v = p - 1 then Mm1 else L + v
  | 0 =>
    if m1End then (if j = p - 1 then Mm1 else L + j)
    else (if j = 0 then Mm1 else L + (j - 1))
  | _ =>
    if m1End then (if j = p - 1 then Mm1 else L + (p - 2 - j))
    else (if j = 0 then Mm1 else L + (p - 1 - j))
lemma bandVal_mem {p L Mm1 j : ℕ} {isLast m1End : Bool} {md : Fin 3} {s : Fin 4}
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p) (hj : j < p) :
    (isLast = false ∧ L ≤ bandVal p L Mm1 isLast m1End md s j ∧ bandVal p L Mm1 isLast m1End md s j < L + p) ∨
    (isLast = true ∧ ((L ≤ bandVal p L Mm1 isLast m1End md s j ∧ bandVal p L Mm1 isLast m1End md s j < L + p - 1) ∨
                      bandVal p L Mm1 isLast m1End md s j = Mm1)) := by
  cases isLast with
  | false =>
    left
    have hlt := bandMap_lt md s hp2 hp3 hj
    simp only [bandVal, Bool.not_false, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  | true =>
    right; refine ⟨rfl, ?_⟩
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 1 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases m1End <;> split_ifs <;> omega
    | 2 =>
      have hlt := queensSym_lt s hp2 hp3 hj
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
    | n + 3 => omega
lemma bandVal_inj {p L Mm1 j1 j2 : ℕ} {isLast m1End : Bool} {md : Fin 3} {s : Fin 4}
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hMm1 : L + p - 1 ≤ Mm1)
    (h1 : j1 < p) (h2 : j2 < p)
    (heq : bandVal p L Mm1 isLast m1End md s j1 = bandVal p L Mm1 isLast m1End md s j2) :
    j1 = j2 := by
  cases isLast with
  | false =>
    simp only [bandVal, Bool.not_false, ↓reduceIte] at heq
    exact bandMap_inj md s hp2 hp3 h1 h2 (by omega)
  | true =>
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 1 =>
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      cases m1End <;> split_ifs at heq <;> omega
    | 2 =>
      have hlt1 := queensSym_lt s hp2 hp3 h1
      have hlt2 := queensSym_lt s hp2 hp3 h2
      simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heq
      split_ifs at heq with ha hb
      · exact queensSym_inj s hp2 hp3 h1 h2 (by omega)
      · omega
      · omega
      · exact queensSym_inj s hp2 hp3 h1 h2 (by omega)
    | n + 3 => omega
lemma inj_of_tag {α β γ : Type*} (f : α → β) (tag : α → γ) (reg : β → γ)
    (hreg : ∀ a, reg (f a) = tag a)
    (hloc : ∀ a₁ a₂, tag a₁ = tag a₂ → f a₁ = f a₂ → a₁ = a₂) :
    Function.Injective f := fun a₁ a₂ h =>
  hloc a₁ a₂ (by rw [← hreg a₁, ← hreg a₂, h]) h
lemma pair_idx_eq_of_pairwise_separated {α : Type*} {l : List (α × APPiece)}
    (hpw : (l.map Prod.snd).Pairwise APPiece.separated)
    {i j : Fin l.length} {d : ℤ}
    (hi : (l[i]).2.mem d) (hj : (l[j]).2.mem d) : i = j := by
  have hpw' := List.pairwise_iff_getElem.mp hpw
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact APPiece.disjoint_of_separated (by simpa using hpw' i.1 j.1 (by simp) (by simp) hlt) hi hj
  · exact APPiece.disjoint_of_separated (by simpa using hpw' j.1 i.1 (by simp) (by simp) hgt) hj hi

/-! ## Building labeled cycles from disjoint intervals -/

def bandArcDiff (M p1 : ℕ) (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ → ℕ) (kind : Fin 13) (j : ℕ) : ℤ :=
  match kind.1 with
  | 0  => ((M - 2 - j : ℕ) : ℤ) - (j : ℤ)
  | 1  => (x1 j : ℤ) - ((M - 2 - j : ℕ) : ℤ)
  | 2  => (y1 j : ℤ) - (x1 j : ℤ)
  | 3  => (z1 j : ℤ) - (y1 j : ℤ)
  | 4  => (j : ℤ) - (z1 j : ℤ)
  | 5  => ((M - 2 - (p1 + j) : ℕ) : ℤ) - ((p1 + j : ℕ) : ℤ)
  | 6  => (x2 j : ℤ) - ((M - 2 - (p1 + j) : ℕ) : ℤ)
  | 7  => (y2 j : ℤ) - (x2 j : ℤ)
  | 8  => (z2 j : ℤ) - (y2 j : ℤ)
  | 9  => ((p1 + j : ℕ) : ℤ) - (z2 j : ℤ)
  | 10 => (y3 j : ℤ) - (x3 j : ℤ)
  | 11 => (z3 j : ℤ) - (y3 j : ℤ)
  | _  => (x3 j : ℤ) - (z3 j : ℤ)
set_option maxHeartbeats 800000 in
lemma hasStateU_of_bandData
    {ks_H : List ℕ} (hG : HasCycleGDL ks_H)
    (a p1 p2 L_H : ℕ)
    (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ → ℕ)
    (hLH_lo : p1 + p2 ≤ L_H)
    (hLH_hi : L_H + ks_H.sum + (p1 + p2) + 1 ≤ 3 * a + 5 * (p1 + p2) + ks_H.sum)
    (reg : ℕ → Fin 12)
    (hreg_bot : ∀ i < p1 + p2, reg i = 0)
    (hreg_top : ∀ i < p1 + p2, reg (3 * a + 5 * (p1 + p2) + ks_H.sum - 2 - i) = 1)
    (hreg_H   : ∀ u < ks_H.sum, reg (L_H + u) = 2)
    (hx1_lt : ∀ j < p1, x1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx1_reg : ∀ j < p1, reg (x1 j) = 3)
    (hx1_inj : ∀ j1 < p1, ∀ j2 < p1, x1 j1 = x1 j2 → j1 = j2)
    (hy1_lt : ∀ j < p1, y1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy1_reg : ∀ j < p1, reg (y1 j) = 4)
    (hy1_inj : ∀ j1 < p1, ∀ j2 < p1, y1 j1 = y1 j2 → j1 = j2)
    (hz1_lt : ∀ j < p1, z1 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz1_reg : ∀ j < p1, reg (z1 j) = 5)
    (hz1_inj : ∀ j1 < p1, ∀ j2 < p1, z1 j1 = z1 j2 → j1 = j2)
    (hx2_lt : ∀ j < p2, x2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx2_reg : ∀ j < p2, reg (x2 j) = 6)
    (hx2_inj : ∀ j1 < p2, ∀ j2 < p2, x2 j1 = x2 j2 → j1 = j2)
    (hy2_lt : ∀ j < p2, y2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy2_reg : ∀ j < p2, reg (y2 j) = 7)
    (hy2_inj : ∀ j1 < p2, ∀ j2 < p2, y2 j1 = y2 j2 → j1 = j2)
    (hz2_lt : ∀ j < p2, z2 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz2_reg : ∀ j < p2, reg (z2 j) = 8)
    (hz2_inj : ∀ j1 < p2, ∀ j2 < p2, z2 j1 = z2 j2 → j1 = j2)
    (hx3_lt : ∀ j < a, x3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hx3_reg : ∀ j < a, reg (x3 j) = 9)
    (hx3_inj : ∀ j1 < a, ∀ j2 < a, x3 j1 = x3 j2 → j1 = j2)
    (hy3_lt : ∀ j < a, y3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hy3_reg : ∀ j < a, reg (y3 j) = 10)
    (hy3_inj : ∀ j1 < a, ∀ j2 < a, y3 j1 = y3 j2 → j1 = j2)
    (hz3_lt : ∀ j < a, z3 j < 3 * a + 5 * (p1 + p2) + ks_H.sum) (hz3_reg : ∀ j < a, reg (z3 j) = 11)
    (hz3_inj : ∀ j1 < a, ∀ j2 < a, z3 j1 = z3 j2 → j1 = j2)
    (pcs : List (Fin 13 × APPiece))
    (hpcs_sep : (pcs.map Prod.snd).Pairwise APPiece.separated)
    (hpcs_abs : ∀ kp ∈ pcs, kp.2.absGe ks_H.sum)
    (hpcs_inj : ∀ kp ∈ pcs, kp.2.injectiveOn)
    (hcov : ∀ (kind : Fin 13) (j : ℕ),
      (kind.1 < 5 → j < p1) → (5 ≤ kind.1 → kind.1 < 10 → j < p2) → (10 ≤ kind.1 → j < a) →
      ∃ idx : Fin pcs.length,
        (pcs[idx]).1 = kind ∧ (pcs[idx]).2.lo ≤ j ∧ j < (pcs[idx]).2.hi ∧
        bandArcDiff (3 * a + 5 * (p1 + p2) + ks_H.sum) p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j =
          (pcs[idx]).2.sl * (j : ℤ) + (pcs[idx]).2.off) :
    HasStateU (ks_H ++ List.replicate a 3) (List.replicate (p1 + p2) 5) := by
  rcases hG with ⟨fH, hfH_inj⟩
  let h := ks_H.sum; let b := p1 + p2; let M := 3 * a + 5 * b + h; let nH := ks_H.length
  let ks' := (ks_H ++ List.replicate a 3) ++ List.replicate b 5
  have hsum' : ks'.sum = M := by simp only [ks', M, h, b, List.sum_append, List.sum_replicate, smul_eq_mul]; omega
  have hks'_H : ∀ (c : Fin ks'.length) (hc : c.1 < nH), ks'[c] = ks_H[c.1]'hc := fun c hc => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc]
  have hks'_3 : ∀ (c : Fin ks'.length) (h1 : ¬ c.1 < nH) (h2 : c.1 < nH + a), ks'[c] = 3 := fun c h1 h2 => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by dsimp only [nH] at h1; omega), List.getElem_replicate]
  have hks'_5 : ∀ (c : Fin ks'.length) (h2 : ¬ c.1 < nH + a), ks'[c] = 5 := fun c h2 => by
    simp only [Fin.getElem_fin, ks']; rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  let gVal : Vert ks' → ℕ := fun v =>
    if h1 : v.1.1 < nH then
      L_H + (fH ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by have hv := v.2.2; have hL := hks'_H v.1 h1; simp only [Fin.getElem_fin] at hv hL ⊢; omega⟩⟩ : ℕ)
    else if v.1.1 < nH + a then
      let j := v.1.1 - nH
      if v.2.1 = 0 then x3 j else if v.2.1 = 1 then y3 j else z3 j
    else
      let i := v.1.1 - (nH + a)
      if v.2.1 = 0 then i else if v.2.1 = 1 then M - 2 - i
      else if i < p1 then (if v.2.1 = 2 then x1 i else if v.2.1 = 3 then y1 i else z1 i)
      else (if v.2.1 = 2 then x2 (i - p1) else if v.2.1 = 3 then y2 (i - p1) else z2 (i - p1))
  let vTag : Vert ks' → Fin 12 := fun v =>
    if v.1.1 < nH then 2
    else if v.1.1 < nH + a then (if v.2.1 = 0 then 9 else if v.2.1 = 1 then 10 else 11)
    else if v.2.1 = 0 then 0 else if v.2.1 = 1 then 1
    else if v.1.1 - (nH + a) < p1 then (if v.2.1 = 2 then 3 else if v.2.1 = 3 then 4 else 5)
    else (if v.2.1 = 2 then 6 else if v.2.1 = 3 then 7 else 8)
  have hgVal_lt : ∀ v : Vert ks', gVal v < M := by
    intro v; have hv1 := v.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1; dsimp only [gVal]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fH _).2 L_H) (by omega)
    · rw [dif_neg h1]; by_cases h2 : v.1.1 < nH + a
      · rw [if_pos h2]; split_ifs
        · exact hx3_lt _ (by omega)
        · exact hy3_lt _ (by omega)
        · exact hz3_lt _ (by omega)
      · rw [if_neg h2]; by_cases p0 : v.2.1 = 0
        · rw [if_pos p0]; omega
        · rw [if_neg p0]; by_cases p1' : v.2.1 = 1
          · rw [if_pos p1']; omega
          · rw [if_neg p1']; by_cases hp : v.1.1 - (nH + a) < p1
            · rw [if_pos hp]; split_ifs
              · exact hx1_lt _ hp
              · exact hy1_lt _ hp
              · exact hz1_lt _ hp
            · rw [if_neg hp]; split_ifs
              · exact hx2_lt _ (by omega)
              · exact hy2_lt _ (by omega)
              · exact hz2_lt _ (by omega)
  have hreg_eq : ∀ v : Vert ks', reg (gVal v) = vTag v := by
    intro v; have hv1 := v.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1; dsimp only [gVal, vTag]
    by_cases h1 : v.1.1 < nH
    · rw [dif_pos h1, if_pos h1]; exact hreg_H _ (fH _).2
    · rw [dif_neg h1, if_neg h1]
      by_cases h2 : v.1.1 < nH + a
      · rw [if_pos h2, if_pos h2]; split_ifs
        · exact hx3_reg _ (by omega)
        · exact hy3_reg _ (by omega)
        · exact hz3_reg _ (by omega)
      · rw [if_neg h2, if_neg h2]
        by_cases p0 : v.2.1 = 0
        · rw [if_pos p0, if_pos p0]; exact hreg_bot _ (by omega)
        · rw [if_neg p0, if_neg p0]; by_cases p1' : v.2.1 = 1
          · rw [if_pos p1', if_pos p1']; exact hreg_top _ (by omega)
          · rw [if_neg p1', if_neg p1']; by_cases hp : v.1.1 - (nH + a) < p1
            · rw [if_pos hp, if_pos hp]; split_ifs
              · exact hx1_reg _ hp
              · exact hy1_reg _ hp
              · exact hz1_reg _ hp
            · rw [if_neg hp, if_neg hp]; split_ifs
              · exact hx2_reg _ (by omega)
              · exact hy2_reg _ (by omega)
              · exact hz2_reg _ (by omega)
  have hgVal_inj : Function.Injective gVal := by
    refine inj_of_tag gVal vTag reg hreg_eq ?_
    intro v₁ v₂ htag heq
    have hv1 := v₁.1.2; have hv2 := v₂.1.2; simp only [ks', List.length_append, List.length_replicate] at hv1 hv2
    have hp1v := v₁.2.2; have hp2v := v₂.2.2
    dsimp only [vTag] at htag; dsimp only [gVal] at heq
    by_cases h1 : v₁.1.1 < nH <;> by_cases k1 : v₂.1.1 < nH
    · rw [dif_pos h1, dif_pos k1] at heq
      let u₁ : Vert ks_H := ⟨⟨v₁.1.1, h1⟩, ⟨v₁.2.1, by have hL := hks'_H v₁.1 h1; simp only [Fin.getElem_fin] at hp1v hL ⊢; omega⟩⟩
      let u₂ : Vert ks_H := ⟨⟨v₂.1.1, k1⟩, ⟨v₂.2.1, by have hL := hks'_H v₂.1 k1; simp only [Fin.getElem_fin] at hp2v hL ⊢; omega⟩⟩
      change L_H + (fH u₁ : ℕ) = L_H + (fH u₂ : ℕ) at heq
      have hu : u₁ = u₂ := fH.injective (Fin.ext (by omega))
      exact vert_ext (congrArg (fun x => x.1.1) hu) (congrArg (fun x => x.2.1) hu)
    · rw [if_pos h1, if_neg k1] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · rw [if_neg h1, if_pos k1] at htag; split_ifs at htag <;> exact absurd htag (by decide)
    · rw [dif_neg h1, dif_neg k1] at heq; rw [if_neg h1, if_neg k1] at htag
      by_cases h2 : v₁.1.1 < nH + a <;> by_cases k2 : v₂.1.1 < nH + a
      · rw [if_pos h2, if_pos k2] at heq htag
        have hl1 := hks'_3 v₁.1 h1 h2; have hl2 := hks'_3 v₂.1 k1 k2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
        split_ifs at heq htag <;> try exact absurd htag (by decide)
        · have := hx3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
        · have := hy3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
        · have := hz3_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
      · rw [if_pos h2, if_neg k2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
      · rw [if_neg h2, if_pos k2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
      · rw [if_neg h2, if_neg k2] at heq htag
        have hl1 := hks'_5 v₁.1 h2; have hl2 := hks'_5 v₂.1 k2; simp only [Fin.getElem_fin] at hp1v hp2v hl1 hl2
        by_cases p01 : v₁.2.1 = 0 <;> by_cases p02 : v₂.2.1 = 0
        · rw [if_pos p01, if_pos p02] at heq; exact vert_ext (by omega) (by omega)
        · rw [if_pos p01, if_neg p02] at htag; split_ifs at htag <;> exact absurd htag (by decide)
        · rw [if_neg p01, if_pos p02] at htag; split_ifs at htag <;> exact absurd htag (by decide)
        · rw [if_neg p01, if_neg p02] at heq htag
          by_cases p11 : v₁.2.1 = 1 <;> by_cases p12 : v₂.2.1 = 1
          · rw [if_pos p11, if_pos p12] at heq; exact vert_ext (by omega) (by omega)
          · rw [if_pos p11, if_neg p12] at htag; split_ifs at htag <;> exact absurd htag (by decide)
          · rw [if_neg p11, if_pos p12] at htag; split_ifs at htag <;> exact absurd htag (by decide)
          · rw [if_neg p11, if_neg p12] at heq htag
            by_cases f1 : v₁.1.1 - (nH + a) < p1 <;> by_cases f2 : v₂.1.1 - (nH + a) < p1
            · rw [if_pos f1, if_pos f2] at heq htag; split_ifs at heq htag <;> try exact absurd htag (by decide)
              · have := hx1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
              · have := hy1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
              · have := hz1_inj _ f1 _ f2 heq; exact vert_ext (by omega) (by omega)
            · rw [if_pos f1, if_neg f2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
            · rw [if_neg f1, if_pos f2] at htag; split_ifs at htag <;> exact absurd htag (by decide)
            · rw [if_neg f1, if_neg f2] at heq htag; split_ifs at heq htag <;> try exact absurd htag (by decide)
              · have := hx2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
              · have := hy2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
              · have := hz2_inj _ (by omega) _ (by omega) heq; exact vert_ext (by omega) (by omega)
  let gFin : Vert ks' → Fin ks'.sum := fun v => ⟨gVal v, by rw [hsum']; exact hgVal_lt v⟩
  let f' : Vert ks' ≃ Fin ks'.sum :=
    Equiv.ofBijective gFin ((Fintype.bijective_iff_injective_and_card gFin).mpr
      ⟨fun _ _ h => hgVal_inj (congrArg Fin.val h), by rw [card_vert_eq_sum, Fintype.card_fin]⟩)
  have harc : ∀ v : Vert ks',
      (∃ u : Vert ks_H, v.1.1 = u.1.1 ∧ v.2.1 = u.2.1 ∧
        ((gVal (next v) : ℤ) - gVal v) = ((fH (next u) : ℕ) : ℤ) - (fH u : ℕ)) ∨
      (∃ (kind : Fin 13) (j : ℕ),
        (kind.1 < 5 → j < p1 ∧ v.1.1 = nH + a + j ∧ v.2.1 = kind.1) ∧
        (5 ≤ kind.1 → kind.1 < 10 → j < p2 ∧ v.1.1 = nH + a + p1 + j ∧ v.2.1 = kind.1 - 5) ∧
        (10 ≤ kind.1 → j < a ∧ v.1.1 = nH + j ∧ v.2.1 = kind.1 - 10) ∧
        ((gVal (next v) : ℤ) - gVal v) = bandArcDiff M p1 x1 y1 z1 x2 y2 z2 x3 y3 z3 kind j) := by
    intro v; have hv1 := v.1.2; have hv2 := v.2.2; simp only [ks', List.length_append, List.length_replicate] at hv1
    have hnv : (next v).2.1 = if v.2.1 + 1 < ks'[v.1] then v.2.1 + 1 else 0 := finRotate_val_eq _ v.2
    by_cases h1 : v.1.1 < nH
    · left; have hL := hks'_H v.1 h1
      let u : Vert ks_H := ⟨⟨v.1.1, h1⟩, ⟨v.2.1, by simp only [Fin.getElem_fin] at hv2 hL ⊢; omega⟩⟩
      refine ⟨u, rfl, rfl, ?_⟩
      have hg1 : gVal v = L_H + (fH u : ℕ) := by dsimp only [gVal]; rw [dif_pos h1]
      have hg2 : gVal (next v) = L_H + (fH (next u) : ℕ) := by
        dsimp only [gVal]; rw [dif_pos (show (next v).1.1 < nH from h1)]
        congr 1; apply congrArg (fun x : Vert ks_H => (fH x : ℕ))
        refine vert_ext (a := _) (b := _) rfl ?_
        dsimp only [u, next]; simp only [finRotate_val_eq, Fin.getElem_fin]
        by_cases hlt : v.2.1 + 1 < ks'[v.1.1]'v.1.2
        · rw [if_pos hlt, if_pos (by simp only [Fin.getElem_fin] at hL; omega)]
        · rw [if_neg hlt, if_neg (by simp only [Fin.getElem_fin] at hL; omega)]
      omega
    · right; by_cases h2 : v.1.1 < nH + a
      · have hL := hks'_3 v.1 h1 h2; simp only [Fin.getElem_fin] at hv2 hL
        have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then x3 (v.1.1 - nH) else if w.2.1 = 1 then y3 (v.1.1 - nH) else z3 (v.1.1 - nH) := fun w hw => by
          have hw1 := congrArg Fin.val hw; dsimp only [gVal]; rw [dif_neg (by omega), if_pos (by omega), hw1]
        have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
        rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 by omega) with vp | vp | vp
        · refine ⟨10, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 1 := by rw [hnv, if_pos (by simp only [Fin.getElem_fin]; omega)]; omega
          rw [hg1, hg2, vp, hnp]; rfl
        · refine ⟨11, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 2 := by rw [hnv, if_pos (by simp only [Fin.getElem_fin]; omega)]; omega
          rw [hg1, hg2, vp, hnp]; rfl
        · refine ⟨12, v.1.1 - nH, fun h => by omega, fun h => by omega, fun _ => ⟨by omega, by omega, by omega⟩, ?_⟩
          have hnp : (next v).2.1 = 0 := by rw [hnv, if_neg (by simp only [Fin.getElem_fin]; omega)]
          rw [hg1, hg2, vp, hnp]; rfl
      · have hL := hks'_5 v.1 h2; simp only [Fin.getElem_fin] at hv2 hL
        by_cases hp1i : v.1.1 - (nH + a) < p1
        · have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then v.1.1 - (nH + a) else if w.2.1 = 1 then M - 2 - (v.1.1 - (nH + a))
              else if w.2.1 = 2 then x1 (v.1.1 - (nH + a)) else if w.2.1 = 3 then y1 (v.1.1 - (nH + a)) else z1 (v.1.1 - (nH + a)) := fun w hw => by
            have hw1 := congrArg Fin.val hw; dsimp only [gVal]; rw [dif_neg (by omega), if_neg (by omega), hw1]; split_ifs <;> rfl
          have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
          have hnp : (next v).2.1 = (v.2.1 + 1) % 5 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
          refine ⟨⟨v.2.1, by omega⟩, v.1.1 - (nH + a), fun _ => ⟨hp1i, by omega, rfl⟩, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega, ?_⟩
          rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only [hg1, hg2, hnp, vp, bandArcDiff]; rfl)
        · have hgv : ∀ w : Vert ks', w.1 = v.1 → gVal w = if w.2.1 = 0 then p1 + (v.1.1 - (nH + a) - p1) else if w.2.1 = 1 then M - 2 - (p1 + (v.1.1 - (nH + a) - p1))
              else if w.2.1 = 2 then x2 (v.1.1 - (nH + a) - p1) else if w.2.1 = 3 then y2 (v.1.1 - (nH + a) - p1) else z2 (v.1.1 - (nH + a) - p1) := fun w hw => by
            have hw1 := congrArg Fin.val hw; have hi_eq : p1 + (v.1.1 - (nH + a) - p1) = v.1.1 - (nH + a) := by omega
            dsimp only [gVal]; rw [dif_neg (by omega), if_neg (by omega), hw1]; split_ifs <;> first | exact hi_eq.symm | (rw [hi_eq]) | rfl
          have hg1 := hgv v rfl; have hg2 := hgv (next v) rfl
          have hnp : (next v).2.1 = (v.2.1 + 1) % 5 := by rw [hnv]; simp only [Fin.getElem_fin]; split_ifs <;> omega
          refine ⟨⟨5 + v.2.1, by omega⟩, v.1.1 - (nH + a) - p1, fun h => by dsimp only at h; omega, fun _ _ => ⟨by omega, by omega, by dsimp only; omega⟩, fun h => by dsimp only at h; omega, ?_⟩
          rcases (show v.2.1 = 0 ∨ v.2.1 = 1 ∨ v.2.1 = 2 ∨ v.2.1 = 3 ∨ v.2.1 = 4 by omega) with vp | vp | vp | vp | vp <;>
            (simp only [hg1, hg2, hnp, vp, bandArcDiff]; rfl)
  refine ⟨fun i => by simp, f', ?_, fun i => ?_⟩
  · intro v₁ v₂ hdiff
    have hdiff' : (gVal (next v₁) : ℤ) - gVal v₁ = (gVal (next v₂) : ℤ) - gVal v₂ := hdiff
    rcases harc v₁ with ⟨u₁, hc₁, hp₁, hd₁⟩ | ⟨k₁, j₁, hk₁a, hk₁b, hk₁c, hd₁⟩ <;>
    rcases harc v₂ with ⟨u₂, hc₂, hp₂, hd₂⟩ | ⟨k₂, j₂, hk₂a, hk₂b, hk₂c, hd₂⟩
    · have hu : u₁ = u₂ := hfH_inj (by linarith); exact vert_ext (by rw [hc₁, hc₂, hu]) (by rw [hp₁, hp₂, hu])
    · rcases hcov k₂ j₂ (fun c => (hk₂a c).1) (fun c1 c2 => (hk₂b c1 c2).1) (fun c => (hk₂c c).1) with ⟨idx, _, hlo, hhi, hev⟩
      have habs := APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₂, hlo, hhi, hd₂.trans hev⟩
      have ha := (fH u₁).2; have hb := (fH (next u₁)).2; have : |((gVal (next v₂) : ℤ) - gVal v₂)| < (h : ℤ) := by rw [← hdiff', hd₁, abs_lt]; omega
      omega
    · rcases hcov k₁ j₁ (fun c => (hk₁a c).1) (fun c1 c2 => (hk₁b c1 c2).1) (fun c => (hk₁c c).1) with ⟨idx, _, hlo, hhi, hev⟩
      have habs := APPiece.abs_ge_of_absGe (hpcs_abs _ (List.getElem_mem idx.2)) ⟨j₁, hlo, hhi, hd₁.trans hev⟩
      have ha := (fH u₂).2; have hb := (fH (next u₂)).2; have : |((gVal (next v₁) : ℤ) - gVal v₁)| < (h : ℤ) := by rw [hdiff', hd₂, abs_lt]; omega
      omega
    · rcases hcov k₁ j₁ (fun c => (hk₁a c).1) (fun c1 c2 => (hk₁b c1 c2).1) (fun c => (hk₁c c).1) with ⟨idx₁, hkind₁, hlo₁, hhi₁, hev₁⟩
      rcases hcov k₂ j₂ (fun c => (hk₂a c).1) (fun c1 c2 => (hk₂b c1 c2).1) (fun c => (hk₂c c).1) with ⟨idx₂, hkind₂, hlo₂, hhi₂, hev₂⟩
      have hidx := pair_idx_eq_of_pairwise_separated hpcs_sep ⟨j₁, hlo₁, hhi₁, hd₁.trans hev₁⟩ ⟨j₂, hlo₂, hhi₂, hdiff'.trans (hd₂.trans hev₂)⟩
      subst hidx; have hkeq := hkind₁.symm.trans hkind₂; subst hkeq
      have hjeq := APPiece.index_eq_of_eval_eq (hpcs_inj _ (List.getElem_mem idx₁.2)) hlo₁ hhi₁ hlo₂ hhi₂
        (by simp only [Fin.getElem_fin] at hev₁ hev₂ ⊢; rw [← hev₁, ← hd₁, hdiff', hd₂, hev₂])
      subst hjeq
      by_cases c1 : k₁.1 < 5
      · have := hk₁a c1; have := hk₂a c1; exact vert_ext (by omega) (by omega)
      · by_cases c2 : k₁.1 < 10
        · have := hk₁b (by omega) c2; have := hk₂b (by omega) c2; exact vert_ext (by omega) (by omega)
        · have := hk₁c (by omega); have := hk₂c (by omega); exact vert_ext (by omega) (by omega)
  · have hi : i.1 < b := by simpa [b] using i.2
    let cidx : Fin ks'.length := ⟨(ks_H ++ List.replicate a 3).length + i.1, by simp [ks', b]; omega⟩
    have hc1 : ¬ (cidx.1 < nH) := by simp [cidx, nH]; omega
    have hc2 : ¬ (cidx.1 < nH + a) := by simp [cidx, nH]
    have hsub : cidx.1 - (nH + a) = i.1 := by simp [cidx, nH]
    exact ⟨by change gVal ⟨cidx, ⟨0, _⟩⟩ = i.1; dsimp only [gVal]; rw [dif_neg hc1, if_neg hc2, if_pos rfl, hsub],
           by change gVal ⟨cidx, ⟨1, _⟩⟩ = ks'.sum - 2 - i.1; dsimp only [gVal]; rw [dif_neg hc1, if_neg hc2, hsum', if_neg (by decide), if_pos rfl, hsub]⟩

/-! ## Checking bounds uniformly in the progression parameter -/

structure Aff3 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
deriving DecidableEq
def Aff3.eval (L : Aff3) (k m : ℤ) : ℤ := L.c0 + L.c1 * k + L.c2 * m
def aC (c : ℤ) : Aff3 := ⟨c, 0, 0⟩
def aAdd (x y : Aff3) : Aff3 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def aSub (x y : Aff3) : Aff3 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def aNeg (x : Aff3) : Aff3 := ⟨-x.c0, -x.c1, -x.c2⟩
def aSc (c : ℤ) (x : Aff3) : Aff3 := ⟨c * x.c0, c * x.c1, c * x.c2⟩
lemma Aff3.eval_aC (c k m : ℤ) : (aC c).eval k m = c := by simp [Aff3.eval, aC]
lemma Aff3.eval_aAdd (x y : Aff3) (k m : ℤ) : (aAdd x y).eval k m = x.eval k m + y.eval k m := by
  simp only [Aff3.eval, aAdd]; ring
lemma Aff3.eval_aSub (x y : Aff3) (k m : ℤ) : (aSub x y).eval k m = x.eval k m - y.eval k m := by
  simp only [Aff3.eval, aSub]; ring
lemma Aff3.eval_aNeg (x : Aff3) (k m : ℤ) : (aNeg x).eval k m = -x.eval k m := by
  simp only [Aff3.eval, aNeg]; ring
lemma Aff3.eval_aSc (c : ℤ) (x : Aff3) (k m : ℤ) : (aSc c x).eval k m = c * x.eval k m := by
  simp only [Aff3.eval, aSc]; ring
def aHalf (x : Aff3) (rem2 : ℤ) : Aff3 :=
  ⟨(x.c0 - rem2) / 2, x.c1 / 2, x.c2 / 2⟩
def aHalfValid (x : Aff3) (rem2 : ℤ) : Bool :=
  decide ((x.c0 - rem2) % 2 = 0) && decide (x.c1 % 2 = 0) && decide (x.c2 % 2 = 0)
lemma Aff3.eval_aHalf {x : Aff3} {rem2 k m : ℤ} (hv : aHalfValid x rem2 = true) :
    2 * (aHalf x rem2).eval k m + rem2 = x.eval k m := by
  simp only [aHalfValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨h0, h1⟩, h2⟩
  have h0' : 2 * ((x.c0 - rem2) / 2) + rem2 = x.c0 := by omega
  have h1' : 2 * (x.c1 / 2) = x.c1 := by omega
  have h2' : 2 * (x.c2 / 2) = x.c2 := by omega
  have h1k : 2 * (x.c1 / 2 * k) = x.c1 * k := by rw [← mul_assoc, h1']
  have h2m : 2 * (x.c2 / 2 * m) = x.c2 * m := by rw [← mul_assoc, h2']
  simp only [Aff3.eval, aHalf]
  linarith
def linGeBool (L : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  if L.c2 == 0 then
    if L.c1 == 0 then decide (rhs ≤ L.c0)
    else decide (0 ≤ L.c1) && decide (rhs ≤ L.c0 + kmin * L.c1)
  else
    let c0 := L.c0 - rhs
    if 0 ≤ L.c2 then
      let sl := L.c1 * qlo + L.c2 * plo
      decide (0 ≤ sl) && decide (0 ≤ c0 * qlo + L.c2 * dlo + kmin * sl)
    else
      let sl := L.c1 * qhi + L.c2 * phi
      decide (0 ≤ sl) && decide (0 ≤ c0 * qhi + L.c2 * dhi + kmin * sl)
lemma linGeBool_sound {L : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linGeBool L rhs kmin plo qlo dlo phi qhi dhi = true) :
    rhs ≤ L.eval k m := by
  simp only [linGeBool] at hb
  split_ifs at hb with hc20 hc10 hc2
  · have h2 : L.c2 = 0 := beq_iff_eq.mp hc20
    have h1 : L.c1 = 0 := beq_iff_eq.mp hc10
    simp only [Aff3.eval, h1, h2, zero_mul, add_zero]; exact of_decide_eq_true hb
  · have h2 : L.c2 = 0 := beq_iff_eq.mp hc20
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hmul : kmin * L.c1 ≤ k * L.c1 := Int.mul_le_mul_of_nonneg_right hk hb.1
    simp only [Aff3.eval, h2, zero_mul, add_zero]; linarith [hb.2]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨hsl, h0⟩
    have h1 : 0 ≤ (L.eval k m - rhs) * qlo := by
      have hmul : L.c2 * (plo * k + dlo) ≤ L.c2 * (qlo * m) :=
        Int.mul_le_mul_of_nonneg_left hlo hc2
      have hksl : kmin * (L.c1 * qlo + L.c2 * plo) ≤ k * (L.c1 * qlo + L.c2 * plo) :=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid : (L.eval k m - rhs) * qlo =
          (L.c0 - rhs) * qlo + k * (L.c1 * qlo + L.c2 * plo) + (L.c2 * (qlo * m) - L.c2 * (plo * k)) := by
        simp only [Aff3.eval]; ring
      linarith
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨hsl, h0⟩
    have hc2_neg : 0 ≤ -L.c2 := by omega
    have h1 : 0 ≤ (L.eval k m - rhs) * qhi := by
      have hmul : (-L.c2) * (qhi * m) ≤ (-L.c2) * (phi * k + dhi) :=
        Int.mul_le_mul_of_nonneg_left hhi hc2_neg
      have hksl : kmin * (L.c1 * qhi + L.c2 * phi) ≤ k * (L.c1 * qhi + L.c2 * phi) :=
        Int.mul_le_mul_of_nonneg_right hk hsl
      have hid : (L.eval k m - rhs) * qhi =
          (L.c0 - rhs) * qhi + k * (L.c1 * qhi + L.c2 * phi) + ((-L.c2) * (phi * k) - (-L.c2) * (qhi * m)) := by
        simp only [Aff3.eval]; ring
      linarith
    nlinarith
def linSubGeBool (A B : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let c2 := A.c2 - B.c2
  if c2 == 0 then
    let c1 := A.c1 - B.c1
    if c1 == 0 then decide (rhs ≤ A.c0 - B.c0)
    else decide (0 ≤ c1) && decide (rhs ≤ A.c0 - B.c0 + kmin * c1)
  else
    let c0 := A.c0 - B.c0 - rhs
    if 0 ≤ c2 then
      let sl := (A.c1 - B.c1) * qlo + c2 * plo
      decide (0 ≤ sl) && decide (0 ≤ c0 * qlo + c2 * dlo + kmin * sl)
    else
      let sl := (A.c1 - B.c1) * qhi + c2 * phi
      decide (0 ≤ sl) && decide (0 ≤ c0 * qhi + c2 * dhi + kmin * sl)
lemma linSubGeBool_sound {A B : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linSubGeBool A B rhs kmin plo qlo dlo phi qhi dhi = true) :
    rhs ≤ A.eval k m - B.eval k m := by
  have h := linGeBool_sound hqlo hqhi hk hlo hhi (L := aSub A B) hb
  rwa [Aff3.eval_aSub] at h
def linLeBool (L : Aff3) (rhs kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linGeBool (aNeg L) (-rhs) kmin plo qlo dlo phi qhi dhi
lemma linLeBool_sound {L : Aff3} {rhs kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : linLeBool L rhs kmin plo qlo dlo phi qhi dhi = true) :
    L.eval k m ≤ rhs := by
  have h := linGeBool_sound hqlo hqhi hk hlo hhi hb
  rw [Aff3.eval_aNeg] at h; omega
structure SymPiece where
  lo : Aff3
  hi : Aff3
  sl : ℤ
  off : Aff3
deriving DecidableEq
def SymPiece.toAP (sp : SymPiece) (k m : ℤ) : APPiece :=
  ⟨(sp.lo.eval k m).toNat, (sp.hi.eval k m).toNat, sp.sl, sp.off.eval k m⟩
def SymPiece.minAff (sp : SymPiece) : Aff3 :=
  if 0 ≤ sp.sl then aAdd (aSc sp.sl sp.lo) sp.off
  else aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off
def SymPiece.maxAff (sp : SymPiece) : Aff3 :=
  if 0 ≤ sp.sl then aAdd (aSc sp.sl (aSub sp.hi (aC 1))) sp.off
  else aAdd (aSc sp.sl sp.lo) sp.off
lemma SymPiece.toAP_min_max {sp : SymPiece} {k m : ℤ}
    (hlo0 : 0 ≤ sp.lo.eval k m) (hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m) :
    (sp.toAP k m).minVal = sp.minAff.eval k m ∧
    (sp.toAP k m).maxVal = sp.maxAff.eval k m := by
  have hloN : ((sp.lo.eval k m).toNat : ℤ) = sp.lo.eval k m := Int.toNat_of_nonneg hlo0
  have hhi0 : 0 ≤ sp.hi.eval k m := by omega
  have hhiN : ((sp.hi.eval k m).toNat : ℤ) = sp.hi.eval k m := Int.toNat_of_nonneg hhi0
  simp only [SymPiece.toAP, APPiece.minVal, APPiece.maxVal, SymPiece.minAff, SymPiece.maxAff, hloN, hhiN]
  split_ifs with hsl <;>
    simp only [Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, and_self]
def SymPiece.normSingleton (sp : SymPiece) : SymPiece :=
  if sp.minAff == sp.maxAff then ⟨sp.lo, sp.hi, 0, sp.minAff⟩ else sp
lemma SymPiece.normSingleton_eval {sp : SymPiece} {k m : ℤ} {j : ℕ}
    (hlo0 : 0 ≤ sp.lo.eval k m) (hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m)
    (hlo : (sp.lo.eval k m).toNat ≤ j) (hhi : j < (sp.hi.eval k m).toNat) :
    sp.sl * (j : ℤ) + sp.off.eval k m =
      sp.normSingleton.sl * (j : ℤ) + sp.normSingleton.off.eval k m ∧
    sp.normSingleton.lo = sp.lo ∧ sp.normSingleton.hi = sp.hi := by
  simp only [SymPiece.normSingleton]
  split_ifs with hEq
  · have hEq' : sp.minAff = sp.maxAff := beq_iff_eq.mp hEq
    have hmn := SymPiece.toAP_min_max hlo0 hdiff
    have hloN : ((sp.lo.eval k m).toNat : ℤ) = sp.lo.eval k m := Int.toNat_of_nonneg hlo0
    have hhiN : ((sp.hi.eval k m).toNat : ℤ) = sp.hi.eval k m := Int.toNat_of_nonneg (by omega)
    have hj_ge : sp.lo.eval k m ≤ (j : ℤ) := by omega
    have hj_le : (j : ℤ) ≤ sp.hi.eval k m - 1 := by omega
    have hmeq : (sp.toAP k m).minVal = (sp.toAP k m).maxVal := by rw [hmn.1, hmn.2, hEq']
    simp only [SymPiece.toAP, APPiece.minVal, APPiece.maxVal, hloN, hhiN] at hmeq
    have hval : sp.sl * (j : ℤ) + sp.off.eval k m = (sp.toAP k m).minVal := by
      simp only [SymPiece.toAP, APPiece.minVal, hloN, hhiN]
      split_ifs at hmeq ⊢ with hsl
      · by_cases hsz : sp.sl = 0
        · rw [hsz]; simp
        · have hlh : sp.lo.eval k m = sp.hi.eval k m - 1 := by
            have h0 : sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1)) = 0 := by linarith
            rcases mul_eq_zero.mp h0 with h | h <;> omega
          have hjeq : (j : ℤ) = sp.lo.eval k m := by omega
          rw [hjeq]
      · have hlh : sp.lo.eval k m = sp.hi.eval k m - 1 := by
          have h0 : sp.sl * (sp.lo.eval k m - (sp.hi.eval k m - 1)) = 0 := by linarith
          rcases mul_eq_zero.mp h0 with h | h <;> omega
        have hjeq : (j : ℤ) = sp.hi.eval k m - 1 := by omega
        rw [hjeq]
    refine ⟨?_, rfl, rfl⟩
    simp only [zero_mul, zero_add]
    rw [hval, hmn.1]
  · exact ⟨rfl, rfl, rfl⟩
def checkPieceBool (sp : SymPiece) (hAff : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let spn := sp.normSingleton
  let mn := spn.minAff
  let mx := spn.maxAff
  linGeBool sp.lo 0 kmin plo qlo dlo phi qhi dhi &&
  linGeBool (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi &&
  (decide (spn.sl ≠ 0) || linLeBool (aSub sp.hi sp.lo) 1 kmin plo qlo dlo phi qhi dhi) &&
  ((linGeBool (aSub mn hAff) 0 kmin plo qlo dlo phi qhi dhi &&
    linGeBool mn 1 kmin plo qlo dlo phi qhi dhi) ||
   (linLeBool (aAdd mx hAff) 0 kmin plo qlo dlo phi qhi dhi &&
    linLeBool mx (-1) kmin plo qlo dlo phi qhi dhi))
structure PrePiece where
  sl : ℤ
  off : Aff3
  mn : Aff3
  mx : Aff3
def mkPrePiece (sp : SymPiece) : PrePiece :=
  let p := sp.normSingleton
  ⟨p.sl, p.off, p.minAff, p.maxAff⟩
def checkPairSepPreRest (p1 p2 : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linSubGeBool p1.mn p2.mx 1 kmin plo qlo dlo phi qhi dhi ||
  (decide (p1.sl % 2 = 0) && decide (p2.sl % 2 = 0) &&
   decide ((p1.off.c1 - p2.off.c1) % 2 = 0) && decide ((p1.off.c2 - p2.off.c2) % 2 = 0) &&
   decide ((p1.off.c0 - p2.off.c0) % 2 ≠ 0)) ||
  (decide (p1.sl % 3 = 0) && decide (p2.sl % 3 = 0) &&
   decide ((p1.off.c1 - p2.off.c1) % 3 = 0) && decide ((p1.off.c2 - p2.off.c2) % 3 = 0) &&
   decide ((p1.off.c0 - p2.off.c0) % 3 ≠ 0))
def checkPairSepPre (p1 p2 : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  linSubGeBool p2.mn p1.mx 1 kmin plo qlo dlo phi qhi dhi ||
  checkPairSepPreRest p1 p2 kmin plo qlo dlo phi qhi dhi
def checkPairSepBool (sp1 sp2 : SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  checkPairSepPre (mkPrePiece sp1) (mkPrePiece sp2) kmin plo qlo dlo phi qhi dhi
def checkAllPairSepPre (pcs : List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  match pcs with
  | [] => true
  | p :: rest =>
    rest.all (fun q => checkPairSepPre p q kmin plo qlo dlo phi qhi dhi) &&
    checkAllPairSepPre rest kmin plo qlo dlo phi qhi dhi
def insSortK (x : ℤ × PrePiece) : List (ℤ × PrePiece) → List (ℤ × PrePiece)
  | [] => [x]
  | y :: ys => if decide (x.1 ≤ y.1) then x :: y :: ys else y :: insSortK x ys
def sortPreK : List (ℤ × PrePiece) → List (ℤ × PrePiece)
  | [] => []
  | x :: xs => insSortK x (sortPreK xs)
def sortPre (k0 m0 : ℤ) (xs : List PrePiece) : List PrePiece :=
  (sortPreK (xs.map fun p => (p.mn.eval k0 m0, p))).map Prod.snd
def isMonoMn (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => linSubGeBool q.mn p.mn 0 kmin plo qlo dlo phi qhi dhi && isMonoMn kmin plo qlo dlo phi qhi dhi (q :: rest)
def sweepOne (p : PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | q :: rest =>
    if linSubGeBool q.mn p.mx 1 kmin plo qlo dlo phi qhi dhi then true
    else checkPairSepPreRest p q kmin plo qlo dlo phi qhi dhi && sweepOne p kmin plo qlo dlo phi qhi dhi rest
def sweepAll (kmin plo qlo dlo phi qhi dhi : ℤ) : List PrePiece → Bool
  | [] => true
  | p :: rest => sweepOne p kmin plo qlo dlo phi qhi dhi rest && sweepAll kmin plo qlo dlo phi qhi dhi rest
def checkAllPairSepFast (pcs : List PrePiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  let sp := sortPre kmin ((plo * kmin + dlo + qlo - 1) / qlo) pcs
  if isMonoMn kmin plo qlo dlo phi qhi dhi sp then sweepAll kmin plo qlo dlo phi qhi dhi sp
  else checkAllPairSepPre pcs kmin plo qlo dlo phi qhi dhi
def checkTrapezoidBool (pcs : List SymPiece) (hAff : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Bool :=
  pcs.all (fun p => checkPieceBool p hAff kmin plo qlo dlo phi qhi dhi) &&
  checkAllPairSepFast (pcs.map mkPrePiece) kmin plo qlo dlo phi qhi dhi
lemma checkPieceBool_sound {sp : SymPiece} {hAff : Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {h : ℕ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hh : hAff.eval k m = (h : ℤ))
    (hb : checkPieceBool sp hAff kmin plo qlo dlo phi qhi dhi = true) :
    0 ≤ sp.lo.eval k m ∧
    1 ≤ sp.hi.eval k m - sp.lo.eval k m ∧
    (sp.normSingleton.toAP k m).injectiveOn ∧
    (sp.normSingleton.toAP k m).absGe h := by
  simp only [checkPieceBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨hb_lo, hb_hi⟩, hb_inj⟩, hb_abs⟩
  have hlo0 : 0 ≤ sp.lo.eval k m := linGeBool_sound hqlo hqhi hk hlo hhi hb_lo
  have hdiff : 1 ≤ sp.hi.eval k m - sp.lo.eval k m := by
    have := linGeBool_sound hqlo hqhi hk hlo hhi hb_hi
    rwa [Aff3.eval_aSub] at this
  have hloN_eq : sp.normSingleton.lo = sp.lo := by
    simp only [SymPiece.normSingleton]; split_ifs <;> rfl
  have hhiN_eq : sp.normSingleton.hi = sp.hi := by
    simp only [SymPiece.normSingleton]; split_ifs <;> rfl
  have hlo0' : 0 ≤ sp.normSingleton.lo.eval k m := by rw [hloN_eq]; exact hlo0
  have hdiff' : 1 ≤ sp.normSingleton.hi.eval k m - sp.normSingleton.lo.eval k m := by
    rw [hloN_eq, hhiN_eq]; exact hdiff
  have hmn := SymPiece.toAP_min_max hlo0' hdiff'
  refine ⟨hlo0, hdiff, ?_, ?_⟩
  · rcases hb_inj with hsl | hle1
    · left; exact hsl
    · right
      have h1 := linLeBool_sound hqlo hqhi hk hlo hhi hle1
      rw [Aff3.eval_aSub] at h1
      simp only [SymPiece.toAP, hloN_eq, hhiN_eq]
      omega
  · rcases hb_abs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have ha := linGeBool_sound hqlo hqhi hk hlo hhi h1
      have hb' := linGeBool_sound hqlo hqhi hk hlo hhi h2
      rw [Aff3.eval_aSub, hh] at ha
      rw [hmn.1]; omega
    · right
      have ha := linLeBool_sound hqlo hqhi hk hlo hhi h1
      have hb' := linLeBool_sound hqlo hqhi hk hlo hhi h2
      rw [Aff3.eval_aAdd, hh] at ha
      rw [hmn.2]; omega
private def preSep (k m : ℤ) (p1 p2 : PrePiece) : Prop :=
  p1.mx.eval k m < p2.mn.eval k m ∨ p2.mx.eval k m < p1.mn.eval k m ∨
  (2 ∣ p1.sl ∧ 2 ∣ p2.sl ∧ p1.off.eval k m % 2 ≠ p2.off.eval k m % 2) ∨
  (3 ∣ p1.sl ∧ 3 ∣ p2.sl ∧ p1.off.eval k m % 3 ≠ p2.off.eval k m % 3)
private lemma preSep_symm {k m : ℤ} {p1 p2 : PrePiece} (h : preSep k m p1 p2) : preSep k m p2 p1 := by
  rcases h with h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩))
private lemma mod_sep_pre {p1 p2 : PrePiece} {k m d : ℤ}
    (hs1 : p1.sl % d = 0) (hs2 : p2.sl % d = 0)
    (hc1 : (p1.off.c1 - p2.off.c1) % d = 0) (hc2 : (p1.off.c2 - p2.off.c2) % d = 0)
    (hc0 : (p1.off.c0 - p2.off.c0) % d ≠ 0) :
    d ∣ p1.sl ∧ d ∣ p2.sl ∧ p1.off.eval k m % d ≠ p2.off.eval k m % d := by
  simp only [Aff3.eval]
  refine ⟨Int.dvd_of_emod_eq_zero hs1, Int.dvd_of_emod_eq_zero hs2, fun hmeq => ?_⟩
  rcases Int.dvd_of_emod_eq_zero hc1 with ⟨q1, hq1⟩
  rcases Int.dvd_of_emod_eq_zero hc2 with ⟨q2, hq2⟩
  have hsub : (p1.off.c0 + p1.off.c1 * k + p1.off.c2 * m) - (p2.off.c0 + p2.off.c1 * k + p2.off.c2 * m) =
      (p1.off.c0 - p2.off.c0) + d * (q1 * k + q2 * m) := by linear_combination k * hq1 + m * hq2
  have hd0 : ((p1.off.c0 + p1.off.c1 * k + p1.off.c2 * m) - (p2.off.c0 + p2.off.c1 * k + p2.off.c2 * m)) % d = 0 := by
    rw [Int.sub_emod, hmeq, sub_self, Int.zero_emod]
  rw [hsub, Int.add_mul_emod_self_left] at hd0; exact hc0 hd0
private lemma checkPairSepPreRest_sound {p1 p2 : PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : checkPairSepPreRest p1 p2 kmin plo qlo dlo phi qhi dhi = true) :
    preSep k m p1 p2 := by
  dsimp only [checkPairSepPreRest] at hb
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hb
  rcases hb with (h21 | ⟨⟨⟨⟨hs1, hs2⟩, hc1⟩, hc2⟩, hc0⟩) | ⟨⟨⟨⟨hs1, hs2⟩, hc1⟩, hc2⟩, hc0⟩
  · right; left
    have h := linSubGeBool_sound hqlo hqhi hk hlo hhi h21; omega
  · right; right; left; exact mod_sep_pre (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)
  · right; right; right; exact mod_sep_pre (of_decide_eq_true hs1) (of_decide_eq_true hs2) (of_decide_eq_true hc1) (of_decide_eq_true hc2) (of_decide_eq_true hc0)
private lemma checkPairSepPre_sound {p1 p2 : PrePiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hb : checkPairSepPre p1 p2 kmin plo qlo dlo phi qhi dhi = true) :
    preSep k m p1 p2 := by
  simp only [checkPairSepPre, Bool.or_eq_true] at hb
  rcases hb with h12 | hrest
  · left; have h := linSubGeBool_sound hqlo hqhi hk hlo hhi h12; omega
  · exact checkPairSepPreRest_sound hqlo hqhi hk hlo hhi hrest
lemma checkPairSepBool_sound {sp1 sp2 : SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (h1lo : 0 ≤ sp1.lo.eval k m) (h1d : 1 ≤ sp1.hi.eval k m - sp1.lo.eval k m)
    (h2lo : 0 ≤ sp2.lo.eval k m) (h2d : 1 ≤ sp2.hi.eval k m - sp2.lo.eval k m)
    (hb : checkPairSepBool sp1 sp2 kmin plo qlo dlo phi qhi dhi = true) :
    APPiece.separated (sp1.normSingleton.toAP k m) (sp2.normSingleton.toAP k m) := by
  have hps := checkPairSepPre_sound hqlo hqhi hk hlo hhi hb
  have hlo1' : 0 ≤ sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h1lo
  have hd1' : 1 ≤ sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h1d
  have hlo2' : 0 ≤ sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h2lo
  have hd2' : 1 ≤ sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact h2d
  have hmn1 := SymPiece.toAP_min_max hlo1' hd1'
  have hmn2 := SymPiece.toAP_min_max hlo2' hd2'
  dsimp only [preSep, mkPrePiece] at hps
  dsimp only [APPiece.separated]
  rw [hmn1.1, hmn1.2, hmn2.1, hmn2.2]; exact hps
private lemma insSortK_perm (x : ℤ × PrePiece) (xs : List (ℤ × PrePiece)) :
    (insSortK x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp only [insSortK]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)
private lemma sortPreK_perm (xs : List (ℤ × PrePiece)) : (sortPreK xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insSortK_perm x _).trans (ih.cons x)
private lemma sortPre_perm (k0 m0 : ℤ) (xs : List PrePiece) :
    (sortPre k0 m0 xs).Perm xs := by
  simpa [sortPre, List.map_map, Function.comp_def] using (sortPreK_perm (xs.map fun p => (p.mn.eval k0 m0, p))).map Prod.snd
private lemma isMonoMn_tail {kmin plo qlo dlo phi qhi dhi : ℤ} {p : PrePiece} {rest : List PrePiece}
    (hm : isMonoMn kmin plo qlo dlo phi qhi dhi (p :: rest) = true) :
    isMonoMn kmin plo qlo dlo phi qhi dhi rest = true := by
  cases rest with
  | nil => rfl
  | cons q tl => simp only [isMonoMn, Bool.and_eq_true] at hm; exact hm.2
private lemma isMonoMn_head {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {p : PrePiece} {rest : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi (p :: rest) = true →
    ∀ q ∈ rest, p.mn.eval k m ≤ q.mn.eval k m := by
  intro p rest
  induction rest generalizing p with
  | nil => intro _ q hq; simp at hq
  | cons r tl ih =>
    intro hm q hq
    simp only [isMonoMn, Bool.and_eq_true] at hm
    have hpr : p.mn.eval k m ≤ r.mn.eval k m := by
      have h := linSubGeBool_sound hqlo hqhi hk hlo hhi hm.1; omega
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hpr
    · exact le_trans hpr (ih hm.2 q htl)
private lemma sweepOne_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    {p : PrePiece} : ∀ {rest : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi rest = true →
    sweepOne p kmin plo qlo dlo phi qhi dhi rest = true →
    ∀ q ∈ rest, preSep k m p q := by
  intro rest
  induction rest with
  | nil => intro _ _ q hq; simp at hq
  | cons r tl ih =>
    intro hm hs q hq
    simp only [sweepOne] at hs
    split_ifs at hs with hcut
    · have hpr : p.mx.eval k m < r.mn.eval k m := by
        have h := linSubGeBool_sound hqlo hqhi hk hlo hhi hcut; omega
      rcases List.mem_cons.mp hq with rfl | htl
      · exact Or.inl hpr
      · exact Or.inl (lt_of_lt_of_le hpr (isMonoMn_head hqlo hqhi hk hlo hhi hm q htl))
    · simp only [Bool.and_eq_true] at hs
      rcases List.mem_cons.mp hq with rfl | htl
      · exact checkPairSepPreRest_sound hqlo hqhi hk hlo hhi hs.1
      · exact ih (isMonoMn_tail hm) hs.2 q htl
private lemma sweepAll_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {pcs : List PrePiece},
    isMonoMn kmin plo qlo dlo phi qhi dhi pcs = true →
    sweepAll kmin plo qlo dlo phi qhi dhi pcs = true →
    pcs.Pairwise (preSep k m) := by
  intro pcs
  induction pcs with
  | nil => intro _ _; simp
  | cons p rest ih =>
    intro hm hs
    simp only [sweepAll, Bool.and_eq_true] at hs
    have hmt := isMonoMn_tail hm
    exact List.pairwise_cons.mpr ⟨sweepOne_sound hqlo hqhi hk hlo hhi hmt hs.1, ih hmt hs.2⟩
private lemma checkAllPairSepPre_sound {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi) :
    ∀ {pcs : List PrePiece},
    checkAllPairSepPre pcs kmin plo qlo dlo phi qhi dhi = true →
    pcs.Pairwise (preSep k m) := by
  intro pcs
  induction pcs with
  | nil => intro _; simp
  | cons p rest ih =>
    intro hs
    simp only [checkAllPairSepPre, Bool.and_eq_true, List.all_eq_true] at hs
    exact List.pairwise_cons.mpr ⟨fun q hq => checkPairSepPre_sound hqlo hqhi hk hlo hhi (hs.1 q hq), ih hs.2⟩
lemma checkAllPairSepFast_sound_sym {pcs : List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hbnds : ∀ sp ∈ pcs, 0 ≤ sp.lo.eval k m ∧ 1 ≤ sp.hi.eval k m - sp.lo.eval k m)
    (hsep : checkAllPairSepFast (pcs.map mkPrePiece) kmin plo qlo dlo phi qhi dhi = true) :
    (pcs.map (fun sp => sp.normSingleton.toAP k m)).Pairwise APPiece.separated := by
  have hpw_pre : (pcs.map mkPrePiece).Pairwise (preSep k m) := by
    simp only [checkAllPairSepFast] at hsep
    split_ifs at hsep with hmono
    · exact ((sortPre_perm _ _ _).pairwise_iff (fun h => preSep_symm h)).mp (sweepAll_sound hqlo hqhi hk hlo hhi hmono hsep)
    · exact checkAllPairSepPre_sound hqlo hqhi hk hlo hhi hsep
  rw [List.pairwise_map] at hpw_pre ⊢
  refine List.Pairwise.imp_of_mem ?_ hpw_pre
  intro sp1 sp2 hm1 hm2 hps
  have hb1 := hbnds sp1 hm1; have hb2 := hbnds sp2 hm2
  have hlo1' : 0 ≤ sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb1.1
  have hd1' : 1 ≤ sp1.normSingleton.hi.eval k m - sp1.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb1.2
  have hlo2' : 0 ≤ sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb2.1
  have hd2' : 1 ≤ sp2.normSingleton.hi.eval k m - sp2.normSingleton.lo.eval k m := by simp only [SymPiece.normSingleton]; split_ifs <;> exact hb2.2
  have hmn1 := SymPiece.toAP_min_max hlo1' hd1'
  have hmn2 := SymPiece.toAP_min_max hlo2' hd2'
  dsimp only [preSep, mkPrePiece] at hps
  dsimp only [APPiece.separated]
  rw [hmn1.1, hmn1.2, hmn2.1, hmn2.2]
  exact hps
def SymCov (pcs : List SymPiece) (k m : ℤ) (p : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ j < p, ∃ sp ∈ pcs,
    0 ≤ sp.lo.eval k m ∧
    (sp.lo.eval k m).toNat ≤ j ∧ j < (sp.hi.eval k m).toNat ∧
    f j = sp.sl * (j : ℤ) + sp.off.eval k m
def symQueensRawAff (p : Aff3) (r6 r12 : ℕ) : Option (List SymPiece) :=
  if r6 = 2 then
    if aHalfValid p 0 then
      let m := aHalf p 0
      let rem : ℤ := (((r12 / 2) % 2 : ℕ) : ℤ)
      if aHalfValid m rem then
        let c := aAdd (aHalf m rem) (aC 1)
        some [
          ⟨aC 0, c, 2, aSub m (aC 1)⟩,
          ⟨c, m, 2, aSub (aNeg m) (aC 1)⟩,
          ⟨m, aSub p c, 2, aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub p c, p, 2, aAdd (aSc (-3) m) (aC 2)⟩
        ]
      else none
    else none
  else if r6 = 3 then
    let pm1 := aSub p (aC 1)
    if aHalfValid pm1 0 then
      let m := aHalf pm1 0
      let r12' := (r12 + 11) % 12
      let rem : ℤ := (((r12' / 2) % 2 : ℕ) : ℤ)
      if aHalfValid m rem then
        let c := aAdd (aHalf m rem) (aC 1)
        some [
          ⟨aC 0, c, 2, aSub m (aC 1)⟩,
          ⟨c, m, 2, aSub (aNeg m) (aC 1)⟩,
          ⟨m, aSub pm1 c, 2, aAdd (aNeg m) (aC 2)⟩,
          ⟨aSub pm1 c, pm1, 2, aAdd (aSc (-3) m) (aC 2)⟩,
          ⟨pm1, p, 0, pm1⟩
        ]
      else none
    else none
  else
    let rem := ((r6 % 2 : ℕ) : ℤ)
    if aHalfValid p rem then
      let h := aHalf p rem
      some [
        ⟨aC 0, h, 2, aC 1⟩,
        ⟨h, p, 2, aSc (-2) h⟩
      ]
    else none
private lemma symBernEven_cov {pAff : Aff3} {r12 : ℕ} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = 2) (hr12 : p % 12 = r12) (h8 : 8 ≤ p)
    (hv1 : aHalfValid pAff 0 = true)
    (hv2 : aHalfValid (aHalf pAff 0) (((r12 / 2) % 2 : ℕ) : ℤ) = true) :
    let mA := aHalf pAff 0
    let cA := aAdd (aHalf mA (((r12 / 2) % 2 : ℕ) : ℤ)) (aC 1)
    SymCov [⟨aC 0, cA, 2, aSub mA (aC 1)⟩,
            ⟨cA, mA, 2, aSub (aNeg mA) (aC 1)⟩,
            ⟨mA, aSub pAff cA, 2, aAdd (aNeg mA) (aC 2)⟩,
            ⟨aSub pAff cA, pAff, 2, aAdd (aSc (-3) mA) (aC 2)⟩]
      k m p (fun j => (bernEvenRaw p j : ℤ)) := by
  intro mA cA j hj
  have hmE := Aff3.eval_aHalf (k := k) (m := m) hv1
  have hcE := Aff3.eval_aHalf (k := k) (m := m) hv2
  have hm_eq : mA.eval k m = ((p / 2 : ℕ) : ℤ) := by dsimp only [mA]; omega
  have hremN : (r12 / 2) % 2 = (p / 2) % 2 := by omega
  have hcE' : 2 * (aHalf mA (((r12 / 2) % 2 : ℕ) : ℤ)).eval k m + (((r12 / 2) % 2 : ℕ) : ℤ) = ((p / 2 : ℕ) : ℤ) := by
    rw [← hm_eq]; exact hcE
  have hc_eq : cA.eval k m = (((p / 2) / 2 + 1 : ℕ) : ℤ) := by
    dsimp only [cA]; rw [Aff3.eval_aAdd, Aff3.eval_aC]
    have hrem : (((r12 / 2) % 2 : ℕ) : ℤ) = (((p / 2) % 2 : ℕ) : ℤ) := by exact_mod_cast hremN
    omega
  by_cases h1 : j < p / 2 / 2 + 1
  · refine ⟨⟨aC 0, cA, 2, aSub mA (aC 1)⟩, by simp, by simp [Aff3.eval_aC], ?_, ?_, ?_⟩
    · simp [Aff3.eval_aC]
    · rw [hc_eq]; omega
    · simp only [bernEvenRaw, if_pos h1, Aff3.eval_aSub, Aff3.eval_aC, hm_eq]; omega
  · by_cases h2 : j < p / 2
    · refine ⟨⟨cA, mA, 2, aSub (aNeg mA) (aC 1)⟩, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
      · rw [hc_eq]; omega
      · rw [hm_eq]; omega
      · simp only [bernEvenRaw, if_neg h1, if_pos h2, Aff3.eval_aSub, Aff3.eval_aNeg, Aff3.eval_aC, hm_eq]; omega
    · by_cases h3 : j < p - (p / 2 / 2 + 1)
      · refine ⟨⟨mA, aSub pAff cA, 2, aAdd (aNeg mA) (aC 2)⟩, by simp, by dsimp only; omega, ?_, ?_, ?_⟩
        · rw [hm_eq]; omega
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · simp only [bernEvenRaw, if_neg h1, if_neg h2, if_pos h3, Aff3.eval_aAdd, Aff3.eval_aNeg, Aff3.eval_aC, hm_eq]; omega
      · refine ⟨⟨aSub pAff cA, pAff, 2, aAdd (aSc (-3) mA) (aC 2)⟩, by simp, ?_, ?_, ?_, ?_⟩
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · rw [Aff3.eval_aSub, hp, hc_eq]; omega
        · rw [hp]; omega
        · simp only [bernEvenRaw, if_neg h1, if_neg h2, if_neg h3, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aC, hm_eq]; omega
lemma symQueensRawAff_cov {pAff : Aff3} {r6 r12 : ℕ} {pcs : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symQueensRawAff pAff r6 r12 = some pcs) :
    SymCov pcs k m p (fun j => (queensRawBase p j : ℤ)) := by
  simp only [symQueensRawAff] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = bernEvenRaw p j := by simp [queensRawBase, hr6, h2]
    rcases symBernEven_cov hp (by omega) (hr12 (Or.inl (by omega))) (hp2 (by omega)) hv1 hv2 j hj with ⟨sp, hm, h0, hlo, hhi, hev⟩
    exact ⟨sp, hm, h0, hlo, hhi, by dsimp only; rw [hq]; exact hev⟩
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = bernOddRaw p j := by simp [queensRawBase, hr6, h3]
    have h9 : 9 ≤ p := hp3 (by omega)
    have hr12_3 : p % 12 = r12 := hr12 (Or.inr (by omega))
    by_cases hlt : j < p - 1
    · have hpm1 : (aSub pAff (aC 1)).eval k m = ((p - 1 : ℕ) : ℤ) := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      have hr6' : (p - 1) % 6 = 2 := by omega
      have hr12' : (p - 1) % 12 = (r12 + 11) % 12 := by omega
      rcases symBernEven_cov hpm1 hr6' hr12' (by omega) hv3 hv4 j hlt with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      refine ⟨sp, ?_, h0, hlo, hhi, by dsimp only; rw [hq, bernOddRaw, if_pos hlt]; exact hev⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨⟨aSub pAff (aC 1), pAff, 0, aSub pAff (aC 1)⟩, by simp, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      · rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
      · rw [hp]; omega
      · dsimp only; rw [hq, bernOddRaw, if_neg hlt, Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
  · cases hopt
    intro j hj
    have hq : queensRawBase p j = paulsRaw p j := by simp [queensRawBase, hr6, h2, h3]
    have hhE := Aff3.eval_aHalf (k := k) (m := m) hvp
    have hh_eq : (aHalf pAff ((r6 % 2 : ℕ) : ℤ)).eval k m = ((p / 2 : ℕ) : ℤ) := by omega
    by_cases hlt : j < p / 2
    · refine ⟨⟨aC 0, aHalf pAff ((r6 % 2 : ℕ) : ℤ), 2, aC 1⟩, by simp, by simp [Aff3.eval_aC], ?_, ?_, ?_⟩
      · simp [Aff3.eval_aC]
      · rw [hh_eq]; omega
      · dsimp only; rw [hq, paulsRaw, if_pos hlt, Aff3.eval_aC]; omega
    · refine ⟨⟨aHalf pAff ((r6 % 2 : ℕ) : ℤ), pAff, 2, aSc (-2) (aHalf pAff ((r6 % 2 : ℕ) : ℤ))⟩, by simp, ?_, ?_, ?_, ?_⟩
      · rw [hh_eq]; omega
      · rw [hh_eq]; omega
      · rw [hp]; omega
      · dsimp only; rw [hq, paulsRaw, if_neg hlt, Aff3.eval_aSc, hh_eq]; omega
def symQueensAff (p : Aff3) (r6 r12 : ℕ) (s : Fin 4) : Option (List SymPiece) :=
  match symQueensRawAff p r6 r12 with
  | none => none
  | some raw =>
    let pm1 := aSub p (aC 1)
    match s.1 with
    | 0 => some raw
    | 1 => some (raw.map fun sp => ⟨sp.lo, sp.hi, -sp.sl, aSub pm1 sp.off⟩)
    | 2 => some (raw.reverse.map fun sp => ⟨aSub p sp.hi, aSub p sp.lo, -sp.sl, aAdd (aSc sp.sl pm1) sp.off⟩)
    | _ => some (raw.reverse.map fun sp => ⟨aSub p sp.hi, aSub p sp.lo, sp.sl, aSub pm1 (aAdd (aSc sp.sl pm1) sp.off)⟩)
lemma symQueensAff_cov {pAff : Aff3} {r6 r12 : ℕ} {s : Fin 4} {pcs : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hhi_le : ∀ raw, symQueensRawAff pAff r6 r12 = some raw → ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ))
    (hopt : symQueensAff pAff r6 r12 s = some pcs) :
    SymCov pcs k m p (fun j => (queensSym p s j : ℤ)) := by
  simp only [symQueensAff] at hopt
  cases hraw : symQueensRawAff pAff r6 r12 with
  | none => rw [hraw] at hopt; cases hopt
  | some raw =>
    rw [hraw] at hopt
    have hcovR := symQueensRawAff_cov hp hr6 hr12 hp2 hp3 hraw
    have hleR := hhi_le raw hraw
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 0 =>
      cases hopt; exact hcovR
    | 1 =>
      cases hopt; intro j hj
      rcases hcovR j hj with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hlt := queensRawBase_lt hp2 hp3 hj
      refine ⟨⟨sp.lo, sp.hi, -sp.sl, aSub (aSub pAff (aC 1)) sp.off⟩,
        List.mem_map.mpr ⟨sp, hmem, rfl⟩, h0, hlo, hhi, ?_⟩
      dsimp only; simp only [queensSym, Aff3.eval_aSub, Aff3.eval_aC, hp]
      have : ((p - 1 - queensRawBase p j : ℕ) : ℤ) = (p : ℤ) - 1 - (queensRawBase p j : ℤ) := by omega
      linarith
    | 2 =>
      cases hopt; intro j hj
      have hj' : p - 1 - j < p := by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hsp_le := hleR sp hmem
      refine ⟨⟨aSub pAff sp.hi, aSub pAff sp.lo, -sp.sl, aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off⟩,
        List.mem_map.mpr ⟨sp, List.mem_reverse.mpr hmem, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · dsimp only; simp only [queensSym, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, hp]
        have hsub : ((p - 1 - j : ℕ) : ℤ) = (p : ℤ) - 1 - (j : ℤ) := by omega
        rw [hsub] at hev; rw [hev]; ring
    | 3 =>
      cases hopt; intro j hj
      have hj' : p - 1 - j < p := by omega
      rcases hcovR (p - 1 - j) hj' with ⟨sp, hmem, h0, hlo, hhi, hev⟩
      dsimp only at hev
      have hsp_le := hleR sp hmem
      have hlt := queensRawBase_lt hp2 hp3 hj'
      refine ⟨⟨aSub pAff sp.hi, aSub pAff sp.lo, sp.sl, aSub (aSub pAff (aC 1)) (aAdd (aSc sp.sl (aSub pAff (aC 1))) sp.off)⟩,
        List.mem_map.mpr ⟨sp, List.mem_reverse.mpr hmem, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · rw [Aff3.eval_aSub, hp]; omega
      · dsimp only; simp only [queensSym, Aff3.eval_aAdd, Aff3.eval_aSc, Aff3.eval_aSub, Aff3.eval_aC, hp]
        have hsub : ((p - 1 - j : ℕ) : ℤ) = (p : ℤ) - 1 - (j : ℤ) := by omega
        have hsub2 : ((p - 1 - queensRawBase p (p - 1 - j) : ℕ) : ℤ) = (p : ℤ) - 1 - (queensRawBase p (p - 1 - j) : ℤ) := by omega
        rw [hsub] at hev; rw [hsub2, hev]; ring
    | n + 4 => omega
lemma symQueensRawAff_hi_le {pAff : Aff3} {r6 r12 : ℕ} {raw : List SymPiece} {k m : ℤ} {p : ℕ}
    (hp : pAff.eval k m = (p : ℤ)) (hr6 : p % 6 = r6) (_hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symQueensRawAff pAff r6 r12 = some raw) :
    ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ) := by
  simp only [symQueensRawAff] at hopt
  split_ifs at hopt with h2 hv1 hv2 h3 hv3 hv4 hvp
  · cases hopt
    have hmE := Aff3.eval_aHalf (k := k) (m := m) hv1
    have hcE := Aff3.eval_aHalf (k := k) (m := m) hv2
    have h8 : 8 ≤ p := hp2 (by omega)
    have hrem_0 : (0 : ℤ) ≤ (((r12 / 2) % 2 : ℕ) : ℤ) := by omega
    have hrem_1 : (((r12 / 2) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · dsimp only; simp only [Aff3.eval_aAdd, Aff3.eval_aC]; omega
    · dsimp only; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aC, hp]; omega
    · dsimp only; omega
  · cases hopt
    have hmE := Aff3.eval_aHalf (k := k) (m := m) hv3
    have hcE := Aff3.eval_aHalf (k := k) (m := m) hv4
    have h9 : 9 ≤ p := hp3 (by omega)
    have hrem_0 : (0 : ℤ) ≤ ((((r12 + 11) % 12 / 2) % 2 : ℕ) : ℤ) := by omega
    have hrem_1 : ((((r12 + 11) % 12 / 2) % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · dsimp only; simp only [Aff3.eval_aAdd, Aff3.eval_aC, Aff3.eval_aSub, hp] at hmE hcE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aC, hp] at hmE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aAdd, Aff3.eval_aC, hp] at hmE hcE ⊢; omega
    · dsimp only; simp only [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
    · dsimp only; omega
  · cases hopt
    have hhE := Aff3.eval_aHalf (k := k) (m := m) hvp
    have hrem_le : ((r6 % 2 : ℕ) : ℤ) ≤ 1 := by omega
    intro sp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hrem_0 : (0 : ℤ) ≤ ((r6 % 2 : ℕ) : ℤ) := by omega
    rcases hmem with rfl | rfl <;> (dsimp only; omega)
def splitLastQueensPiece (p L Mm1 : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) (sp : SymPiece) :
    Option (List SymPiece) :=
  let pm1 := aSub p (aC 1)
  let rhs := aSub pm1 sp.off
  if sp.sl = 0 then
    if rhs == aC 0 then some [⟨sp.lo, sp.hi, 0, Mm1⟩]
    else if linGeBool rhs 1 kmin plo qlo dlo phi qhi dhi ||
            linLeBool rhs (-1) kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo, sp.hi, 0, aAdd L sp.off⟩]
    else none
  else if decide (rhs.c0 % sp.sl = 0) && decide (rhs.c1 % sp.sl = 0) && decide (rhs.c2 % sp.sl = 0) then
    let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
    if linGeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi &&
       linGeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi then
      let pre := if linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi
                 then [⟨sp.lo, js, sp.sl, aAdd L sp.off⟩]
                 else if linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi then []
                 else []
      let mid := [⟨js, aAdd js (aC 1), 0, Mm1⟩]
      let post := if linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi
                  then [⟨aAdd js (aC 1), sp.hi, sp.sl, aAdd L sp.off⟩]
                  else []
      if (linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi) &&
         (linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi) then
        some (pre ++ mid ++ post)
      else none
    else if linLeBool (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi ||
            linGeBool (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi then
      some [⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩]
    else none
  else
    if (decide (sp.sl % 2 = 0) && decide (rhs.c1 % 2 = 0) && decide (rhs.c2 % 2 = 0) && decide (rhs.c0 % 2 ≠ 0)) then
      some [⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩]
    else none
def flatMapOpt {α β : Type*} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, flatMapOpt f as with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
def symBandAff (isLast m1End : Bool) (md : Fin 3) (p : Aff3) (r6 r12 : ℕ) (s : Fin 4)
    (L Mm1 : Aff3) (kmin plo qlo dlo phi qhi dhi : ℤ) : Option (List SymPiece) :=
  if !isLast then
    match md.1 with
    | 0 => some [⟨aC 0, p, 1, L⟩]
    | 1 => some [⟨aC 0, p, -1, aAdd L (aSub p (aC 1))⟩]
    | _ =>
      match symQueensAff p r6 r12 s with
      | none => none
      | some qp => some (qp.map fun sp => ⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩)
  else
    match md.1 with
    | 0 =>
      if m1End then some [⟨aC 0, aSub p (aC 1), 1, L⟩, ⟨aSub p (aC 1), p, 0, Mm1⟩]
      else some [⟨aC 0, aC 1, 0, Mm1⟩, ⟨aC 1, p, 1, aSub L (aC 1)⟩]
    | 1 =>
      if m1End then some [⟨aC 0, aSub p (aC 1), -1, aAdd L (aSub p (aC 2))⟩, ⟨aSub p (aC 1), p, 0, Mm1⟩]
      else some [⟨aC 0, aC 1, 0, Mm1⟩, ⟨aC 1, p, -1, aAdd L (aSub p (aC 1))⟩]
    | _ =>
      match symQueensAff p r6 r12 s with
      | none => none
      | some qp => flatMapOpt (splitLastQueensPiece p L Mm1 kmin plo qlo dlo phi qhi dhi) qp
def subOnePair (kmin plo qlo dlo phi qhi dhi : ℤ) (p1 p2 : SymPiece) : Option (List SymPiece) :=
  let loOpt : Option Aff3 :=
    if p1.lo == p2.lo then some p1.lo
    else if linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi then some p1.lo
    else if linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi then some p2.lo
    else none
  let hiOpt : Option Aff3 :=
    if p1.hi == p2.hi then some p1.hi
    else if linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi then some p1.hi
    else if linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi then some p2.hi
    else none
  match loOpt, hiOpt with
  | some lo, some hi =>
    if linSubGeBool lo hi 0 kmin plo qlo dlo phi qhi dhi then some []
    else some [⟨lo, hi, p1.sl - p2.sl, aSub p1.off p2.off⟩]
  | _, _ => none
def subAff (pa pb : List SymPiece) (kmin plo qlo dlo phi qhi dhi : ℤ) : Option (List SymPiece) :=
  flatMapOpt (fun p1 => flatMapOpt (subOnePair kmin plo qlo dlo phi qhi dhi p1) pb) pa
lemma flatMapOpt_mem {α β : Type*} {f : α → Option (List β)} {l : List α} {out : List β}
    (h : flatMapOpt f l = some out) {a : α} (ha : a ∈ l) :
    ∃ xs, f a = some xs ∧ ∀ b ∈ xs, b ∈ out := by
  induction l generalizing out with
  | nil => cases ha
  | cons x xs ih =>
    simp only [flatMapOpt] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some ys =>
      rw [hfx] at h
      cases hfr : flatMapOpt f xs with
      | none => rw [hfr] at h; cases h
      | some zs =>
        rw [hfr] at h; cases h
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact ⟨ys, hfx, fun b hb => List.mem_append_left zs hb⟩
        · rcases ih hfr hmem with ⟨ws, hfw, hsub⟩
          exact ⟨ws, hfw, fun b hb => List.mem_append_right ys (hsub b hb)⟩
lemma subAff_cov {pa pb out : List SymPiece} {kmin plo qlo dlo phi qhi dhi k m : ℤ} {p : ℕ}
    {fa fb : ℕ → ℤ}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hca : SymCov pa k m p fa) (hcb : SymCov pb k m p fb)
    (hopt : subAff pa pb kmin plo qlo dlo phi qhi dhi = some out) :
    SymCov out k m p (fun j => fa j - fb j) := by
  intro j hj
  rcases hca j hj with ⟨p1, hm1, h01, hlo1, hhi1, hev1⟩
  rcases hcb j hj with ⟨p2, hm2, h02, hlo2, hhi2, hev2⟩
  rcases flatMapOpt_mem hopt hm1 with ⟨row, hrow, hrow_sub⟩
  rcases flatMapOpt_mem hrow hm2 with ⟨cell, hcell, hcell_sub⟩
  simp only [subOnePair] at hcell
  generalize hL : (if (p1.lo == p2.lo) = true then some p1.lo
    else if linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi = true then some p1.lo
    else if linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi = true then some p2.lo
    else none) = loOpt at hcell
  generalize hH : (if (p1.hi == p2.hi) = true then some p1.hi
    else if linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi = true then some p1.hi
    else if linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi = true then some p2.hi
    else none) = hiOpt at hcell
  cases loOpt with
  | none => cases hcell
  | some lo =>
    cases hiOpt with
    | none => cases hcell
    | some hi =>
      have hlo_ok : 0 ≤ lo.eval k m ∧ (lo.eval k m).toNat ≤ j := by
        by_cases c0 : (p1.lo == p2.lo) = true
        · rw [if_pos c0] at hL; cases hL; exact ⟨h01, hlo1⟩
        · rw [if_neg c0] at hL
          by_cases c1 : linSubGeBool p1.lo p2.lo 0 kmin plo qlo dlo phi qhi dhi = true
          · rw [if_pos c1] at hL; cases hL; exact ⟨h01, hlo1⟩
          · rw [if_neg c1] at hL
            by_cases c2 : linSubGeBool p2.lo p1.lo 0 kmin plo qlo dlo phi qhi dhi = true
            · rw [if_pos c2] at hL; cases hL; exact ⟨h02, hlo2⟩
            · rw [if_neg c2] at hL; cases hL
      have hhi_ok : j < (hi.eval k m).toNat := by
        by_cases c0 : (p1.hi == p2.hi) = true
        · rw [if_pos c0] at hH; cases hH; exact hhi1
        · rw [if_neg c0] at hH
          by_cases c1 : linSubGeBool p2.hi p1.hi 0 kmin plo qlo dlo phi qhi dhi = true
          · rw [if_pos c1] at hH; cases hH; exact hhi1
          · rw [if_neg c1] at hH
            by_cases c2 : linSubGeBool p1.hi p2.hi 0 kmin plo qlo dlo phi qhi dhi = true
            · rw [if_pos c2] at hH; cases hH; exact hhi2
            · rw [if_neg c2] at hH; cases hH
      by_cases hemp : linSubGeBool lo hi 0 kmin plo qlo dlo phi qhi dhi = true
      · exfalso
        have hle := linSubGeBool_sound hqlo hqhi hk hlo hhi hemp; omega
      · dsimp only at hcell; rw [if_neg hemp] at hcell; cases hcell
        refine ⟨⟨lo, hi, p1.sl - p2.sl, aSub p1.off p2.off⟩,
          hrow_sub _ (hcell_sub _ (by simp)), hlo_ok.1, hlo_ok.2, hhi_ok, ?_⟩
        dsimp only; rw [Aff3.eval_aSub, hev1, hev2]; ring
lemma splitLastQueensPiece_cov {pAff L Mm1 : Aff3} {kmin plo qlo dlo phi qhi dhi k m : ℤ}
    {p Lnat Mm1nat j : ℕ} {sp : SymPiece} {out : List SymPiece}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hp : pAff.eval k m = (p : ℤ)) (hL : L.eval k m = (Lnat : ℤ)) (hM : Mm1.eval k m = (Mm1nat : ℤ))
    (hp_pos : 1 ≤ p)
    (h0 : 0 ≤ sp.lo.eval k m) (hjlo : (sp.lo.eval k m).toNat ≤ j) (hjhi : j < (sp.hi.eval k m).toNat)
    (hopt : splitLastQueensPiece pAff L Mm1 kmin plo qlo dlo phi qhi dhi sp = some out) :
    ∃ sp' ∈ out, 0 ≤ sp'.lo.eval k m ∧ (sp'.lo.eval k m).toNat ≤ j ∧ j < (sp'.hi.eval k m).toNat ∧
      (if sp.sl * (j : ℤ) + sp.off.eval k m = ((p - 1 : ℕ) : ℤ) then (Mm1nat : ℤ)
       else (Lnat : ℤ) + (sp.sl * (j : ℤ) + sp.off.eval k m)) =
      sp'.sl * (j : ℤ) + sp'.off.eval k m := by
  simp only [splitLastQueensPiece] at hopt
  have hpm1 : (aSub pAff (aC 1)).eval k m = ((p - 1 : ℕ) : ℤ) := by
    rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega
  by_cases hsl0 : sp.sl = 0
  · rw [if_pos hsl0] at hopt
    by_cases hrhs0 : (aSub (aSub pAff (aC 1)) sp.off == aC 0) = true
    · rw [if_pos hrhs0] at hopt; cases hopt
      have hEq : aSub (aSub pAff (aC 1)) sp.off = aC 0 := beq_iff_eq.mp hrhs0
      have hval : sp.off.eval k m = ((p - 1 : ℕ) : ℤ) := by
        have := congrArg (fun x => Aff3.eval x k m) hEq
        rw [Aff3.eval_aSub, hpm1, Aff3.eval_aC] at this; omega
      refine ⟨⟨sp.lo, sp.hi, 0, Mm1⟩, by simp, h0, hjlo, hjhi, ?_⟩
      dsimp only; rw [hsl0, zero_mul, zero_add, hval, if_pos rfl, hM]; simp
    · rw [if_neg hrhs0] at hopt
      by_cases hrhs_ne : (linGeBool (aSub (aSub pAff (aC 1)) sp.off) 1 kmin plo qlo dlo phi qhi dhi ||
          linLeBool (aSub (aSub pAff (aC 1)) sp.off) (-1) kmin plo qlo dlo phi qhi dhi) = true
      · rw [if_pos hrhs_ne] at hopt; cases hopt
        have hne : sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
          simp only [Bool.or_eq_true] at hrhs_ne
          rcases hrhs_ne with h1 | h2
          · have := linGeBool_sound hqlo hqhi hk hlo hhi h1
            rw [Aff3.eval_aSub, hpm1] at this; omega
          · have := linLeBool_sound hqlo hqhi hk hlo hhi h2
            rw [Aff3.eval_aSub, hpm1] at this; omega
        refine ⟨⟨sp.lo, sp.hi, 0, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
        dsimp only; rw [hsl0, zero_mul, zero_add, if_neg hne, Aff3.eval_aAdd, hL]; ring
      · rw [if_neg hrhs_ne] at hopt; cases hopt
  · rw [if_neg hsl0] at hopt
    let rhs := aSub (aSub pAff (aC 1)) sp.off
    by_cases hdiv : (decide (rhs.c0 % sp.sl = 0) && decide (rhs.c1 % sp.sl = 0) && decide (rhs.c2 % sp.sl = 0)) = true
    · rw [if_pos hdiv] at hopt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdiv
      rcases hdiv with ⟨⟨hd0, hd1⟩, hd2⟩
      let js : Aff3 := ⟨rhs.c0 / sp.sl, rhs.c1 / sp.sl, rhs.c2 / sp.sl⟩
      have hjs_mul : sp.sl * js.eval k m = ((p - 1 : ℕ) : ℤ) - sp.off.eval k m := by
        have h0' : sp.sl * (rhs.c0 / sp.sl) = rhs.c0 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd0)
        have h1' : sp.sl * (rhs.c1 / sp.sl) = rhs.c1 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd1)
        have h2' : sp.sl * (rhs.c2 / sp.sl) = rhs.c2 := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd2)
        have h1k : sp.sl * (rhs.c1 / sp.sl * k) = rhs.c1 * k := by rw [← mul_assoc, h1']
        have h2m : sp.sl * (rhs.c2 / sp.sl * m) = rhs.c2 * m := by rw [← mul_assoc, h2']
        have hev : sp.sl * js.eval k m = rhs.eval k m := by
          simp only [js, Aff3.eval]; rw [mul_add, mul_add, h0', h1k, h2m]
        rw [hev]; dsimp only [rhs]; rw [Aff3.eval_aSub, hpm1]
      by_cases hin : (linGeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi &&
          linGeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi) = true
      · rw [if_pos hin] at hopt
        by_cases hdec : ((linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi ||
            linLeBool (aSub js sp.lo) 0 kmin plo qlo dlo phi qhi dhi) &&
            (linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi ||
            linLeBool (aSub sp.hi js) 1 kmin plo qlo dlo phi qhi dhi)) = true
        · rw [if_pos hdec] at hopt; cases hopt
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hin hdec
          have hjs_ge : sp.lo.eval k m ≤ js.eval k m := by
            have := linGeBool_sound hqlo hqhi hk hlo hhi hin.1; rw [Aff3.eval_aSub] at this; omega
          have hjs_lt : js.eval k m + 1 ≤ sp.hi.eval k m := by
            have := linGeBool_sound hqlo hqhi hk hlo hhi hin.2; rw [Aff3.eval_aSub] at this; omega
          have hjs0 : 0 ≤ js.eval k m := by omega
          by_cases hlt : (j : ℤ) < js.eval k m
          · have hpre_t : linGeBool (aSub js sp.lo) 1 kmin plo qlo dlo phi qhi dhi = true := by
              rcases hdec.1 with h1 | h2
              · exact h1
              · exfalso; have := linLeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
            have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
              intro heq
              have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                have := hjs_mul; linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            refine ⟨⟨sp.lo, js, sp.sl, aAdd L sp.off⟩, ?_, h0, hjlo, by dsimp only; omega, ?_⟩
            · dsimp only [js, rhs] at hpre_t ⊢; simp [hpre_t]
            · dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
          · by_cases heq : (j : ℤ) = js.eval k m
            · refine ⟨⟨js, aAdd js (aC 1), 0, Mm1⟩, by dsimp only [js, rhs]; simp, hjs0, by dsimp only; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, ?_⟩
              dsimp only; rw [heq, hjs_mul]; simp [hM]
            · have hpost_t : linGeBool (aSub sp.hi js) 2 kmin plo qlo dlo phi qhi dhi = true := by
                rcases hdec.2 with h1 | h2
                · exact h1
                · exfalso; have := linLeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
              have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
                intro hq
                have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                  have := hjs_mul; linarith
                rcases mul_eq_zero.mp h0z with h | h <;> omega
              refine ⟨⟨aAdd js (aC 1), sp.hi, sp.sl, aAdd L sp.off⟩, ?_,
                by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, by dsimp only; rw [Aff3.eval_aAdd, Aff3.eval_aC]; omega, hjhi, ?_⟩
              · dsimp only [js, rhs] at hpost_t ⊢; simp [hpost_t]
              · dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
        · rw [if_neg hdec] at hopt; cases hopt
      · rw [if_neg hin] at hopt
        by_cases hout : (linLeBool (aSub js sp.lo) (-1) kmin plo qlo dlo phi qhi dhi ||
            linGeBool (aSub js sp.hi) 0 kmin plo qlo dlo phi qhi dhi) = true
        · rw [if_pos hout] at hopt; cases hopt
          have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
            intro hq
            have hjeq : (j : ℤ) = js.eval k m := by
              have h0z : sp.sl * ((j : ℤ) - js.eval k m) = 0 := by
                have := hjs_mul; linarith
              rcases mul_eq_zero.mp h0z with h | h <;> omega
            simp only [Bool.or_eq_true] at hout
            rcases hout with h1 | h2
            · have := linLeBool_sound hqlo hqhi hk hlo hhi h1; rw [Aff3.eval_aSub] at this; omega
            · have := linGeBool_sound hqlo hqhi hk hlo hhi h2; rw [Aff3.eval_aSub] at this; omega
          refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
          dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
        · rw [if_neg hout] at hopt; cases hopt
    · rw [if_neg hdiv] at hopt
      by_cases hpar : (decide (sp.sl % 2 = 0) && decide (rhs.c1 % 2 = 0) && decide (rhs.c2 % 2 = 0) && decide (rhs.c0 % 2 ≠ 0)) = true
      · rw [if_pos hpar] at hopt; cases hopt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
        rcases hpar with ⟨⟨⟨hsl2, hc1⟩, hc2⟩, hc0⟩
        have hne : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by
          intro hq
          have hrhs_eq : rhs.eval k m = sp.sl * (j : ℤ) := by
            dsimp only [rhs]; rw [Aff3.eval_aSub, hpm1]; omega
          have hmul_j : (sp.sl * (j : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hsl2]; simp
          have hmul1 : (rhs.c1 * k) % 2 = 0 := by rw [Int.mul_emod, hc1]; simp
          have hmul2 : (rhs.c2 * m) % 2 = 0 := by rw [Int.mul_emod, hc2]; simp
          simp only [Aff3.eval] at hrhs_eq
          omega
        refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, by simp, h0, hjlo, hjhi, ?_⟩
        dsimp only; rw [if_neg hne, Aff3.eval_aAdd, hL]; ring
      · rw [if_neg hpar] at hopt; cases hopt
lemma symBandAff_cov {isLast m1End : Bool} {md : Fin 3} {pAff L Mm1 : Aff3} {r6 r12 : ℕ} {s : Fin 4}
    {kmin plo qlo dlo phi qhi dhi k m : ℤ} {p Lnat Mm1nat : ℕ} {pcs : List SymPiece}
    (hqlo : 0 < qlo) (hqhi : 0 < qhi)
    (hk : kmin ≤ k) (hlo : plo * k + dlo ≤ qlo * m) (hhi : qhi * m ≤ phi * k + dhi)
    (hp : pAff.eval k m = (p : ℤ)) (hL : L.eval k m = (Lnat : ℤ)) (hM : Mm1.eval k m = (Mm1nat : ℤ))
    (hr6 : p % 6 = r6) (hr12 : (p % 6 = 2 ∨ p % 6 = 3) → p % 12 = r12)
    (hp2 : p % 6 = 2 → 8 ≤ p) (hp3 : p % 6 = 3 → 9 ≤ p)
    (hopt : symBandAff isLast m1End md pAff r6 r12 s L Mm1 kmin plo qlo dlo phi qhi dhi = some pcs) :
    SymCov pcs k m p (fun j => (bandVal p Lnat Mm1nat isLast m1End md s j : ℤ)) := by
  have hhi_le : ∀ raw, symQueensRawAff pAff r6 r12 = some raw → ∀ sp ∈ raw, sp.hi.eval k m ≤ (p : ℤ) :=
    fun raw hr => symQueensRawAff_hi_le hp hr6 hr12 hp2 hp3 hr
  cases isLast with
  | false =>
    simp only [symBandAff, Bool.not_false, ↓reduceIte] at hopt
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      cases hopt; intro j hj
      refine ⟨⟨aC 0, pAff, 1, L⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by rw [hp]; omega, ?_⟩
      simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, hL]; omega
    | 1 =>
      cases hopt; intro j hj
      refine ⟨⟨aC 0, pAff, -1, aAdd L (aSub pAff (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by rw [hp]; omega, ?_⟩
      simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
    | 2 =>
      cases hq : symQueensAff pAff r6 r12 s with
      | none => rw [hq] at hopt; cases hopt
      | some qp =>
        rw [hq] at hopt; cases hopt
        have hcovQ := symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp, hmem, h0, hjlo, hjhi, hev⟩
        dsimp only at hev
        refine ⟨⟨sp.lo, sp.hi, sp.sl, aAdd L sp.off⟩, List.mem_map.mpr ⟨sp, hmem, rfl⟩, h0, hjlo, hjhi, ?_⟩
        dsimp only; simp only [bandVal, bandMap, Bool.not_false, ↓reduceIte, Aff3.eval_aAdd, hL]
        omega
    | n + 3 => omega
  | true =>
    simp only [symBandAff, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopt
    rcases md with ⟨mv, hmv⟩
    match mv with
    | 0 =>
      cases m1End with
      | true =>
        cases hopt; intro j hj
        by_cases he : j = p - 1
        · refine ⟨⟨aSub pAff (aC 1), pAff, 0, Mm1⟩, by simp, by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega,
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 0, aSub pAff (aC 1), 1, L⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC],
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, hL]; omega
      | false =>
        cases hopt; intro j hj
        by_cases he : j = 0
        · refine ⟨⟨aC 0, aC 1, 0, Mm1⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 1, pAff, 1, aSub L (aC 1)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega,
            by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aSub, Aff3.eval_aC, hL]; omega
    | 1 =>
      cases m1End with
      | true =>
        cases hopt; intro j hj
        by_cases he : j = p - 1
        · refine ⟨⟨aSub pAff (aC 1), pAff, 0, Mm1⟩, by simp, by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega,
            by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 0, aSub pAff (aC 1), -1, aAdd L (aSub pAff (aC 2))⟩, by simp, by simp [Aff3.eval_aC],
            by simp [Aff3.eval_aC], by rw [Aff3.eval_aSub, Aff3.eval_aC, hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
      | false =>
        cases hopt; intro j hj
        by_cases he : j = 0
        · refine ⟨⟨aC 0, aC 1, 0, Mm1⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_pos he, hM]; omega
        · refine ⟨⟨aC 1, pAff, -1, aAdd L (aSub pAff (aC 1))⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC]; omega,
            by rw [hp]; omega, ?_⟩
          simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, if_neg he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hL, hp]; omega
    | 2 =>
      cases hq : symQueensAff pAff r6 r12 s with
      | none => rw [hq] at hopt; cases hopt
      | some qp =>
        rw [hq] at hopt
        have hcovQ := symQueensAff_cov hp hr6 hr12 hp2 hp3 hhi_le hq
        intro j hj
        rcases hcovQ j hj with ⟨sp, hmem, h0, hjlo, hjhi, hev⟩
        dsimp only at hev
        rcases flatMapOpt_mem hopt hmem with ⟨sub, hsub, hsub_in⟩
        rcases splitLastQueensPiece_cov hqlo hqhi hk hlo hhi hp hL hM (by omega) h0 hjlo hjhi hsub with
          ⟨sp', hsp'm, h0', hjlo', hjhi', hev'⟩
        refine ⟨sp', hsub_in sp' hsp'm, h0', hjlo', hjhi', ?_⟩
        dsimp only; simp only [bandVal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : queensSym p s j = p - 1
        · rw [if_pos hv]
          have hcond : sp.sl * (j : ℤ) + sp.off.eval k m = ((p - 1 : ℕ) : ℤ) := by rw [← hev, hv]
          rw [if_pos hcond] at hev'; exact hev'
        · rw [if_neg hv]
          have hcond : sp.sl * (j : ℤ) + sp.off.eval k m ≠ ((p - 1 : ℕ) : ℤ) := by rw [← hev]; omega
          rw [if_neg hcond, ← hev] at hev'; push_cast; exact hev'
    | n + 3 => omega

/-! ## Templates and correctness of the certificate checker -/

structure BandSpec where
  aAff : Aff3
  p1Aff : Aff3
  p2Aff : Aff3
  hAff : Aff3
  ra6 : ℕ
  ra12 : ℕ
  rp1_6 : ℕ
  rp1_12 : ℕ
  rp2_6 : ℕ
  rp2_12 : ℕ
  nBands : ℕ
  hs : ℕ
  m1End : Bool
  g1 : Fin 3 → ℕ
  g2 : Fin 3 → ℕ
  g3 : Fin 3 → ℕ
  m1 : Fin 3 → Fin 3
  m2 : Fin 3 → Fin 3
  m3 : Fin 3 → Fin 3
  s1 : Fin 4
  s2 : Fin 4
  s3 : Fin 4
  kmin : ℤ
  plo : ℤ
  qlo : ℤ
  dlo : ℤ
  phi : ℤ
  qhi : ℤ
  dhi : ℤ
def BandSpec.use1 (sp : BandSpec) : Bool := sp.p1Aff != aC 0
def BandSpec.use2 (sp : BandSpec) : Bool := sp.p2Aff != aC 0
def BandSpec.use3 (sp : BandSpec) : Bool := sp.aAff != aC 0
def BandSpec.roleSlot (sp : BandSpec) (r : Fin 9) : ℕ :=
  match r.1 with
  | 0 => sp.g1 0 | 1 => sp.g1 1 | 2 => sp.g1 2
  | 3 => sp.g2 0 | 4 => sp.g2 1 | 5 => sp.g2 2
  | 6 => sp.g3 0 | 7 => sp.g3 1 | _ => sp.g3 2
def BandSpec.roleActive (sp : BandSpec) (r : Fin 9) : Bool :=
  if r.1 < 3 then sp.use1 else if r.1 < 6 then sp.use2 else sp.use3
def BandSpec.roleSizeAff (sp : BandSpec) (r : Fin 9) : Aff3 :=
  if r.1 < 3 then sp.p1Aff else if r.1 < 6 then sp.p2Aff else sp.aAff
def fin9List : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
lemma mem_fin9List (r : Fin 9) : r ∈ fin9List := by
  fin_cases r <;> simp [fin9List]
def BandSpec.slotRole (sp : BandSpec) (bi : ℕ) : Option (Fin 9) :=
  fin9List.find? fun r => sp.roleActive r && decide (sp.roleSlot r = bi)
def BandSpec.slotSizeAff (sp : BandSpec) (bi : ℕ) : Aff3 :=
  match sp.slotRole bi with
  | some r => sp.roleSizeAff r
  | none => aC 0
def BandSpec.slotStartAff (sp : BandSpec) : ℕ → Aff3
  | 0 => if sp.hs = 0 then aAdd (aAdd sp.p1Aff sp.p2Aff) sp.hAff else aAdd sp.p1Aff sp.p2Aff
  | bi + 1 =>
    let prev := sp.slotStartAff bi
    let sz := sp.slotSizeAff bi
    let nxt := aAdd prev sz
    if bi + 1 = sp.hs then aAdd nxt sp.hAff else nxt
def BandSpec.LHAff (sp : BandSpec) : Aff3 :=
  if sp.hs = 0 then aAdd sp.p1Aff sp.p2Aff
  else if sp.hs = sp.nBands then aAdd (sp.slotStartAff (sp.nBands - 1)) (aSub (sp.slotSizeAff (sp.nBands - 1)) (aC 1))
  else aAdd (sp.slotStartAff (sp.hs - 1)) (sp.slotSizeAff (sp.hs - 1))
def BandSpec.MAff (sp : BandSpec) : Aff3 :=
  aAdd (aAdd (aSc 3 sp.aAff) (aSc 5 (aAdd sp.p1Aff sp.p2Aff))) sp.hAff
def BandSpec.buildTaggedPcs (sp : BandSpec) : Option (List (Fin 13 × SymPiece)) :=
  let MAff := sp.MAff
  let Mm1 := aSub MAff (aC 1)
  let Mm2 := aSub MAff (aC 2)
  let lastB := sp.nBands - 1
  let sub := fun pa pb => subAff pa pb sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let mkBand := fun (bi : ℕ) (md : Fin 3) (pA : Aff3) (r6 r12 : ℕ) (s : Fin 4) =>
    symBandAff (decide (bi = lastB)) sp.m1End md pA r6 r12 s (sp.slotStartAff bi) Mm1
      sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let g1Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use1 then some []
    else do
      let x1 ← mkBand (sp.g1 0) (sp.m1 0) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let y1 ← mkBand (sp.g1 1) (sp.m1 1) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let z1 ← mkBand (sp.g1 2) (sp.m1 2) sp.p1Aff sp.rp1_6 sp.rp1_12 sp.s1
      let i1 := [⟨aC 0, sp.p1Aff, 1, aC 0⟩]
      let t1 := [⟨aC 0, sp.p1Aff, -1, Mm2⟩]
      let d1 ← sub x1 t1
      let d2 ← sub y1 x1
      let d3 ← sub z1 y1
      let d4 ← sub i1 z1
      some ([(0, ⟨aC 0, sp.p1Aff, -2, Mm2⟩)] ++
            d1.map (1, ·) ++ d2.map (2, ·) ++ d3.map (3, ·) ++ d4.map (4, ·))
  let g2Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use2 then some []
    else do
      let x2 ← mkBand (sp.g2 0) (sp.m2 0) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let y2 ← mkBand (sp.g2 1) (sp.m2 1) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let z2 ← mkBand (sp.g2 2) (sp.m2 2) sp.p2Aff sp.rp2_6 sp.rp2_12 sp.s2
      let i2 := [⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩]
      let t2 := [⟨aC 0, sp.p2Aff, -1, aSub Mm2 sp.p1Aff⟩]
      let d6 ← sub x2 t2
      let d7 ← sub y2 x2
      let d8 ← sub z2 y2
      let d9 ← sub i2 z2
      some ([(5, ⟨aC 0, sp.p2Aff, -2, aSub Mm2 (aSc 2 sp.p1Aff)⟩)] ++
            d6.map (6, ·) ++ d7.map (7, ·) ++ d8.map (8, ·) ++ d9.map (9, ·))
  let g3Opt : Option (List (Fin 13 × SymPiece)) :=
    if !sp.use3 then some []
    else do
      let x3 ← mkBand (sp.g3 0) (sp.m3 0) sp.aAff sp.ra6 sp.ra12 sp.s3
      let y3 ← mkBand (sp.g3 1) (sp.m3 1) sp.aAff sp.ra6 sp.ra12 sp.s3
      let z3 ← mkBand (sp.g3 2) (sp.m3 2) sp.aAff sp.ra6 sp.ra12 sp.s3
      let d10 ← sub y3 x3
      let d11 ← sub z3 y3
      let d12 ← sub x3 z3
      some (d10.map (10, ·) ++ d11.map (11, ·) ++ d12.map (12, ·))
  match g1Opt, g2Opt, g3Opt with
  | some p1s, some p2s, some p3s => some (p1s ++ p2s ++ p3s)
  | _, _, _ => none
def BandSpec.preOk (sp : BandSpec) : Bool :=
  let ge := fun L rhs => linGeBool L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
  let activeRoles := fin9List.filter sp.roleActive
  let slotsOk :=
    decide (0 < sp.nBands) && decide (sp.hs ≤ sp.nBands) &&
    decide (activeRoles.length = sp.nBands) &&
    activeRoles.all (fun r => decide (sp.roleSlot r < sp.nBands)) &&
    (List.range sp.nBands).all (fun bi =>
      match sp.slotRole bi with
      | some r => decide (sp.roleSlot r = bi)
      | none => false) &&
    activeRoles.all (fun r1 => activeRoles.all (fun r2 =>
      decide (r1 = r2) || decide (sp.roleSlot r1 ≠ sp.roleSlot r2)))
  let sizesOk :=
    decide (0 < sp.qlo) && decide (0 < sp.qhi) &&
    ge sp.aAff 0 && ge sp.p1Aff 0 && ge sp.p2Aff 0 && ge sp.hAff 0 &&
    (!sp.use1 || (ge sp.p1Aff 1 && (decide (sp.rp1_6 ≠ 2) || ge sp.p1Aff 8) && (decide (sp.rp1_6 ≠ 3) || ge sp.p1Aff 9))) &&
    (!sp.use2 || (ge sp.p2Aff 1 && (decide (sp.rp2_6 ≠ 2) || ge sp.p2Aff 8) && (decide (sp.rp2_6 ≠ 3) || ge sp.p2Aff 9))) &&
    (!sp.use3 || (ge sp.aAff 1 && (decide (sp.ra6 ≠ 2) || ge sp.aAff 8) && (decide (sp.ra6 ≠ 3) || ge sp.aAff 9)))
  let endOk :=
    let lastStart := sp.slotStartAff (sp.nBands - 1)
    let lastSz := sp.slotSizeAff (sp.nBands - 1)
    let endPos := aAdd lastStart (aSub lastSz (aC 1))
    let endPosH := if sp.hs = sp.nBands then aAdd endPos sp.hAff else endPos
    let bAff := aAdd sp.p1Aff sp.p2Aff
    endPosH == aSub (aSub sp.MAff (aC 1)) bAff
  slotsOk && sizesOk && endOk
def checkBandSpec (sp : BandSpec) : Bool :=
  if sp.preOk then
    match sp.buildTaggedPcs with
    | some tpcs => checkTrapezoidBool (tpcs.map Prod.snd) sp.hAff sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi
    | none => false
  else false
set_option maxHeartbeats 800000 in
lemma hasStateU_of_checkBandSpec (sp : BandSpec) (hcheck : checkBandSpec sp = true)
    {ks_H : List ℕ} (hG : HasCycleGDL ks_H)
    (k m : ℤ) (a p1 p2 : ℕ)
    (hk : sp.kmin ≤ k)
    (hlo : sp.plo * k + sp.dlo ≤ sp.qlo * m)
    (hhi : sp.qhi * m ≤ sp.phi * k + sp.dhi)
    (ha_eq : sp.aAff.eval k m = (a : ℤ))
    (hp1_eq : sp.p1Aff.eval k m = (p1 : ℤ))
    (hp2_eq : sp.p2Aff.eval k m = (p2 : ℤ))
    (hh_eq : sp.hAff.eval k m = (ks_H.sum : ℤ))
    (hra6 : a ≠ 0 → a % 6 = sp.ra6) (hra12 : a ≠ 0 → (a % 6 = 2 ∨ a % 6 = 3) → a % 12 = sp.ra12)
    (hrp1_6 : p1 ≠ 0 → p1 % 6 = sp.rp1_6) (hrp1_12 : p1 ≠ 0 → (p1 % 6 = 2 ∨ p1 % 6 = 3) → p1 % 12 = sp.rp1_12)
    (hrp2_6 : p2 ≠ 0 → p2 % 6 = sp.rp2_6) (hrp2_12 : p2 ≠ 0 → (p2 % 6 = 2 ∨ p2 % 6 = 3) → p2 % 12 = sp.rp2_12) :
    HasStateU (ks_H ++ List.replicate a 3) (List.replicate (p1 + p2) 5) := by
  simp only [checkBandSpec] at hcheck
  by_cases hpre : sp.preOk = true
  · rw [if_pos hpre] at hcheck
    cases htp : sp.buildTaggedPcs with
    | none => rw [htp] at hcheck; cases hcheck
    | some tpcs =>
      rw [htp] at hcheck
      simp only [BandSpec.preOk, Bool.and_eq_true] at hpre
      rcases hpre with ⟨⟨hslots, hsizes⟩, hendOk⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hslots hsizes
      rcases hslots with ⟨⟨⟨⟨⟨hnB_pos, hhs_le⟩, hact_len⟩, hact_lt⟩, hslot_bi⟩, hact_inj⟩
      rcases hsizes with ⟨⟨⟨⟨⟨⟨⟨⟨hqlo, hqhi⟩, ha0⟩, hp10⟩, hp20⟩, hh0⟩, hu1⟩, hu2⟩, hu3⟩
      have hge := fun {L rhs} (hb : linGeBool L rhs sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) =>
        linGeBool_sound hqlo hqhi hk hlo hhi hb
      have hu1_pos : sp.use1 = true → 1 ≤ p1 := by
        intro hu; rcases hu1 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu2_pos : sp.use2 = true → 1 ≤ p2 := by
        intro hu; rcases hu2 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu3_pos : sp.use3 = true → 1 ≤ a := by
        intro hu; rcases hu3 with h | h
        · rw [hu] at h; cases h
        · have := hge h.1.1; omega
      have hu1_zero : sp.use1 = false → p1 = 0 := by
        intro hu; simp only [BandSpec.use1, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at hp1_eq; omega
      have hu2_zero : sp.use2 = false → p2 = 0 := by
        intro hu; simp only [BandSpec.use2, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at hp2_eq; omega
      have hu3_zero : sp.use3 = false → a = 0 := by
        intro hu; simp only [BandSpec.use3, bne_eq_false_iff_eq] at hu
        rw [hu, Aff3.eval_aC] at ha_eq; omega
      have h23_aux : ∀ {A : Aff3} {u : Bool} {r6 v : ℕ}, A.eval k m = (v : ℤ) → (v ≠ 0 → v % 6 = r6) →
          (u = false → v = 0) →
          ((!u) = true ∨ ((linGeBool A 1 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true ∧
            (r6 ≠ 2 ∨ linGeBool A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true)) ∧
            (r6 ≠ 3 ∨ linGeBool A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true))) →
          (v % 6 = 2 → 8 ≤ v) ∧ (v % 6 = 3 → 9 ≤ v) := by
        intro A u r6 v heq hr6 hz hu
        have hnz : ∀ hne : v ≠ 0, (r6 ≠ 2 ∨ linGeBool A 8 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) ∧
            (r6 ≠ 3 ∨ linGeBool A 9 sp.kmin sp.plo sp.qlo sp.dlo sp.phi sp.qhi sp.dhi = true) := fun hne => by
          have ht : u = true := by cases h : u; exact absurd (hz h) hne; rfl
          rcases hu with hf | ⟨⟨_, h2⟩, h3⟩; rw [ht] at hf; cases hf; exact ⟨h2, h3⟩
        exact ⟨fun h2 => by rcases (hnz (by omega)).1 with h | h; exact absurd ((hr6 (by omega)).symm.trans h2) h; have := hge h; omega,
               fun h3 => by rcases (hnz (by omega)).2 with h | h; exact absurd ((hr6 (by omega)).symm.trans h3) h; have := hge h; omega⟩
      have ⟨hp1_2, hp1_3⟩ := h23_aux hp1_eq hrp1_6 hu1_zero hu1
      have ⟨hp2_2, hp2_3⟩ := h23_aux hp2_eq hrp2_6 hu2_zero hu2
      have ⟨ha_2, ha_3⟩ := h23_aux ha_eq hra6 hu3_zero hu3
      let h := ks_H.sum
      let b := p1 + p2
      let M := 3 * a + 5 * b + h
      have hMAff : sp.MAff.eval k m = (M : ℤ) := by
        simp only [BandSpec.MAff, Aff3.eval_aAdd, Aff3.eval_aSc, ha_eq, hp1_eq, hp2_eq, hh_eq, M, b, h]; push_cast; ring
      have hslot_sz_nonneg : ∀ bi, 0 ≤ (sp.slotSizeAff bi).eval k m := by
        intro bi; simp only [BandSpec.slotSizeAff]
        cases sp.slotRole bi with
        | none => simp [Aff3.eval_aC]
        | some r =>
          simp only [BandSpec.roleSizeAff]
          split_ifs <;> omega
      have hslot_st_ge_b : ∀ bi, (b : ℤ) ≤ (sp.slotStartAff bi).eval k m := by
        intro bi
        induction bi with
        | zero =>
          simp only [BandSpec.slotStartAff]
          split_ifs <;> simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, hh_eq, b] <;> omega
        | succ n ih =>
          simp only [BandSpec.slotStartAff]
          have hs := hslot_sz_nonneg n
          split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
      have hslot_st_mono : ∀ bi1 bi2, bi1 < bi2 →
          (sp.slotStartAff bi1).eval k m + (sp.slotSizeAff bi1).eval k m ≤ (sp.slotStartAff bi2).eval k m := by
        intro bi1 bi2 hlt
        induction bi2 with
        | zero => omega
        | succ n ih =>
          by_cases he : bi1 = n
          · subst he
            simp only [BandSpec.slotStartAff]
            split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
          · have ih' := ih (by omega)
            have hs := hslot_sz_nonneg n
            simp only [BandSpec.slotStartAff]
            split_ifs <;> simp only [Aff3.eval_aAdd, hh_eq] <;> omega
      have hrole_bi : ∀ r : Fin 9, sp.roleActive r = true →
          sp.roleSlot r < sp.nBands ∧ sp.slotRole (sp.roleSlot r) = some r := by
        intro r hr
        have hmem : r ∈ fin9List.filter sp.roleActive := List.mem_filter.mpr ⟨mem_fin9List r, hr⟩
        have hlt := hact_lt r hmem
        refine ⟨hlt, ?_⟩
        have hsr := hslot_bi (sp.roleSlot r) (List.mem_range.mpr hlt)
        cases hq : sp.slotRole (sp.roleSlot r) with
        | none => rw [hq] at hsr; cases hsr
        | some r' =>
          rw [hq] at hsr
          simp only [decide_eq_true_eq] at hsr
          have hr'_in : r' ∈ fin9List.filter sp.roleActive := by
            have hf := List.find?_some hq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
            exact List.mem_filter.mpr ⟨mem_fin9List r', hf.1⟩
          have hinj := hact_inj r hmem r' hr'_in
          rcases hinj with rfl | hne
          · rfl
          · exact absurd hsr.symm hne
      have hlast_sz_pos : 1 ≤ (sp.slotSizeAff (sp.nBands - 1)).eval k m := by
        have hsr := hslot_bi (sp.nBands - 1) (List.mem_range.mpr (by omega))
        cases hq : sp.slotRole (sp.nBands - 1) with
        | none => rw [hq] at hsr; cases hsr
        | some r =>
          have hf := List.find?_some hq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          simp only [BandSpec.slotSizeAff, hq, BandSpec.roleSizeAff]
          simp only [BandSpec.roleActive] at hf
          split_ifs at hf ⊢
          · have := hu1_pos hf.1; omega
          · have := hu2_pos hf.1; omega
          · have := hu3_pos hf.1; omega
      have hendEq : (if sp.hs = sp.nBands then
            (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) + (h : ℤ)
          else (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1)) =
          (M : ℤ) - 1 - (b : ℤ) := by
        have hEq := beq_iff_eq.mp hendOk
        by_cases htop : sp.hs = sp.nBands
        · rw [if_pos htop] at hEq ⊢
          have hv := congrArg (fun x => Aff3.eval x k m) hEq
          simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hMAff, hp1_eq, hp2_eq, hh_eq] at hv
          omega
        · rw [if_neg htop] at hEq ⊢
          have hv := congrArg (fun x => Aff3.eval x k m) hEq
          simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC, hMAff, hp1_eq, hp2_eq] at hv
          omega
      have hM_pos : 1 ≤ M := by
        have := hslot_st_ge_b (sp.nBands - 1); omega
      let L_H : ℕ := (sp.LHAff.eval k m).toNat
      have hLH_eval : sp.LHAff.eval k m = (L_H : ℤ) := by
        have hge_b : (b : ℤ) ≤ sp.LHAff.eval k m := by
          simp only [BandSpec.LHAff]
          split_ifs with hz htop
          · simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, b]; omega
          · have := hslot_st_ge_b (sp.nBands - 1)
            simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]; omega
          · have := hslot_st_ge_b (sp.hs - 1); have := hslot_sz_nonneg (sp.hs - 1)
            simp only [Aff3.eval_aAdd]; omega
        dsimp only [L_H]; exact (Int.toNat_of_nonneg (by omega)).symm
      have hLH_lo : b ≤ L_H := by
        have : (b : ℤ) ≤ sp.LHAff.eval k m := by
          simp only [BandSpec.LHAff]
          split_ifs with hz htop
          · simp only [Aff3.eval_aAdd, hp1_eq, hp2_eq, b]; omega
          · have := hslot_st_ge_b (sp.nBands - 1)
            simp only [Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]; omega
          · have := hslot_st_ge_b (sp.hs - 1); have := hslot_sz_nonneg (sp.hs - 1)
            simp only [Aff3.eval_aAdd]; omega
        omega
      have hLH_vs_slot : ∀ bi < sp.nBands,
          (bi < sp.hs → (if bi = sp.nBands - 1 then (sp.slotStartAff bi).eval k m + (sp.slotSizeAff bi).eval k m - 1
                         else (sp.slotStartAff bi).eval k m + (sp.slotSizeAff bi).eval k m) ≤ (L_H : ℤ)) ∧
          (sp.hs ≤ bi → (L_H : ℤ) + (h : ℤ) ≤ (sp.slotStartAff bi).eval k m) := by
        intro bi hbi
        constructor
        · intro hlt
          by_cases htop : sp.hs = sp.nBands
          · have h1 : sp.LHAff.eval k m =
                (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) := by
              simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_pos htop, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]
            by_cases he : bi = sp.nBands - 1
            · subst he; rw [if_pos rfl]; omega
            · rw [if_neg he]; have hm := hslot_st_mono bi (sp.nBands - 1) (by omega); omega
          · have hne0 : sp.hs ≠ 0 := by omega
            have h1 : sp.LHAff.eval k m = (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m := by
              simp only [BandSpec.LHAff, if_neg hne0, if_neg htop, Aff3.eval_aAdd]
            rw [if_neg (by omega : bi ≠ sp.nBands - 1)]
            by_cases he : bi = sp.hs - 1
            · subst he; omega
            · have hm := hslot_st_mono bi (sp.hs - 1) (by omega); have hs0 := hslot_sz_nonneg (sp.hs - 1); omega
        · intro hge'
          have htop : sp.hs ≠ sp.nBands := by omega
          have hst_hs : (L_H : ℤ) + (h : ℤ) ≤ (sp.slotStartAff sp.hs).eval k m := by
            rcases Nat.eq_zero_or_pos sp.hs with hz | hpos
            · simp only [BandSpec.slotStartAff, BandSpec.LHAff, hz, ↓reduceIte, Aff3.eval_aAdd, hp1_eq, hp2_eq, hh_eq, h] at hLH_eval ⊢
              omega
            · have hsucc : sp.hs = (sp.hs - 1) + 1 := by omega
              have h1 : (sp.slotStartAff sp.hs).eval k m =
                  (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m + (h : ℤ) := by
                conv_lhs => rw [hsucc]
                simp only [BandSpec.slotStartAff, show (sp.hs - 1) + 1 = sp.hs by omega, ↓reduceIte, Aff3.eval_aAdd, hh_eq, h]
              have h2 : sp.LHAff.eval k m =
                  (sp.slotStartAff (sp.hs - 1)).eval k m + (sp.slotSizeAff (sp.hs - 1)).eval k m := by
                simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_neg htop, Aff3.eval_aAdd]
              omega
          by_cases he : bi = sp.hs
          · subst he; exact hst_hs
          · have hm := hslot_st_mono sp.hs bi (by omega)
            have hs0 := hslot_sz_nonneg sp.hs
            omega
      have hLH_hi : L_H + h + b + 1 ≤ M := by
        by_cases he : sp.hs = sp.nBands
        · have h1 : sp.LHAff.eval k m =
              (sp.slotStartAff (sp.nBands - 1)).eval k m + ((sp.slotSizeAff (sp.nBands - 1)).eval k m - 1) := by
            simp only [BandSpec.LHAff, if_neg (by omega : sp.hs ≠ 0), if_pos he, Aff3.eval_aAdd, Aff3.eval_aSub, Aff3.eval_aC]
          rw [if_pos he] at hendEq
          omega
        · have h1 := (hLH_vs_slot (sp.nBands - 1) (by omega)).2 (by omega)
          rw [if_neg he] at hendEq
          omega
      let Lslot : ℕ → ℕ := fun bi => ((sp.slotStartAff bi).eval k m).toNat
      have hLslot_eq : ∀ bi, (sp.slotStartAff bi).eval k m = (Lslot bi : ℤ) := fun bi => by
        have := hslot_st_ge_b bi; dsimp only [Lslot]; exact (Int.toNat_of_nonneg (by omega)).symm
      let mkFn : ℕ → Fin 3 → Fin 4 → ℕ → (ℕ → ℕ) := fun bi md s p =>
        bandVal p (Lslot bi) (M - 1) (decide (bi = sp.nBands - 1)) sp.m1End md s
      let x1 := mkFn (sp.g1 0) (sp.m1 0) sp.s1 p1
      let y1 := mkFn (sp.g1 1) (sp.m1 1) sp.s1 p1
      let z1 := mkFn (sp.g1 2) (sp.m1 2) sp.s1 p1
      let x2 := mkFn (sp.g2 0) (sp.m2 0) sp.s2 p2
      let y2 := mkFn (sp.g2 1) (sp.m2 1) sp.s2 p2
      let z2 := mkFn (sp.g2 2) (sp.m2 2) sp.s2 p2
      let x3 := mkFn (sp.g3 0) (sp.m3 0) sp.s3 a
      let y3 := mkFn (sp.g3 1) (sp.m3 1) sp.s3 a
      let z3 := mkFn (sp.g3 2) (sp.m3 2) sp.s3 a
      let lastRoleFin : Fin 12 :=
        match sp.slotRole (sp.nBands - 1) with
        | some r => ⟨3 + r.1, by omega⟩
        | none => 3
      let slotAt : ℕ → Fin 12 := fun v =>
        match (List.range sp.nBands).find? (fun bi =>
          let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                    else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
          decide (Lslot bi ≤ v ∧ v < hi)) with
        | some bi =>
          match sp.slotRole bi with
          | some r => ⟨3 + r.1, by omega⟩
          | none => 3
        | none => 3
      let reg : ℕ → Fin 12 := fun v =>
        if v < b then 0
        else if M - 1 - b ≤ v ∧ v < M - 1 then 1
        else if v = M - 1 then lastRoleFin
        else if L_H ≤ v ∧ v < L_H + h then 2
        else slotAt v
      have hslot_upper : ∀ bi < sp.nBands,
          (if bi = sp.nBands - 1 then (Lslot bi : ℤ) + (sp.slotSizeAff bi).eval k m - 1
           else (Lslot bi : ℤ) + (sp.slotSizeAff bi).eval k m) ≤ (M : ℤ) - 1 - (b : ℤ) := by
        intro bi hbi
        by_cases hl : bi = sp.nBands - 1
        · rw [if_pos hl, hl, ← hLslot_eq]
          split_ifs at hendEq <;> omega
        · rw [if_neg hl, ← hLslot_eq]
          have hm := hslot_st_mono bi (sp.nBands - 1) (by omega)
          split_ifs at hendEq <;> omega
      have hband_ok : ∀ (r : Fin 9) (md : Fin 3) (s : Fin 4) (p : ℕ),
          (p ≠ 0 → sp.roleActive r = true) →
          (sp.roleSizeAff r).eval k m = (p : ℤ) →
          (p % 6 = 2 → 8 ≤ p) → (p % 6 = 3 → 9 ≤ p) →
          (∀ j < p, mkFn (sp.roleSlot r) md s p j < M) ∧
          (∀ j < p, reg (mkFn (sp.roleSlot r) md s p j) = ⟨3 + r.1, by omega⟩) ∧
          (∀ j1 < p, ∀ j2 < p, mkFn (sp.roleSlot r) md s p j1 = mkFn (sp.roleSlot r) md s p j2 → j1 = j2) := by
        intro r md s p hact hp_sz hp2 hp3
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hmem := bandVal_mem (L := Lslot (sp.roleSlot r)) (Mm1 := M - 1)
            (isLast := decide (sp.roleSlot r = sp.nBands - 1)) (m1End := sp.m1End) (md := md) (s := s) hp2 hp3 hj
          rcases hmem with ⟨hf, h1, h2⟩ | ⟨ht, h12 | hm1⟩
          · have hne : sp.roleSlot r ≠ sp.nBands - 1 := by simpa using hf
            rw [if_neg hne, hsz_eq] at hup; dsimp only [mkFn]; omega
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            rw [if_pos heq, hsz_eq] at hup; dsimp only [mkFn]; omega
          · dsimp only [mkFn]; omega
        · intro j hj
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hge_b := hslot_st_ge_b (sp.roleSlot r)
          have hLs := hLslot_eq (sp.roleSlot r)
          have hvsH := hLH_vs_slot (sp.roleSlot r) hbi_lt
          have hmem := bandVal_mem (L := Lslot (sp.roleSlot r)) (Mm1 := M - 1)
            (isLast := decide (sp.roleSlot r = sp.nBands - 1)) (m1End := sp.m1End) (md := md) (s := s) hp2 hp3 hj
          let v := mkFn (sp.roleSlot r) md s p j
          have hv_def : v = bandVal p (Lslot (sp.roleSlot r)) (M - 1) (decide (sp.roleSlot r = sp.nBands - 1)) sp.m1End md s j := rfl
          have hslot_hit : ∀ (h1 : Lslot (sp.roleSlot r) ≤ v)
              (h2 : v < if sp.roleSlot r = sp.nBands - 1 then Lslot (sp.roleSlot r) + p - 1 else Lslot (sp.roleSlot r) + p),
              reg v = ⟨3 + r.1, by omega⟩ := fun h1 h2 => by
            have hnotH : ¬ (L_H ≤ v ∧ v < L_H + h) := by
              by_cases hlt : sp.roleSlot r < sp.hs
              · have := hvsH.1 hlt; split_ifs at h2 this <;> omega
              · have := hvsH.2 (by omega); omega
            have hup' : (if sp.roleSlot r = sp.nBands - 1 then (Lslot (sp.roleSlot r) : ℤ) + (p : ℤ) - 1
                else (Lslot (sp.roleSlot r) : ℤ) + (p : ℤ)) ≤ (M : ℤ) - 1 - (b : ℤ) := by rwa [hsz_eq] at hup
            dsimp only [reg]
            rw [if_neg (by omega), if_neg (by split_ifs at h2 hup' <;> omega), if_neg (by split_ifs at h2 hup' <;> omega), if_neg hnotH]
            dsimp only [slotAt]
            have hfind : (List.range sp.nBands).find? (fun bi =>
                let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi ≤ v ∧ v < hi)) = some (sp.roleSlot r) := by
              cases hfnd : (List.range sp.nBands).find? (fun bi =>
                let hi := if bi = sp.nBands - 1 then Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat - 1
                          else Lslot bi + ((sp.slotSizeAff bi).eval k m).toNat
                decide (Lslot bi ≤ v ∧ v < hi)) with
              | none =>
                have hnone := List.find?_eq_none.mp hfnd (sp.roleSlot r) (List.mem_range.mpr hbi_lt)
                simp only [decide_eq_true_eq, show ((sp.slotSizeAff (sp.roleSlot r)).eval k m).toNat = p by omega] at hnone
                exact absurd ⟨h1, h2⟩ hnone
              | some bi' =>
                have hbi'_in := List.mem_range.mp (List.mem_of_find?_eq_some hfnd)
                have hbi'_p := List.find?_some hfnd; simp only [decide_eq_true_eq] at hbi'_p
                have hbi'_eq : bi' = sp.roleSlot r := by
                  by_contra hneq; rcases Nat.lt_or_gt_of_ne hneq with hlt | hgt
                  · have hm := hslot_st_mono bi' (sp.roleSlot r) hlt; have hLs' := hLslot_eq bi'; have hsz' := hslot_sz_nonneg bi'
                    split_ifs at hbi'_p <;> omega
                  · have hm := hslot_st_mono (sp.roleSlot r) bi' hgt; have hLs' := hLslot_eq bi'
                    split_ifs at h2 <;> omega
                rw [hbi'_eq]
            rw [hfind]; dsimp only; rw [hsr]
          rcases hmem with ⟨hf, h1, h2⟩ | ⟨ht, ⟨h1, h2⟩ | hm1⟩
          · have hne : sp.roleSlot r ≠ sp.nBands - 1 := by simpa using hf
            exact hslot_hit h1 (by rw [if_neg hne]; exact h2)
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            exact hslot_hit h1 (by rw [if_pos heq]; exact h2)
          · have heq : sp.roleSlot r = sp.nBands - 1 := by simpa using ht
            dsimp only [reg]; rw [if_neg (by omega), if_neg (by omega), if_pos hm1]; dsimp only [lastRoleFin]; rw [← heq, hsr]
        · intro j1 h1 j2 h2 heq
          have hrA := hact (by omega)
          rcases hrole_bi r hrA with ⟨hbi_lt, hsr⟩
          have hsz_eq : (sp.slotSizeAff (sp.roleSlot r)).eval k m = (p : ℤ) := by
            simp only [BandSpec.slotSizeAff, hsr, hp_sz]
          have hup := hslot_upper (sp.roleSlot r) hbi_lt
          have hMm1 : Lslot (sp.roleSlot r) + p - 1 ≤ M - 1 := by
            split_ifs at hup <;> omega
          exact bandVal_inj hp2 hp3 hMm1 h1 h2 heq
      simp only [checkTrapezoidBool, Bool.and_eq_true, List.all_eq_true] at hcheck
      rcases hcheck with ⟨hchk_pcs, hchk_sep⟩
      have hpc_snd : ∀ tp ∈ tpcs,
          0 ≤ tp.2.lo.eval k m ∧ 1 ≤ tp.2.hi.eval k m - tp.2.lo.eval k m ∧
          (tp.2.normSingleton.toAP k m).injectiveOn ∧ (tp.2.normSingleton.toAP k m).absGe h := by
        intro tp htp_mem
        exact checkPieceBool_sound hqlo hqhi hk hlo hhi hh_eq (hchk_pcs tp.2 (List.mem_map.mpr ⟨tp, htp_mem, rfl⟩))
      let apPcs : List (Fin 13 × APPiece) := tpcs.map fun tp => (tp.1, tp.2.normSingleton.toAP k m)
      have hap_sep : (apPcs.map Prod.snd).Pairwise APPiece.separated := by
        have hmap : apPcs.map Prod.snd = (tpcs.map Prod.snd).map (fun s => s.normSingleton.toAP k m) := by
          simp [apPcs, Function.comp]
        rw [hmap]
        exact checkAllPairSepFast_sound_sym hqlo hqhi hk hlo hhi
          (fun s hs => by
            rcases List.mem_map.mp hs with ⟨tp, htm, rfl⟩
            exact ⟨(hpc_snd tp htm).1, (hpc_snd tp htm).2.1⟩) hchk_sep
      have hap_abs : ∀ kp ∈ apPcs, kp.2.absGe h := by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp, htm, rfl⟩
        exact (hpc_snd tp htm).2.2.2
      have hap_inj : ∀ kp ∈ apPcs, kp.2.injectiveOn := by
        intro kp hkp
        rcases List.mem_map.mp hkp with ⟨tp, htm, rfl⟩
        exact (hpc_snd tp htm).2.2.1
      have hlift : ∀ (kd : Fin 13) (sub : List SymPiece) (j : ℕ) (val : ℤ),
          (∀ s ∈ sub, (kd, s) ∈ tpcs) →
          (∃ s ∈ sub, 0 ≤ s.lo.eval k m ∧ (s.lo.eval k m).toNat ≤ j ∧ j < (s.hi.eval k m).toNat ∧
            val = s.sl * (j : ℤ) + s.off.eval k m) →
          ∃ idx : Fin apPcs.length,
            (apPcs[idx]).1 = kd ∧ (apPcs[idx]).2.lo ≤ j ∧ j < (apPcs[idx]).2.hi ∧
            val = (apPcs[idx]).2.sl * (j : ℤ) + (apPcs[idx]).2.off := by
        intro kd sub j val hsub ⟨s, hsm, h0, hjlo, hjhi, hev⟩
        have hmem_t : (kd, s) ∈ tpcs := hsub s hsm
        rcases List.mem_iff_getElem.mp hmem_t with ⟨i, hi_lt, hget⟩
        have hbn := hpc_snd (kd, s) hmem_t
        have hnorm := SymPiece.normSingleton_eval hbn.1 hbn.2.1 hjlo hjhi
        refine ⟨⟨i, by simp [apPcs, hi_lt]⟩, ?_, ?_, ?_, ?_⟩
        · simp [apPcs, hget]
        · simp [apPcs, hget, SymPiece.toAP, hnorm.2.1, hjlo]
        · simp [apPcs, hget, SymPiece.toAP, hnorm.2.2, hjhi]
        · simp only [apPcs, List.getElem_map, Fin.getElem_fin, hget, SymPiece.toAP]
          rw [hev, hnorm.1]
      have hb0 := hband_ok 0 (sp.m1 0) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb1 := hband_ok 1 (sp.m1 1) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb2 := hband_ok 2 (sp.m1 2) sp.s1 p1 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use1; exact absurd (hu1_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp1_eq]) hp1_2 hp1_3
      have hb3 := hband_ok 3 (sp.m2 0) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb4 := hband_ok 4 (sp.m2 1) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb5 := hband_ok 5 (sp.m2 2) sp.s2 p2 (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use2; exact absurd (hu2_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, hp2_eq]) hp2_2 hp2_3
      have hb6 := hband_ok 6 (sp.m3 0) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      have hb7 := hband_ok 7 (sp.m3 1) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      have hb8 := hband_ok 8 (sp.m3 2) sp.s3 a (fun hne => by simp only [BandSpec.roleActive]; cases h : sp.use3; exact absurd (hu3_zero h) hne; rfl) (by simp [BandSpec.roleSizeAff, ha_eq]) ha_2 ha_3
      refine hasStateU_of_bandData hG a p1 p2 L_H x1 y1 z1 x2 y2 z2 x3 y3 z3
        hLH_lo hLH_hi reg
        (fun i hi => by dsimp only [reg]; rw [if_pos hi])
        (fun i hi => by dsimp only [reg]; rw [if_neg (by omega), if_pos (by omega)])
        (fun u hu => by dsimp only [reg]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)])
        hb0.1 hb0.2.1 hb0.2.2 hb1.1 hb1.2.1 hb1.2.2 hb2.1 hb2.2.1 hb2.2.2
        hb3.1 hb3.2.1 hb3.2.2 hb4.1 hb4.2.1 hb4.2.2 hb5.1 hb5.2.1 hb5.2.2
        hb6.1 hb6.2.1 hb6.2.2 hb7.1 hb7.2.1 hb7.2.2 hb8.1 hb8.2.1 hb8.2.2
        apPcs hap_sep hap_abs hap_inj ?_
      intro kind j h1k h2k h3k
      simp only [BandSpec.buildTaggedPcs] at htp
      have hMm1_eq : (aSub sp.MAff (aC 1)).eval k m = ((M - 1 : ℕ) : ℤ) := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hMAff]; omega
      have hMm2_eq : (aSub sp.MAff (aC 2)).eval k m = (M : ℤ) - 2 := by
        rw [Aff3.eval_aSub, Aff3.eval_aC, hMAff]
      generalize hg1 : (if !sp.use1 then some [] else _) = g1Opt at htp
      generalize hg2 : (if !sp.use2 then some [] else _) = g2Opt at htp
      generalize hg3 : (if !sp.use3 then some [] else _) = g3Opt at htp
      cases g1Opt with
      | none => cases htp
      | some p1s =>
        cases g2Opt with
        | none => cases htp
        | some p2s =>
          cases g3Opt with
          | none => cases htp
          | some p3s =>
            cases htp
            rcases kind with ⟨kv, hkv⟩
            dsimp only at h1k h2k h3k
            by_cases hk1 : kv < 5
            · have hj : j < p1 := h1k hk1
              have hu1t : sp.use1 = true := by cases h : sp.use1; exact absurd (hu1_zero h) (by omega); rfl
              simp only [hu1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg1
              rcases hg1 with ⟨px1, hx1, py1, hy1, pz1, hz1, pd1, hd1, pd2, hd2, pd3, hd3, pd4, hd4, hret⟩; cases hret
              have hcx1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 0)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hx1
              have hcy1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 1)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hy1
              have hcz1 := symBandAff_cov hqlo hqhi hk hlo hhi hp1_eq (hLslot_eq (sp.g1 2)) hMm1_eq (hrp1_6 (by omega)) (hrp1_12 (by omega)) hp1_2 hp1_3 hz1
              have hci1 : SymCov [⟨aC 0, sp.p1Aff, 1, aC 0⟩] k m p1 (fun i => (i : ℤ)) := fun i hi =>
                ⟨⟨aC 0, sp.p1Aff, 1, aC 0⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by simp [Aff3.eval_aC]⟩
              have hct1 : SymCov [⟨aC 0, sp.p1Aff, -1, aSub sp.MAff (aC 2)⟩] k m p1 (fun i => ((M - 2 - i : ℕ) : ℤ)) := fun i hi =>
                ⟨⟨aC 0, sp.p1Aff, -1, aSub sp.MAff (aC 2)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega, by dsimp only; rw [hMm2_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
              match kv with
              | 0 =>
                exact hlift ⟨0, hkv⟩ [⟨aC 0, sp.p1Aff, -2, aSub sp.MAff (aC 2)⟩] j _
                  (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; simp)
                  ⟨⟨aC 0, sp.p1Aff, -2, aSub sp.MAff (aC 2)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp1_eq]; omega,
                    by dsimp only; simp only [bandArcDiff, hMm2_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
              | 1 => exact hlift ⟨1, hkv⟩ pd1 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx1 hct1 hd1 j hj)
              | 2 => exact hlift ⟨2, hkv⟩ pd2 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy1 hcx1 hd2 j hj)
              | 3 => exact hlift ⟨3, hkv⟩ pd3 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz1 hcy1 hd3 j hj)
              | 4 => exact hlift ⟨4, hkv⟩ pd4 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci1 hcz1 hd4 j hj)
              | n + 5 => omega
            · by_cases hk2 : kv < 10
              · have hj : j < p2 := h2k (by omega) hk2
                have hu2t : sp.use2 = true := by cases h : sp.use2; exact absurd (hu2_zero h) (by omega); rfl
                simp only [hu2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg2
                rcases hg2 with ⟨px2, hx2, py2, hy2, pz2, hz2, pd6, hd6, pd7, hd7, pd8, hd8, pd9, hd9, hret⟩; cases hret
                have hcx2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 0)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hx2
                have hcy2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 1)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hy2
                have hcz2 := symBandAff_cov hqlo hqhi hk hlo hhi hp2_eq (hLslot_eq (sp.g2 2)) hMm1_eq (hrp2_6 (by omega)) (hrp2_12 (by omega)) hp2_2 hp2_3 hz2
                have hci2 : SymCov [⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩] k m p2 (fun i => ((p1 + i : ℕ) : ℤ)) := fun i hi =>
                  ⟨⟨aC 0, sp.p2Aff, 1, sp.p1Aff⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [hp1_eq]; omega⟩
                have hct2 : SymCov [⟨aC 0, sp.p2Aff, -1, aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩] k m p2 (fun i => ((M - 2 - (p1 + i) : ℕ) : ℤ)) := fun i hi =>
                  ⟨⟨aC 0, sp.p2Aff, -1, aSub (aSub sp.MAff (aC 2)) sp.p1Aff⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega, by dsimp only; rw [Aff3.eval_aSub, hMm2_eq, hp1_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
                match kv with
                | 5 =>
                  exact hlift ⟨5, hkv⟩ [⟨aC 0, sp.p2Aff, -2, aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩] j _
                    (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; simp)
                    ⟨⟨aC 0, sp.p2Aff, -2, aSub (aSub sp.MAff (aC 2)) (aSc 2 sp.p1Aff)⟩, by simp, by simp [Aff3.eval_aC], by simp [Aff3.eval_aC], by dsimp only; rw [hp2_eq]; omega,
                      by dsimp only; simp only [bandArcDiff, Aff3.eval_aSub, Aff3.eval_aSc, hMm2_eq, hp1_eq]; have : M = 3 * a + 5 * (p1 + p2) + h := rfl; omega⟩
                | 6 => exact hlift ⟨6, hkv⟩ pd6 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx2 hct2 hd6 j hj)
                | 7 => exact hlift ⟨7, hkv⟩ pd7 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy2 hcx2 hd7 j hj)
                | 8 => exact hlift ⟨8, hkv⟩ pd8 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz2 hcy2 hd8 j hj)
                | 9 => exact hlift ⟨9, hkv⟩ pd9 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hci2 hcz2 hd9 j hj)
                | 0 | 1 | 2 | 3 | 4 | n + 10 => omega
              · have hj : j < a := h3k (by omega)
                have hu3t : sp.use3 = true := by cases h : sp.use3; exact absurd (hu3_zero h) (by omega); rfl
                simp only [hu3t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hg3
                rcases hg3 with ⟨px3, hx3, py3, hy3, pz3, hz3, pd10, hd10, pd11, hd11, pd12, hd12, hret⟩; cases hret
                have hcx3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 0)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hx3
                have hcy3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 1)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hy3
                have hcz3 := symBandAff_cov hqlo hqhi hk hlo hhi ha_eq (hLslot_eq (sp.g3 2)) hMm1_eq (hra6 (by omega)) (hra12 (by omega)) ha_2 ha_3 hz3
                match kv with
                | 10 => exact hlift ⟨10, hkv⟩ pd10 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcy3 hcx3 hd10 j hj)
                | 11 => exact hlift ⟨11, hkv⟩ pd11 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcz3 hcy3 hd11 j hj)
                | 12 => exact hlift ⟨12, hkv⟩ pd12 j _ (fun s hs => by simp [List.mem_map.mpr ⟨s, hs, rfl⟩]) (subAff_cov hqlo hqhi hk hlo hhi hcx3 hcz3 hd12 j hj)
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | n + 13 => omega
  · rw [if_neg hpre] at hcheck; cases hcheck
def f3N (t : ℕ × ℕ × ℕ) : Fin 3 → ℕ := fun i => match i.1 with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
def toF3' : ℕ → Fin 3 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
def toF4' : ℕ → Fin 4 | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
def f3F (t : ℕ × ℕ × ℕ) : Fin 3 → Fin 3 := fun i => match i.1 with | 0 => toF3' t.1 | 1 => toF3' t.2.1 | _ => toF3' t.2.2

/-! ## The two layouts for pentagons

Split the rows into two groups of sizes p and q. Every row i starts
with i and 5(p+q)-2-i. There are three more columns per group.
We distribute these over six consecutive intervals, moving the last
label of the top interval to 5(p+q)-1. Column modes 0, 1 and 2 mean
increasing, decreasing and a queens permutation, respectively.
The two layouts place the permuted column of the second group in
different positions. All interval sizes are affine functions of t.
-/

private def marked (n : ℕ) : Prop :=
  HasStateU [] (List.replicate n 5)

private def layout (x y u v : ℕ) (alt : Bool) (s r : Fin 4) : BandSpec where
  aAff := aC 0
  p1Aff := ⟨x, u, 0⟩
  p2Aff := ⟨y, v, 0⟩
  hAff := aC 0
  ra6 := 0
  ra12 := 0
  rp1_6 := x % 6
  rp1_12 := x % 12
  rp2_6 := y % 6
  rp2_12 := y % 12
  nBands := 6
  hs := 0
  m1End := false
  g1 := f3N (if alt then (0, 4, 5) else (0, 1, 5))
  g2 := f3N (if alt then (1, 3, 2) else (2, 4, 3))
  g3 := fun _ => 0
  m1 := f3F (0, 2, 1)
  m2 := f3F (if alt then (2, 0, 1) else (0, 2, 1))
  m3 := fun _ => 0
  s1 := s
  s2 := r
  s3 := 0
  kmin := 0
  plo := 0
  qlo := 1
  dlo := 0
  phi := 0
  qhi := 1
  dhi := 0

private lemma family (x y u v : ℕ) (alt : Bool) (s r : Fin 4)
    (h : checkBandSpec (layout x y u v alt s r) = true)
    (hu : u % 6 = 0) (hv : v % 6 = 0)
    (hx : x % 6 ≠ 2 ∧ x % 6 ≠ 3) (hy : y % 6 ≠ 2 ∧ y % 6 ≠ 3)
    (t : ℕ) : marked (x + y + (u + v) * t) := by
  have hp : (x + u * t) % 6 = x % 6 := by
    rw [Nat.add_mod, Nat.mul_mod, hu, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  have hq : (y + v * t) % 6 = y % 6 := by
    rw [Nat.add_mod, Nat.mul_mod, hv, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  have he : x + y + (u + v) * t = x + u * t + (y + v * t) := by ring
  rw [he]
  exact hasStateU_of_checkBandSpec _ h hasCycleGDL_nil t 0 0 (x + u * t) (y + v * t)
    (by simp [layout]) (by simp [layout]) (by simp [layout])
    (by simp [layout, aC, Aff3.eval]) (by simp [layout, Aff3.eval])
    (by simp [layout, Aff3.eval]) (by simp [layout, aC, Aff3.eval])
    (by simp) (by simp) (fun _ => hp) (fun _ hbad => by omega)
    (fun _ => hq) (fun _ hbad => by omega)

/-! ## Progressions and the six leftover counts

The parameter starts at zero for every family. Each finite check below
certifies separation of the affine progressions for all t.
-/

private lemma count12 (t : ℕ) : marked (12 + 12 * t) :=
  family 5 7 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count13 (t : ℕ) : marked (13 + 12 * t) :=
  family 6 7 6 6 true 1 3 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count14 (t : ℕ) : marked (14 + 12 * t) :=
  family 7 7 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count39 (t : ℕ) : marked (39 + 36 * t) :=
  family 16 23 12 24 true 0 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count51 (t : ℕ) : marked (51 + 36 * t) :=
  family 22 29 12 24 true 0 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count27 (t : ℕ) : marked (27 + 36 * t) :=
  family 10 17 12 24 true 0 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count16 (t : ℕ) : marked (16 + 12 * t) :=
  family 5 11 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count41 (t : ℕ) : marked (41 + 36 * t) :=
  family 16 25 12 24 true 0 2 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count17 (t : ℕ) : marked (17 + 36 * t) :=
  family 6 11 12 24 true 0 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count29 (t : ℕ) : marked (29 + 36 * t) :=
  family 10 19 12 24 true 1 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count18 (t : ℕ) : marked (18 + 12 * t) :=
  family 7 11 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count79 (t : ℕ) : marked (79 + 36 * t) :=
  family 30 49 12 24 true 0 2 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count19 (t : ℕ) : marked (19 + 36 * t) :=
  family 7 12 12 24 true 1 1 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count31 (t : ℕ) : marked (31 + 36 * t) :=
  family 12 19 12 24 true 0 2 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count20 (t : ℕ) : marked (20 + 12 * t) :=
  family 7 13 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count9 (t : ℕ) : marked (9 + 12 * t) :=
  family 4 5 6 6 true 1 3 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count10 (t : ℕ) : marked (10 + 12 * t) :=
  family 5 5 6 6 false 0 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma count11 (t : ℕ) : marked (11 + 12 * t) :=
  family 5 6 6 6 true 1 0 (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) t

private lemma seed5 : marked 5 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 5 5)
    [[0, 23, 24, 8, 17], [1, 22, 11, 5, 15], [2, 21, 9, 13, 6],
     [3, 20, 12, 10, 18], [4, 19, 16, 7, 14]]
    (by decide +kernel) (by decide +kernel)

private lemma seed6 : marked 6 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 6 5)
    [[0, 28, 7, 12, 14], [1, 27, 16, 6, 21], [2, 26, 11, 17, 20],
     [3, 25, 19, 29, 22], [4, 24, 8, 15, 13], [5, 23, 18, 10, 9]]
    (by decide +kernel) (by decide +kernel)

private lemma seed7 : marked 7 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 7 5)
    [[0, 33, 7, 22, 8], [1, 32, 13, 26, 24], [2, 31, 14, 23, 18],
     [3, 30, 20, 21, 25], [4, 29, 9, 11, 17], [5, 28, 16, 10, 34],
     [6, 27, 12, 19, 15]]
    (by decide +kernel) (by decide +kernel)

private lemma seed8 : marked 8 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 8 5)
    [[0, 38, 9, 29, 22], [1, 37, 10, 26, 18], [2, 36, 24, 15, 12],
     [3, 35, 39, 11, 21], [4, 34, 8, 16, 23], [5, 33, 13, 25, 30],
     [6, 32, 17, 19, 20], [7, 31, 27, 14, 28]]
    (by decide +kernel) (by decide +kernel)

private lemma seed15 : marked 15 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 15 5)
    [[0, 73, 27, 54, 45], [1, 72, 21, 22, 29], [2, 71, 19, 17, 57],
     [3, 70, 28, 49, 41], [4, 69, 34, 39, 53], [5, 68, 38, 47, 30],
     [6, 67, 33, 32, 16], [7, 66, 48, 43, 55], [8, 65, 36, 23, 51],
     [9, 64, 31, 25, 35], [10, 63, 42, 50, 74], [11, 62, 18, 20, 58],
     [12, 61, 24, 56, 15], [13, 60, 37, 26, 52], [14, 59, 44, 40, 46]]
    (by decide +kernel) (by decide +kernel)

private lemma seed43 : marked 43 :=
  hasStateU_of_verifyTableUBool [] (List.replicate 43 5)
    [[0, 213, 68, 154, 162], [1, 212, 111, 45, 159], [2, 211, 125, 49, 83],
     [3, 210, 43, 65, 164], [4, 209, 63, 156, 148], [5, 208, 44, 149, 72],
     [6, 207, 132, 81, 128], [7, 206, 138, 118, 80], [8, 205, 95, 116, 90],
     [9, 204, 79, 82, 98], [10, 203, 75, 146, 131], [11, 202, 61, 103, 144],
     [12, 201, 140, 62, 129], [13, 200, 85, 114, 153], [14, 199, 112, 91, 51],
     [15, 198, 89, 104, 214], [16, 197, 166, 107, 108], [17, 196, 100, 84, 135],
     [18, 195, 60, 130, 150], [19, 194, 47, 101, 158], [20, 193, 93, 145, 147],
     [21, 192, 168, 52, 48], [22, 191, 71, 94, 170], [23, 190, 66, 157, 55],
     [24, 189, 127, 117, 70], [25, 188, 109, 142, 137], [26, 187, 57, 163, 169],
     [27, 186, 67, 102, 120], [28, 185, 141, 99, 64], [29, 184, 119, 50, 113],
     [30, 183, 77, 155, 121], [31, 182, 126, 115, 165], [32, 181, 123, 133, 92],
     [33, 180, 110, 87, 96], [34, 179, 151, 46, 86], [35, 178, 106, 53, 78],
     [36, 177, 152, 139, 143], [37, 176, 73, 54, 134], [38, 175, 76, 69, 161],
     [39, 174, 160, 105, 56], [40, 173, 88, 59, 58], [41, 172, 74, 136, 167],
     [42, 171, 97, 124, 122]]
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private lemma all_counts (n : ℕ) (hn : 5 ≤ n) : marked n := by
  by_cases h5 : n = 5
  · exact h5.symm ▸ seed5
  by_cases h6 : n = 6
  · exact h6.symm ▸ seed6
  by_cases h7 : n = 7
  · exact h7.symm ▸ seed7
  by_cases h8 : n = 8
  · exact h8.symm ▸ seed8
  by_cases h15 : n = 15
  · exact h15.symm ▸ seed15
  by_cases h43 : n = 43
  · exact h43.symm ▸ seed43
  -- Only one modulus is needed to dispatch both step sizes.
  have hm : n % 36 < 36 := Nat.mod_lt _ (by decide)
  by_cases r12 : n % 36 = 0 ∨ n % 36 = 12 ∨ n % 36 = 24
  · have he : n = 12 + 12 * ((n - 12) / 12) := by omega
    exact he.symm ▸ count12 ((n - 12) / 12)
  by_cases r13 : n % 36 = 1 ∨ n % 36 = 13 ∨ n % 36 = 25
  · have he : n = 13 + 12 * ((n - 13) / 12) := by omega
    exact he.symm ▸ count13 ((n - 13) / 12)
  by_cases r14 : n % 36 = 2 ∨ n % 36 = 14 ∨ n % 36 = 26
  · have he : n = 14 + 12 * ((n - 14) / 12) := by omega
    exact he.symm ▸ count14 ((n - 14) / 12)
  by_cases r39 : n % 36 = 3
  · have he : n = 39 + 36 * ((n - 39) / 36) := by omega
    exact he.symm ▸ count39 ((n - 39) / 36)
  by_cases r51 : n % 36 = 15
  · have he : n = 51 + 36 * ((n - 51) / 36) := by omega
    exact he.symm ▸ count51 ((n - 51) / 36)
  by_cases r27 : n % 36 = 27
  · have he : n = 27 + 36 * ((n - 27) / 36) := by omega
    exact he.symm ▸ count27 ((n - 27) / 36)
  by_cases r16 : n % 36 = 4 ∨ n % 36 = 16 ∨ n % 36 = 28
  · have he : n = 16 + 12 * ((n - 16) / 12) := by omega
    exact he.symm ▸ count16 ((n - 16) / 12)
  by_cases r41 : n % 36 = 5
  · have he : n = 41 + 36 * ((n - 41) / 36) := by omega
    exact he.symm ▸ count41 ((n - 41) / 36)
  by_cases r17 : n % 36 = 17
  · have he : n = 17 + 36 * ((n - 17) / 36) := by omega
    exact he.symm ▸ count17 ((n - 17) / 36)
  by_cases r29 : n % 36 = 29
  · have he : n = 29 + 36 * ((n - 29) / 36) := by omega
    exact he.symm ▸ count29 ((n - 29) / 36)
  by_cases r18 : n % 36 = 6 ∨ n % 36 = 18 ∨ n % 36 = 30
  · have he : n = 18 + 12 * ((n - 18) / 12) := by omega
    exact he.symm ▸ count18 ((n - 18) / 12)
  by_cases r79 : n % 36 = 7
  · have he : n = 79 + 36 * ((n - 79) / 36) := by omega
    exact he.symm ▸ count79 ((n - 79) / 36)
  by_cases r19 : n % 36 = 19
  · have he : n = 19 + 36 * ((n - 19) / 36) := by omega
    exact he.symm ▸ count19 ((n - 19) / 36)
  by_cases r31 : n % 36 = 31
  · have he : n = 31 + 36 * ((n - 31) / 36) := by omega
    exact he.symm ▸ count31 ((n - 31) / 36)
  by_cases r20 : n % 36 = 8 ∨ n % 36 = 20 ∨ n % 36 = 32
  · have he : n = 20 + 12 * ((n - 20) / 12) := by omega
    exact he.symm ▸ count20 ((n - 20) / 12)
  by_cases r9 : n % 36 = 9 ∨ n % 36 = 21 ∨ n % 36 = 33
  · have he : n = 9 + 12 * ((n - 9) / 12) := by omega
    exact he.symm ▸ count9 ((n - 9) / 12)
  by_cases r10 : n % 36 = 10 ∨ n % 36 = 22 ∨ n % 36 = 34
  · have he : n = 10 + 12 * ((n - 10) / 12) := by omega
    exact he.symm ▸ count10 ((n - 10) / 12)
  by_cases r11 : n % 36 = 11 ∨ n % 36 = 23 ∨ n % 36 = 35
  · have he : n = 11 + 12 * ((n - 11) / 12) := by omega
    exact he.symm ▸ count11 ((n - 11) / 12)
  omega

end LongOddCircuits

open LongOddCircuits in
theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H1_R3.H2 := by
  intro ks hn hodd
  apply (hasCycleGDL_iff_hasGDL ks).mp
  exact lengthen_odds5 (ks_free := []) hodd (all_counts ks.length hn)
