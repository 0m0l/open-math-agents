import OMAStatements.S_mo_402020
import Mathlib

open CategoryTheory in
theorem Hstep {R : Type*} [Ring R] (Y : OMA.S_mo_402020.Ch R) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    OMA.S_mo_402020.step Y h1 ≫ OMA.S_mo_402020.step Y h2 = OMA.S_mo_402020.step Y (h1.trans h2) := by
  simp only [OMA.S_mo_402020.step, ← Functor.map_comp]
  rfl

open CategoryTheory in
theorem Hrefl {R : Type*} [Ring R] (Y : OMA.S_mo_402020.Ch R) {i : ℕ} (h : i ≤ i) :
    OMA.S_mo_402020.step Y h = 𝟙 _ := by
  rw [OMA.S_mo_402020.step, show homOfLE h = 𝟙 i from rfl, Y.map_id]

open CategoryTheory in
theorem Hiff {R : Type*} [Ring R] {Y : OMA.S_mo_402020.Ch R} {A : ModuleCat R}
    (p q : OMA.S_mo_402020.Stage A Y) :
    (Quot.mk (@OMA.S_mo_402020.Later R _ A Y) p : OMA.S_mo_402020.Val Y A) = Quot.mk _ q ↔
      OMA.S_mo_402020.Later p q := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨x.1, le_rfl, le_rfl, rfl⟩
    | symm x y _ ih =>
      obtain ⟨k, h1, h2, e⟩ := ih
      exact ⟨k, h2, h1, e.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨k1, h1, g1, e1⟩ := ih1
      obtain ⟨k2, h2, g2, e2⟩ := ih2
      refine ⟨max k1 k2, h1.trans (le_max_left _ _), g2.trans (le_max_right _ _), ?_⟩
      rw [← Hstep Y h1 (le_max_left k1 k2), ← Category.assoc, e1, Category.assoc, Hstep,
        ← Hstep Y h2 (le_max_right k1 k2), ← Category.assoc, e2, Category.assoc, Hstep]
  · intro h
    exact Quot.sound h

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_402020.main := by
  intro R _ X Y
  refine ⟨fun a b => ?_, fun t => ?_⟩
  · unfold OMA.S_mo_402020.Agree OMA.S_mo_402020.value
    rw [funext_iff]
    exact forall_congr' fun i => (Hiff _ _).symm
  · constructor
    · rintro ⟨a, rfl⟩ i j h
      show Quot.mk _ (⟨a.s j, OMA.S_mo_402020.step X h ≫ a.f j⟩ : OMA.S_mo_402020.Stage (X.obj i) Y) =
        Quot.mk _ (⟨a.s i, a.f i⟩ : OMA.S_mo_402020.Stage (X.obj i) Y)
      rw [Hiff]
      refine ⟨a.s j, le_rfl, a.s.monotone h, ?_⟩
      rw [Hrefl, Category.comp_id, a.comm h]
    · intro ht
      have hnext : ∀ i (p : OMA.S_mo_402020.Stage (X.obj i) Y), Quot.mk _ p = t i →
          ∃ q : OMA.S_mo_402020.Stage (X.obj (i + 1)) Y, Quot.mk _ q = t (i + 1) ∧
            ∃ hpq : p.1 ≤ q.1, OMA.S_mo_402020.step X (Nat.le_succ i) ≫ q.2 =
              p.2 ≫ OMA.S_mo_402020.step Y hpq := by
        intro i p hp
        obtain ⟨q0, hq0⟩ := Quot.exists_rep (t (i + 1))
        have hc := ht (Nat.le_succ i)
        rw [← hq0, ← hp] at hc
        change Quot.mk _ (⟨q0.1, OMA.S_mo_402020.step X (Nat.le_succ i) ≫ q0.2⟩ :
          OMA.S_mo_402020.Stage (X.obj i) Y) = Quot.mk _ p at hc
        obtain ⟨k, h1, h2, e⟩ := (Hiff _ _).mp hc
        refine ⟨⟨k, q0.2 ≫ OMA.S_mo_402020.step Y h1⟩, ?_, h2, ?_⟩
        · rw [← hq0, Hiff]
          exact ⟨k, le_rfl, h1, by rw [Hrefl, Category.comp_id]⟩
        · rw [← Category.assoc]; exact e
      let F : (i : ℕ) → {p : OMA.S_mo_402020.Stage (X.obj i) Y // Quot.mk _ p = t i} :=
        fun i => Nat.rec (motive := fun i => {p : OMA.S_mo_402020.Stage (X.obj i) Y // Quot.mk _ p = t i})
          ⟨Quot.out (t 0), Quot.out_eq _⟩
          (fun i P => ⟨Classical.choose (hnext i P.1 P.2), (Classical.choose_spec (hnext i P.1 P.2)).1⟩) i
      have hF : ∀ i, ∃ h : (F i).1.1 ≤ (F (i + 1)).1.1,
          OMA.S_mo_402020.step X (Nat.le_succ i) ≫ (F (i + 1)).1.2 =
            (F i).1.2 ≫ OMA.S_mo_402020.step Y h :=
        fun i => (Classical.choose_spec (hnext i (F i).1 (F i).2)).2
      have hmono : Monotone (fun i => (F i).1.1) := monotone_nat_of_le_succ fun i => (hF i).1
      have hcomm : ∀ i j (h : i ≤ j), OMA.S_mo_402020.step X h ≫ (F j).1.2 =
          (F i).1.2 ≫ OMA.S_mo_402020.step Y (hmono h) := by
        intro i j h
        induction j, h using Nat.le_induction with
        | base => rw [Hrefl, Hrefl, Category.id_comp, Category.comp_id]
        | succ j hij ih =>
          obtain ⟨h1, e1⟩ := hF j
          rw [← Hstep X hij (Nat.le_succ j), Category.assoc, e1, ← Category.assoc, ih,
            Category.assoc, Hstep]
      refine ⟨⟨⟨fun i => (F i).1.1, hmono⟩, fun i => (F i).1.2, @fun i j h => hcomm i j h⟩, ?_⟩
      funext i
      exact (F i).2
