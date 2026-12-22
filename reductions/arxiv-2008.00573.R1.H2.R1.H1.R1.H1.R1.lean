import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H1_R1

/-!
# Core case, repaired: the cycle-reglue surgery on move 0 or on move 2

Parent step: arxiv-2008.00573.R1.H2.R1.H1.R1, H1. An orientable flag map with n + m at most e (so not the
sphere) has no edge with the same face on both sides, no vertex meeting a face at two corners of equal colour,
and no two edges between the same two faces through equal-colour flags. We must find a nonorientable map with
the same vertex and face degrees.

This file proves that it is enough to find mirror cycle data in the old map, on move 0 or on move 2.
For move 0 (p = 0, q = 2): a set Y of equal-colour flags (at most one per face) forming dual cycles (the face
across each y holds the next flag of Y), with an involution rho of Y that reverses the cycles, such that cutting
the edges of Y keeps the flag graph connected, and such that matched arcs have equal size. Then the move-0 links
at the edges of Y are re-glued through rho:

* moves 1 and 2 are unchanged, so the vertices are literally the same;
* a new link joins two flags of one colour, so the new map is not orientable (the cut keeps it connected);
* each face on the cycle is cut into two arcs, and the new faces are left arcs glued to right arcs; the
  equal-arc condition makes the new face sizes a permutation of the old ones (an explicit relabelling of faces).

For move 2 (p = 2, q = 0) the same is done with the roles of vertices and faces exchanged: Y runs along cycles
of the graph itself, the move-2 links are re-glued, every face is kept and the vertex degrees are permuted.
It is obtained from the move-0 case applied to the map with moves 0 and 2 swapped.

H1 is the existence of this data on the torus (n + m = e), H2 on higher genus (n + m < e).
Why both moves: with move 0 alone the torus statement is false (a checked torus with 14 edges, 6 vertices and
8 faces, four of them of size 2, has no move-0 data), while on computer tests every torus core map had data on
one of the two moves.

Source of the problem: arXiv 2008.00573. Proof written by Claude Code (AI), checked by Lean.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2008_00573 OMA.R_arxiv_2008_00573_R1_H2_R1 OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1

/-- Torus core maps (n + m = e) carry mirror cycle data on move 0 (dual cycles, p = 0) or on move 2 (cycles of the graph itself, p = 2): a non-separating set of cycles with a reversing involution and equal matched arcs. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
  ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
  (∀ i, 0 < d i) → (∀ j, 0 < t j) →
  (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m = e →
  ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
  (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
  (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
  ¬ SameOrbit M.move {0, 1} a b) →
  (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
  ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
  ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
  (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
  (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
  (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
  SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
  let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
  let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
  (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
  ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
  {a | R y a}.ncard = {a | R y' a}.ncard

/-- Core maps of higher genus (n + m < e) carry the same mirror cycle data on move 0 or on move 2. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
  ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
  (∀ i, 0 < d i) → (∀ j, 0 < t j) →
  (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e →
  ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
  (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
  (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
  ¬ SameOrbit M.move {0, 1} a b) →
  (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
  ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
  ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
  (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
  (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
  (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
  (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
  SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
  let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
  let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
  (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
  ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
  {a | R y a}.ncard = {a | R y' a}.ncard

theorem reglue {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (X : Flag e → Prop) (φ : Flag e → Flag e)
    (hX2 : ∀ a, X a → X (M.move 2 a)) (hX0 : ∀ a, X a → ¬ X (M.move 0 a))
    (hφX : ∀ a, X a → X (φ a)) (hφφ : ∀ a, X a → φ (φ a) = a)
    (hφ2 : ∀ a, X a → φ (M.move 2 a) = M.move 2 (φ a))
    (hφs : ∀ a, X a → s (φ a) ≠ s a)
    (x0 : Flag e) (hx0 : X x0)
    (hcut : ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
        ¬ (i = 0 ∧ (X c ∨ X (M.move 0 c)))) a b) :
    ∃ M' : FlagMap e, (∀ i a, i ≠ 0 → M'.move i a = M.move i a) ∧
      (∀ a, X a → M'.move 0 a = M.move 0 (φ a)) ∧
      (∀ a, ¬ X a → X (M.move 0 a) → M'.move 0 a = φ (M.move 0 a)) ∧
      (∀ a, ¬ X a → ¬ X (M.move 0 a) → M'.move 0 a = M.move 0 a) ∧
      ¬ IsOrientable M' := by
  classical
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  have comm : ∀ a, M.move 0 (M.move 2 a) = M.move 2 (M.move 0 a) := M.commute
  have X2' : ∀ a, X (M.move 2 a) → X a := fun a h => by
    have := hX2 _ h
    rwa [inv] at this
  obtain ⟨mv, hA, hB, hC, hne⟩ : ∃ mv : Fin 3 → Flag e → Flag e,
      (∀ a, X a → mv 0 a = M.move 0 (φ a)) ∧
      (∀ a, ¬ X a → X (M.move 0 a) → mv 0 a = φ (M.move 0 a)) ∧
      (∀ a, ¬ X a → ¬ X (M.move 0 a) → mv 0 a = M.move 0 a) ∧
      (∀ i a, i ≠ 0 → mv i a = M.move i a) :=
    ⟨fun i a => if i = 0 then (if X a then M.move 0 (φ a) else
        if X (M.move 0 a) then φ (M.move 0 a) else M.move 0 a) else M.move i a,
      fun a ha => by simp [ha], fun a ha hb => by simp [ha, hb],
      fun a ha hb => by simp [ha, hb], fun i a hi => by simp [hi]⟩
  have h2 : ∀ a, mv 2 a = M.move 2 a := fun a => hne 2 a (by decide)
  have hinv' : ∀ i, Function.Involutive (mv i) := by
    intro i a
    by_cases hi : i = 0
    · subst hi
      by_cases ha : X a
      · have h1 : ¬ X (M.move 0 (φ a)) := hX0 _ (hφX a ha)
        have h2' : X (M.move 0 (M.move 0 (φ a))) := by rw [inv]; exact hφX a ha
        rw [hA a ha, hB _ h1 h2', inv, hφφ a ha]
      · by_cases hb : X (M.move 0 a)
        · rw [hB a ha hb, hA _ (hφX _ hb), hφφ _ hb, inv]
        · rw [hC a ha hb, hC _ hb (by rwa [inv]), inv]
    · rw [hne i a hi, hne i _ hi, inv]
  have hnfp' : ∀ i a, mv i a ≠ a := by
    intro i a
    by_cases hi : i = 0
    · subst hi
      by_cases ha : X a
      · rw [hA a ha]
        intro h
        have := hX0 _ (hφX a ha)
        rw [h] at this
        exact this ha
      · by_cases hb : X (M.move 0 a)
        · rw [hB a ha hb]
          intro h
          have := hφX _ hb
          rw [h] at this
          exact ha this
        · rw [hC a ha hb]; exact M.noFixedPoint 0 a
    · rw [hne i a hi]; exact M.noFixedPoint i a
  have hcomm' : ∀ a, mv 0 (mv 2 a) = mv 2 (mv 0 a) := by
    intro a
    rw [h2, h2]
    by_cases ha : X a
    · rw [hA _ (hX2 a ha), hA a ha, hφ2 a ha, comm]
    · have ha2 : ¬ X (M.move 2 a) := fun h => ha (X2' a h)
      by_cases hb : X (M.move 0 a)
      · have hb2 : X (M.move 0 (M.move 2 a)) := by rw [comm]; exact hX2 _ hb
        rw [hB _ ha2 hb2, hB a ha hb, comm, hφ2 _ hb]
      · have hb2 : ¬ X (M.move 0 (M.move 2 a)) := by
          rw [comm]; exact fun h => hb (X2' _ h)
        rw [hC _ ha2 hb2, hC a ha hb, comm]
  have hfour' : ∀ a, mv 0 (mv 2 a) ≠ a := by
    intro a
    rw [h2]
    by_cases ha : X a
    · rw [hA _ (hX2 a ha)]
      intro h
      have := hX0 _ (hφX _ (hX2 a ha))
      rw [h] at this
      exact this ha
    · have ha2 : ¬ X (M.move 2 a) := fun h => ha (X2' a h)
      by_cases hb : X (M.move 0 a)
      · have hb2 : X (M.move 0 (M.move 2 a)) := by rw [comm]; exact hX2 _ hb
        rw [hB _ ha2 hb2]
        intro h
        have := hφX _ hb2
        rw [h] at this
        exact ha this
      · have hb2 : ¬ X (M.move 0 (M.move 2 a)) := by
          rw [comm]; exact fun h => hb (X2' _ h)
        rw [hC _ ha2 hb2]; exact M.edgeOrbitSizeFour a
  have hagree : ∀ i c, ¬ (i = 0 ∧ (X c ∨ X (M.move 0 c))) → mv i c = M.move i c := by
    intro i c h
    by_cases hi : i = 0
    · subst hi
      exact hC c (fun hc => h ⟨rfl, Or.inl hc⟩) (fun hc => h ⟨rfl, Or.inr hc⟩)
    · exact hne i c hi
  have hconn' : ∀ a b, SameOrbit mv Finset.univ a b := by
    intro a b
    refine rtg_lift (fun c d hcd => ?_) (hcut a b)
    obtain ⟨i, rfl, hi⟩ := hcd
    exact Relation.ReflTransGen.single ⟨i, Finset.mem_univ _, hagree i c hi⟩
  let M' : FlagMap e := ⟨mv, hinv', hnfp', hcomm', hfour', hconn'⟩
  refine ⟨M', hne, hA, hB, hC, ?_⟩
  exact not_orientable_of_cut M M' s hs (fun i c => i = 0 ∧ (X c ∨ X (M.move 0 c))) hagree
    (hcut x0 (M.move 0 (φ x0))) 0 (hA x0 hx0) (bool_aux1 _ _ _ (hφs x0 hx0) (hs 0 _)).symm

/-- Degrees after a move-0 reglue. Faces are relabelled by an involution pi of the face labels on the
flags where P holds. All hypotheses are about the old map M only. -/
theorem reglue_degrees {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hM : HasDegrees M d t) (face : Flag e → Fin m)
    (hface : ∀ a b, face a = face b ↔ SameOrbit M.move {0, 1} a b)
    (hfc : ∀ j, {a | face a = j}.ncard = 2 * t j)
    (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (X : Flag e → Prop) (φ : Flag e → Flag e)
    (hX2 : ∀ a, X a → X (M.move 2 a)) (hX0 : ∀ a, X a → ¬ X (M.move 0 a))
    (hφX : ∀ a, X a → X (φ a)) (hφφ : ∀ a, X a → φ (φ a) = a)
    (hφ2 : ∀ a, X a → φ (M.move 2 a) = M.move 2 (φ a))
    (hφs : ∀ a, X a → s (φ a) ≠ s a)
    (x0 : Flag e) (hx0 : X x0)
    (hcut : ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
        ¬ (i = 0 ∧ (X c ∨ X (M.move 0 c)))) a b)
    (P : Flag e → Bool) (π : Fin m → Fin m) (hπ : ∀ j, π (π j) = j)
    (hP1 : ∀ c, P (M.move 1 c) = P c)
    (hP0 : ∀ c, ¬ X c → ¬ X (M.move 0 c) → P (M.move 0 c) = P c)
    (hlink : ∀ x, X x → (if P (M.move 0 (φ x)) then π (face (M.move 0 (φ x)))
        else face (M.move 0 (φ x))) = (if P x then π (face x) else face x))
    (hjoin : ∀ a b, face a = face b → P a = P b → Relation.ReflTransGen (fun c d =>
        M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) a b)
    (hcross : ∀ a b, P a = true → P b = false → π (face a) = face b → ∃ x, X x ∧
        ((face x = face a ∧ P x = true ∧ face (M.move 0 (φ x)) = face b ∧
            P (M.move 0 (φ x)) = false) ∨
          (face x = face b ∧ P x = false ∧ face (M.move 0 (φ x)) = face a ∧
            P (M.move 0 (φ x)) = true)))
    (hcard : ∀ j, {a | face a = j ∧ P a = true}.ncard = {a | face a = π j ∧ P a = true}.ncard) :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  classical
  obtain ⟨M', hne, hA, hB, hC, hno⟩ :=
    reglue M s hs X φ hX2 hX0 hφX hφφ hφ2 hφs x0 hx0 hcut
  obtain ⟨vertex, -, hv, -, hvc, -⟩ := hM
  obtain ⟨f', hf'⟩ : ∃ f' : Flag e → Fin m, ∀ a, f' a = if P a then π (face a) else face a :=
    ⟨_, fun _ => rfl⟩
  have fstep : ∀ c d, SameOrbit M.move {0, 1} c d → P c = P d → f' c = f' d := by
    intro c d h hp
    rw [hf', hf', hp, (hface c d).2 h]
  have cutlift : ∀ a b, Relation.ReflTransGen (fun c d =>
      M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) a b →
      SameOrbit M'.move {0, 1} a b := by
    intro a b h
    refine rtg_lift (fun c d hcd => ?_) h
    rcases hcd with h1 | ⟨h0, hc, hc0⟩
    · exact Relation.ReflTransGen.single ⟨1, by decide, by rw [hne 1 c (by decide), h1]⟩
    · exact Relation.ReflTransGen.single ⟨0, by decide, by rw [hC c hc hc0, h0]⟩
  have cross : ∀ a b, P a = true → P b = false → π (face a) = face b →
      SameOrbit M'.move {0, 1} a b := by
    intro a b ha hb hab
    obtain ⟨x, hx, h⟩ := hcross a b ha hb hab
    have hl : M'.move 0 x = M.move 0 (φ x) := hA x hx
    rcases h with ⟨f1, p1, f2, p2⟩ | ⟨f1, p1, f2, p2⟩
    · refine Relation.ReflTransGen.trans (cutlift _ _ (hjoin a x f1.symm (by rw [ha, p1]))) ?_
      refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨0, by decide, hl⟩) ?_
      exact cutlift _ _ (hjoin _ b f2 (by rw [p2, hb]))
    · refine Relation.ReflTransGen.trans
        (cutlift _ _ (hjoin a _ f2.symm (by rw [ha, p2]))) ?_
      have hl' : M'.move 0 (M.move 0 (φ x)) = x := by rw [← hl]; exact M'.involutive 0 x
      refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨0, by decide, hl'⟩) ?_
      exact cutlift _ _ (hjoin x b f1 (by rw [p1, hb]))
  refine ⟨M', ⟨vertex, f', ?_, ?_, hvc, ?_⟩, hno⟩
  · intro a b
    have hrel : (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), M'.move i a = b) =
        (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), M.move i a = b) := by
      funext a b
      apply propext
      constructor
      · rintro ⟨i, hi, h⟩
        refine ⟨i, hi, ?_⟩
        rwa [← hne i a ?_]
        rintro rfl
        exact absurd hi (by decide)
      · rintro ⟨i, hi, h⟩
        refine ⟨i, hi, ?_⟩
        rwa [hne i a ?_]
        rintro rfl
        exact absurd hi (by decide)
    rw [hv a b]
    show Relation.ReflTransGen (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), M.move i a = b) a b ↔
      Relation.ReflTransGen (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), M'.move i a = b) a b
    rw [hrel]
  · intro a b
    constructor
    · intro h
      cases ha : P a <;> cases hb : P b
      · rw [hf', hf', ha, hb] at h
        exact cutlift _ _ (hjoin a b (by simpa using h) (by rw [ha, hb]))
      · rw [hf', hf', ha, hb] at h
        exact sameOrbit_symm M'.move M'.involutive _ (cross b a hb ha (by simpa using h.symm))
      · rw [hf', hf', ha, hb] at h
        exact cross a b ha hb (by simpa using h)
      · rw [hf', hf', ha, hb] at h
        have h' : face a = face b := by
          have := congrArg π (by simpa using h : π (face a) = π (face b))
          rwa [hπ, hπ] at this
        exact cutlift _ _ (hjoin a b h' (by rw [ha, hb]))
    · intro h
      have key := rtg_invariant (fun z => f' a = f' z) (fun c d hcd => ?_) h
      · exact key.1 rfl
      obtain ⟨i, hi, rfl⟩ := hcd
      suffices hcd : f' c = f' (M'.move i c) by rw [hcd]
      have hi' : i = 0 ∨ i = 1 := by simpa using hi
      rcases hi' with rfl | rfl
      · by_cases hc : X c
        · rw [hA c hc, hf', hf']; exact (hlink c hc).symm
        · by_cases hc0 : X (M.move 0 c)
          · rw [hB c hc hc0]
            have e1 : M.move 0 (φ (φ (M.move 0 c))) = c := by
              rw [hφφ _ hc0]; exact M.involutive 0 c
            have := hlink _ (hφX _ hc0)
            rw [e1, ← hf', ← hf'] at this
            exact this
          · rw [hC c hc hc0]
            exact fstep _ _ (sameOrbit_single M.move (by decide) rfl) (hP0 c hc hc0).symm
      · rw [hne 1 c (by decide)]
        exact fstep _ _ (sameOrbit_single M.move (by decide) rfl) (hP1 c).symm
  · intro j
    rw [← hfc j]
    have e1 : {a | f' a = j} = {a | face a = j ∧ P a = false} ∪ {a | face a = π j ∧ P a = true} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_union, hf']
      cases ha : P a
      · simp
      · simp only [if_true, Bool.true_eq_false, and_false, and_true, false_or]
        constructor
        · rintro rfl; exact (hπ _).symm
        · rintro h; rw [h, hπ]
    have e2 : {a | face a = j} = {a | face a = j ∧ P a = false} ∪ {a | face a = j ∧ P a = true} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      cases P a <;> simp
    have dj : ∀ k l, Disjoint {a | face a = k ∧ P a = false} {a | face a = l ∧ P a = true} := by
      intro k l
      rw [Set.disjoint_left]
      rintro a ⟨-, h1⟩ ⟨-, h2⟩
      rw [h1] at h2
      exact Bool.false_ne_true h2
    rw [e1, e2, Set.ncard_union_eq (dj _ _) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (dj _ _) (Set.toFinite _) (Set.toFinite _), hcard j]

theorem cut_symm {e : ℕ} (M : FlagMap e) (X : Flag e → Prop) {a b : Flag e}
    (h : Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) a b) :
    Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) b a := by
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hcd with h1 | ⟨h0, h1, h2⟩
    · exact Or.inl (by rw [← h1, inv])
    · refine Or.inr ⟨by rw [← h0, inv], ?_, ?_⟩
      · rw [← h0]; exact h2
      · rw [← h0, inv]; exact h1

theorem cut_orbit {e : ℕ} (M : FlagMap e) (X : Flag e → Prop) {a b : Flag e}
    (h : Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) a b) :
    SameOrbit M.move {0, 1} a b := by
  refine rtg_lift (fun c d hcd => ?_) h
  rcases hcd with h1 | ⟨h0, -, -⟩
  · exact Relation.ReflTransGen.single ⟨1, by decide, h1⟩
  · exact Relation.ReflTransGen.single ⟨0, by decide, h0⟩

/-- One side of a face with two cut links at y and z (same colour): the cut component of y reaches
move0 z, and does not reach move0 y or z. -/
theorem arc_side {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (X : Flag e → Prop) (y z : Flag e) (hyz : y ≠ z) (hcol : s y = s z)
    (horb : SameOrbit M.move {0, 1} y z)
    (hK : ∀ c, SameOrbit M.move {0, 1} y c →
      ((X c ∨ X (M.move 0 c)) ↔ (c = y ∨ c = M.move 0 y ∨ c = z ∨ c = M.move 0 z))) :
    Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y (M.move 0 z) ∧
    ¬ Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y (M.move 0 y) ∧
    ¬ Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y z := by
  classical
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  obtain ⟨g, hg⟩ : ∃ g : Flag e → Flag e, ∀ c, g c = M.move 0 (M.move 1 c) := ⟨_, fun _ => rfl⟩
  have ginj : Function.Injective g := by
    intro a b h
    rw [hg, hg] at h
    have := congrArg (fun c => M.move 1 (M.move 0 c)) h
    simpa only [inv] using this
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Flag e, ∀ n, w n = g^[n] y := ⟨_, fun _ => rfl⟩
  have w0 : w 0 = y := by rw [hw]; rfl
  have wsucc : ∀ n, w (n + 1) = M.move 0 (M.move 1 (w n)) := by
    intro n; rw [hw, hw, Function.iterate_succ_apply', hg]
  have wcol : ∀ n, s (w n) = s y := by
    intro n
    induction n with
    | zero => rw [w0]
    | succ n ih => rw [wsucc, ← ih]; exact bool_aux1 _ _ _ (hs 1 _) (hs 0 _)
  have worb : ∀ n, SameOrbit M.move {0, 1} y (w n) := by
    intro n
    induction n with
    | zero => rw [w0]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [wsucc]
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail ih ⟨1, by decide, rfl⟩)
        ⟨0, by decide, rfl⟩
  have m1orb : ∀ n, SameOrbit M.move {0, 1} y (M.move 1 (w n)) := fun n =>
    Relation.ReflTransGen.tail (worb n) ⟨1, by decide, rfl⟩
  have m1col : ∀ n, s (M.move 1 (w n)) ≠ s y := fun n => by rw [← wcol n]; exact hs 1 _
  have hz0 : SameOrbit M.move {0, 1} y (M.move 0 z) :=
    Relation.ReflTransGen.tail horb ⟨0, by decide, rfl⟩
  have hy0 : SameOrbit M.move {0, 1} y (M.move 0 y) :=
    Relation.ReflTransGen.single ⟨0, by decide, rfl⟩
  obtain ⟨N, hN1, hN⟩ : ∃ N, 1 ≤ N ∧ w N = y := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite w
    rw [hw, hw] at h
    rcases lt_or_gt_of_ne hab with h1 | h1
    · refine ⟨b - a, by omega, ?_⟩
      rw [hw]
      apply ginj.iterate a
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
      exact h.symm
    · refine ⟨a - b, by omega, ?_⟩
      rw [hw]
      apply ginj.iterate b
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]
      exact h
  have hstop : ∃ n, X (M.move 1 (w n)) ∨ X (M.move 0 (M.move 1 (w n))) := by
    refine ⟨N - 1, ?_⟩
    have e1 : M.move 1 (w (N - 1)) = M.move 0 y := by
      have h2 := wsucc (N - 1)
      rw [show N - 1 + 1 = N by omega, hN] at h2
      rw [h2, inv]
    rw [e1]
    exact (hK _ hy0).2 (Or.inr (Or.inl rfl))
  obtain ⟨q, hq, hmin⟩ : ∃ q, (X (M.move 1 (w q)) ∨ X (M.move 0 (M.move 1 (w q)))) ∧
      ∀ n < q, ¬ (X (M.move 1 (w n)) ∨ X (M.move 0 (M.move 1 (w n)))) :=
    ⟨Nat.find hstop, Nat.find_spec hstop, fun n hn => Nat.find_min hstop hn⟩
  have hq2 : M.move 1 (w q) = M.move 0 y ∨ M.move 1 (w q) = M.move 0 z := by
    rcases (hK _ (m1orb q)).1 hq with h | h | h | h
    · exact absurd (congrArg s h) (m1col q)
    · exact Or.inl h
    · exact absurd (congrArg s h) (by rw [← hcol]; exact m1col q)
    · exact Or.inr h
  have fwd : ∀ n, n ≤ q → Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
      (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y (M.move 1 (w n)) := by
    intro n
    induction n with
    | zero => intro _; rw [w0]; exact Relation.ReflTransGen.single (Or.inl rfl)
    | succ n ih =>
      intro hn
      have hk := hmin n (by omega)
      have h2 := Relation.ReflTransGen.tail (ih (by omega))
        (Or.inr ⟨rfl, fun h => hk (Or.inl h), fun h => hk (Or.inr h)⟩ :
          M.move 1 (M.move 1 (w n)) = M.move 0 (M.move 1 (w n)) ∨
          (M.move 0 (M.move 1 (w n)) = M.move 0 (M.move 1 (w n)) ∧ ¬ X (M.move 1 (w n)) ∧
            ¬ X (M.move 0 (M.move 1 (w n)))))
      rw [← wsucc] at h2
      exact Relation.ReflTransGen.tail h2 (Or.inl rfl)
  have upper : ∀ a, Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
      (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y a →
      ∃ n, n ≤ q ∧ (a = w n ∨ a = M.move 1 (w n)) := by
    intro a h
    induction h with
    | refl => exact ⟨0, Nat.zero_le _, Or.inl w0.symm⟩
    | @tail c d _ hcd ih =>
      obtain ⟨n, hn, hc⟩ := ih
      rcases hcd with h1 | ⟨h0, hx1, hx2⟩
      · rcases hc with rfl | rfl
        · exact ⟨n, hn, Or.inr h1.symm⟩
        · exact ⟨n, hn, Or.inl (by rw [← h1, inv])⟩
      · rcases hc with rfl | rfl
        · cases n with
          | zero =>
            exfalso
            have hk := (hK (w 0) (by rw [w0]; exact Relation.ReflTransGen.refl)).2 (Or.inl w0)
            exact hk.elim hx1 hx2
          | succ k => exact ⟨k, by omega, Or.inr (by rw [← h0, wsucc, inv])⟩
        · rcases Nat.lt_or_ge n q with hlt | hge
          · exact ⟨n + 1, by omega, Or.inl (by rw [← h0, wsucc])⟩
          · have hnq : n = q := by omega
            subst hnq
            exact absurd hq (fun h => h.elim hx1 hx2)
  have hq3 : M.move 1 (w q) = M.move 0 z := by
    rcases hq2 with h | h
    · exfalso
      have closed : ∀ a, SameOrbit M.move {0, 1} y a →
          ∃ n, n ≤ q ∧ (a = w n ∨ a = M.move 1 (w n)) := by
        intro a ha
        induction ha with
        | refl => exact ⟨0, Nat.zero_le _, Or.inl w0.symm⟩
        | @tail c d _ hcd ih =>
          obtain ⟨n, hn, hc⟩ := ih
          obtain ⟨i, hi, rfl⟩ := hcd
          have hi' : i = 0 ∨ i = 1 := by
            rcases Finset.mem_insert.1 hi with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Finset.mem_singleton.1 h')
          rcases hi' with rfl | rfl
          · rcases hc with rfl | rfl
            · cases n with
              | zero => exact ⟨q, le_rfl, Or.inr (by rw [h, w0])⟩
              | succ k => exact ⟨k, by omega, Or.inr (by rw [wsucc, inv])⟩
            · rcases Nat.lt_or_ge n q with hlt | hge
              · exact ⟨n + 1, by omega, Or.inl (by rw [wsucc])⟩
              · have hnq : n = q := by omega
                subst hnq
                exact ⟨0, Nat.zero_le _, Or.inl (by rw [h, inv, w0])⟩
          · rcases hc with rfl | rfl
            · exact ⟨n, hn, Or.inr rfl⟩
            · exact ⟨n, hn, Or.inl (by rw [inv])⟩
      obtain ⟨n, hn, hc⟩ := closed _ hz0
      rcases hc with hc | hc
      · have h3 := congrArg s hc
        rw [wcol, hcol] at h3
        exact hs 0 z h3
      · have hk : X (M.move 1 (w n)) ∨ X (M.move 0 (M.move 1 (w n))) := by
          rw [← hc]; exact (hK _ hz0).2 (Or.inr (Or.inr (Or.inr rfl)))
        have hnq : n = q := by
          by_contra hne
          exact hmin n (by omega) hk
        subst hnq
        rw [h] at hc
        apply hyz
        have h4 := congrArg (M.move 0) hc
        rw [inv, inv] at h4
        exact h4.symm
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hq3]; exact fwd q le_rfl
  · intro hr
    obtain ⟨n, hn, hc⟩ := upper _ hr
    rcases hc with hc | hc
    · have h3 := congrArg s hc
      rw [wcol] at h3
      exact hs 0 y h3
    · have hk : X (M.move 1 (w n)) ∨ X (M.move 0 (M.move 1 (w n))) := by
        rw [← hc]; exact (hK _ hy0).2 (Or.inr (Or.inl rfl))
      have hnq : n = q := by
        by_contra hne
        exact hmin n (by omega) hk
      subst hnq
      rw [hq3] at hc
      apply hyz
      have h4 := congrArg (M.move 0) hc
      rw [inv, inv] at h4
      exact h4
  · intro hr
    obtain ⟨n, hn, hc⟩ := upper _ hr
    rcases hc with hc | hc
    · cases n with
      | zero => exact hyz (by rw [hc, w0])
      | succ k =>
        have e1 : M.move 1 (w k) = M.move 0 z := by rw [hc, wsucc, inv]
        have hk : X (M.move 1 (w k)) ∨ X (M.move 0 (M.move 1 (w k))) := by
          rw [e1]; exact (hK _ hz0).2 (Or.inr (Or.inr (Or.inr rfl)))
        exact hmin k (by omega) hk
    · have h3 := congrArg s hc
      rw [← hcol] at h3
      exact m1col n h3.symm

/-- A face with two cut links at y and z (same colour) is exactly two arcs: the cut component of y
holds move0 z but not move0 y nor z; the cut component of z holds move0 y; every flag of the face is
in one of them. -/
theorem two_arcs {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (X : Flag e → Prop) (y z : Flag e) (hyz : y ≠ z) (hcol : s y = s z)
    (horb : SameOrbit M.move {0, 1} y z)
    (hK : ∀ c, SameOrbit M.move {0, 1} y c →
      ((X c ∨ X (M.move 0 c)) ↔ (c = y ∨ c = M.move 0 y ∨ c = z ∨ c = M.move 0 z))) :
    Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y (M.move 0 z) ∧
    ¬ Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y (M.move 0 y) ∧
    ¬ Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y z ∧
    Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) z (M.move 0 y) ∧
    (∀ a, SameOrbit M.move {0, 1} y a →
      Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y a ∨
      Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
        (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) z a) := by
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  obtain ⟨h1, h2, h3⟩ := arc_side M s hs X y z hyz hcol horb hK
  have horb' : SameOrbit M.move {0, 1} z y := sameOrbit_symm M.move M.involutive _ horb
  have hK' : ∀ c, SameOrbit M.move {0, 1} z c →
      ((X c ∨ X (M.move 0 c)) ↔ (c = z ∨ c = M.move 0 z ∨ c = y ∨ c = M.move 0 y)) := by
    intro c hc
    rw [hK c (Relation.ReflTransGen.trans horb hc)]
    tauto
  obtain ⟨h4, -, -⟩ := arc_side M s hs X z y (Ne.symm hyz) hcol.symm horb' hK'
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro a ha
  induction ha with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail c d hyc hcd ih =>
    obtain ⟨i, hi, rfl⟩ := hcd
    have hi' : i = 0 ∨ i = 1 := by
      rcases Finset.mem_insert.1 hi with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Finset.mem_singleton.1 h')
    rcases hi' with rfl | rfl
    · by_cases hk : X c ∨ X (M.move 0 c)
      · rcases (hK c hyc).1 hk with rfl | rfl | rfl | rfl
        · exact Or.inr h4
        · rw [inv]; exact Or.inl Relation.ReflTransGen.refl
        · exact Or.inl h1
        · rw [inv]; exact Or.inr Relation.ReflTransGen.refl
      · have hst : M.move 1 c = M.move 0 c ∨
            (M.move 0 c = M.move 0 c ∧ ¬ X c ∧ ¬ X (M.move 0 c)) :=
          Or.inr ⟨rfl, fun h => hk (Or.inl h), fun h => hk (Or.inr h)⟩
        rcases ih with h | h
        · exact Or.inl (Relation.ReflTransGen.tail h hst)
        · exact Or.inr (Relation.ReflTransGen.tail h hst)
    · rcases ih with h | h
      · exact Or.inl (Relation.ReflTransGen.tail h (Or.inl rfl))
      · exact Or.inr (Relation.ReflTransGen.tail h (Or.inl rfl))

theorem cycle_data {e m : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i a, s (M.move i a) ≠ s a)
    (face : Flag e → Fin m) (hface : ∀ a b, face a = face b ↔ SameOrbit M.move {0, 1} a b)
    (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e) (hy0 : Y y0)
    (hYs : ∀ y, Y y → s y = s y0)
    (hρY : ∀ y, Y y → Y (ρ y)) (hρρ : ∀ y, Y y → ρ (ρ y) = y)
    (hedge : ∀ y, Y y → ¬ Y (M.move 0 (M.move 2 y)))
    (hdist : ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} y y' → y = y')
    (hnext : ∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {0, 1} (M.move 2 y) y')
    (hrev : ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 y) y' →
      SameOrbit M.move {0, 1} (M.move 2 (ρ y')) (ρ y))
    (X : Flag e → Prop) (hX : ∀ a, X a ↔ (Y a ∨ Y (M.move 2 a)))
    (hcut : ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
          ¬ (i = 0 ∧ (X c ∨ X (M.move 0 c)))) a b)
    (hcard : ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
      {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
          (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y a}.ncard =
      {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨
          (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) y' a}.ncard) :
    ∃ (φ : Flag e → Flag e) (x0 : Flag e) (P : Flag e → Bool) (π : Fin m → Fin m),
        (∀ a, X a → X (M.move 2 a)) ∧ (∀ a, X a → ¬ X (M.move 0 a)) ∧
        (∀ a, X a → X (φ a)) ∧ (∀ a, X a → φ (φ a) = a) ∧
        (∀ a, X a → φ (M.move 2 a) = M.move 2 (φ a)) ∧ (∀ a, X a → s (φ a) ≠ s a) ∧ X x0 ∧
        (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
          ¬ (i = 0 ∧ (X c ∨ X (M.move 0 c)))) a b) ∧
        (∀ j, π (π j) = j) ∧ (∀ c, P (M.move 1 c) = P c) ∧
        (∀ c, ¬ X c → ¬ X (M.move 0 c) → P (M.move 0 c) = P c) ∧
        (∀ x, X x → (if P (M.move 0 (φ x)) then π (face (M.move 0 (φ x)))
          else face (M.move 0 (φ x))) = (if P x then π (face x) else face x)) ∧
        (∀ a b, face a = face b → P a = P b → Relation.ReflTransGen (fun c d =>
          M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) a b) ∧
        (∀ a b, P a = true → P b = false → π (face a) = face b → ∃ x, X x ∧
          ((face x = face a ∧ P x = true ∧ face (M.move 0 (φ x)) = face b ∧
              P (M.move 0 (φ x)) = false) ∨
            (face x = face b ∧ P x = false ∧ face (M.move 0 (φ x)) = face a ∧
              P (M.move 0 (φ x)) = true))) ∧
        (∀ j, {a | face a = j ∧ P a = true}.ncard = {a | face a = π j ∧ P a = true}.ncard) := by
  classical
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  have osymm : ∀ a b, SameOrbit M.move {0, 1} a b → SameOrbit M.move {0, 1} b a :=
    fun a b h => sameOrbit_symm M.move M.involutive _ h
  have o0 : ∀ a, SameOrbit M.move {0, 1} a (M.move 0 a) :=
    fun a => Relation.ReflTransGen.single ⟨0, by decide, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Flag e → Flag e → Prop, R = Relation.ReflTransGen (fun c d =>
      M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ X c ∧ ¬ X (M.move 0 c))) := ⟨_, rfl⟩
  have Rorb : ∀ a b, R a b → SameOrbit M.move {0, 1} a b := by
    subst hR; exact fun a b h => cut_orbit M X h
  have Rsymm : ∀ a b, R a b → R b a := by
    subst hR; exact fun a b h => cut_symm M X h
  have Rtrans : ∀ a b c, R a b → R b c → R a c := by
    subst hR; exact fun a b c h1 h2 => h1.trans h2
  have Rrefl : ∀ a, R a a := by
    subst hR; exact fun a => Relation.ReflTransGen.refl
  have R1 : ∀ a b, R a b → R a (M.move 1 b) := by
    subst hR; exact fun a b h => h.tail (Or.inl rfl)
  have R0 : ∀ a b, R a b → ¬ X b → ¬ X (M.move 0 b) → R a (M.move 0 b) := by
    subst hR; exact fun a b h h1 h2 => h.tail (Or.inr ⟨rfl, h1, h2⟩)
  have hcard' : ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
      {a | R y a}.ncard = {a | R y' a}.ncard := by
    subst hR; exact hcard
  have colY : ∀ y, Y y → ¬ Y (M.move 2 y) := fun y hy h =>
    hs 2 y ((hYs _ h).trans (hYs y hy).symm)
  have huniq : ∀ u u' y, Y u → Y u' → Y y → SameOrbit M.move {0, 1} (M.move 2 u) y →
      SameOrbit M.move {0, 1} (M.move 2 u') y → u = u' := by
    intro u u' y hu hu' hy h1 h2
    have a1 := hrev u y hu hy h1
    have a2 := hrev u' y hu' hy h2
    have := hdist (ρ u) (ρ u') (hρY u hu) (hρY u' hu') ((osymm _ _ a1).trans a2)
    rw [← hρρ u hu, this, hρρ u' hu']
  have hprev : ∀ y, Y y → ∃ u, Y u ∧ SameOrbit M.move {0, 1} (M.move 2 u) y := by
    intro y hy
    obtain ⟨y', hy', ho⟩ := hnext (ρ y) (hρY y hy)
    have := hrev (ρ y) y' (hρY y hy) hy' ho
    rw [hρρ y hy] at this
    exact ⟨ρ y', hρY y' hy', this⟩
  have TA : ∀ y u, Y y → Y u → SameOrbit M.move {0, 1} (M.move 2 u) y →
      R y (M.move 2 u) ∧ ¬ R y (M.move 0 y) ∧ ¬ R y (M.move 0 (M.move 2 u)) ∧
      (∀ a, SameOrbit M.move {0, 1} y a → R y a ∨ R (M.move 0 (M.move 2 u)) a) := by
    intro y u hy hu hu2
    have hyu : SameOrbit M.move {0, 1} y (M.move 2 u) := osymm _ _ hu2
    have Xface : ∀ c, SameOrbit M.move {0, 1} y c → (X c ↔ (c = y ∨ c = M.move 2 u)) := by
      intro c hc
      rw [hX]
      constructor
      · rintro (h | h)
        · exact Or.inl (hdist y c hy h hc).symm
        · right
          have ho : SameOrbit M.move {0, 1} (M.move 2 (M.move 2 c)) y := by
            rw [inv]; exact osymm _ _ hc
          have := huniq (M.move 2 c) u y h hu hy ho hu2
          rw [← this, inv]
      · rintro (h | h)
        · rw [h]; exact Or.inl hy
        · rw [h, inv]; exact Or.inr hu
    have hK : ∀ c, SameOrbit M.move {0, 1} y c → ((X c ∨ X (M.move 0 c)) ↔
        (c = y ∨ c = M.move 0 y ∨ c = M.move 0 (M.move 2 u) ∨
          c = M.move 0 (M.move 0 (M.move 2 u)))) := by
      intro c hc
      have hc0 : SameOrbit M.move {0, 1} y (M.move 0 c) := hc.tail ⟨0, by decide, rfl⟩
      rw [Xface c hc, Xface _ hc0, inv 0 (M.move 2 u)]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · right; left; rw [← h, inv]
        · right; right; left; rw [← h, inv]
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl h)
        · right; left; rw [h, inv]
        · right; right; rw [h, inv]
        · left; right; exact h
    have hyz : y ≠ M.move 0 (M.move 2 u) := by
      intro h
      have h1 : M.move 2 (M.move 0 y) = u := by rw [h, inv, inv]
      rw [← h1, ← M.commute] at hu
      exact hedge y hy hu
    have hcol : s y = s (M.move 0 (M.move 2 u)) := by
      rw [hYs y hy, ← hYs u hu]
      exact (bool_aux1 _ _ _ (hs 2 u) (hs 0 _)).symm
    have horb : SameOrbit M.move {0, 1} y (M.move 0 (M.move 2 u)) := hyu.tail ⟨0, by decide, rfl⟩
    have key := two_arcs M s hs X y (M.move 0 (M.move 2 u)) hyz hcol horb hK
    subst hR
    obtain ⟨h1, h2, h3, -, h5⟩ := key
    rw [inv] at h1
    exact ⟨h1, h2, h3, h5⟩
  obtain ⟨P, hP⟩ : ∃ P : Flag e → Bool, ∀ a, P a = decide (∃ y, Y y ∧ R y a) := ⟨_, fun _ => rfl⟩
  have hPiff : ∀ a, P a = true ↔ ∃ y, Y y ∧ R y a := fun a => by rw [hP, decide_eq_true_iff]
  have toFalse : ∀ a, ¬ P a = true → P a = false := fun a h => by simpa using h
  have Pface : ∀ y a, Y y → SameOrbit M.move {0, 1} y a → (P a = true ↔ R y a) := by
    intro y a hy ha
    rw [hPiff]
    constructor
    · rintro ⟨y', hy', h⟩
      have ho : SameOrbit M.move {0, 1} y y' := ha.trans (osymm _ _ (Rorb _ _ h))
      rw [hdist y y' hy hy' ho]; exact h
    · intro h; exact ⟨y, hy, h⟩
  have Ptrue : ∀ v, Y v → P v = true := fun v hv => (hPiff v).2 ⟨v, hv, Rrefl v⟩
  have Pm2 : ∀ v, Y v → P (M.move 2 v) = true := by
    intro v hv
    obtain ⟨y, hy, ho⟩ := hnext v hv
    exact (hPiff _).2 ⟨y, hy, (TA y v hy hv ho).1⟩
  have Pz : ∀ v, Y v → P (M.move 0 (M.move 2 v)) = false := by
    intro v hv
    obtain ⟨y, hy, ho⟩ := hnext v hv
    apply toFalse
    intro h
    have hyo : SameOrbit M.move {0, 1} y (M.move 0 (M.move 2 v)) := (osymm _ _ ho).tail
      ⟨0, by decide, rfl⟩
    exact (TA y v hy hv ho).2.2.1 ((Pface y _ hy hyo).1 h)
  have Pm0 : ∀ v, Y v → P (M.move 0 v) = false := by
    intro v hv
    obtain ⟨u, hu, ho⟩ := hprev v hv
    apply toFalse
    intro h
    exact (TA v u hv hu ho).2.1 ((Pface v _ hv (o0 v)).1 h)
  obtain ⟨π, hπdef⟩ : ∃ π : Fin m → Fin m, ∀ j, π j = if h : ∃ y, Y y ∧ face y = j then
      face (M.move 2 (ρ (Classical.choose h))) else j := ⟨_, fun _ => rfl⟩
  have hπface : ∀ y, Y y → π (face y) = face (M.move 2 (ρ y)) := by
    intro y hy
    have h : ∃ y', Y y' ∧ face y' = face y := ⟨y, hy, rfl⟩
    rw [hπdef, dif_pos h]
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    rw [hdist _ _ h1 hy ((hface _ _).1 h2)]
  have hπoff : ∀ j, ¬ (∃ y, Y y ∧ face y = j) → π j = j := by
    intro j hj; rw [hπdef, dif_neg hj]
  obtain ⟨φ, hφ⟩ : ∃ φ : Flag e → Flag e, ∀ a, φ a =
      if Y a then M.move 2 (ρ a) else ρ (M.move 2 a) := ⟨_, fun _ => rfl⟩
  have setEq : ∀ y, Y y → {a | face a = face y ∧ P a = true} = {a | R y a} := by
    intro y hy
    ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact (Pface y a hy ((hface _ _).1 h1.symm)).1 h2
    · intro h
      exact ⟨((hface _ _).2 (Rorb _ _ h)).symm, (Pface y a hy (Rorb _ _ h)).2 h⟩
  refine ⟨φ, y0, P, π, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcut, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact (hX _).2 (by rw [inv]; exact ((hX a).1 ha).symm)
  · intro a ha h0
    rcases (hX a).1 ha with h | h <;> rcases (hX _).1 h0 with h' | h'
    · exact hs 0 a ((hYs _ h').trans (hYs a h).symm)
    · rw [← M.commute] at h'; exact hedge a h h'
    · have := hedge _ h; rw [inv] at this; exact this h'
    · rw [← M.commute] at h'
      exact hs 0 _ ((hYs _ h').trans (hYs _ h).symm)
  · intro a ha
    rcases (hX a).1 ha with h | h
    · rw [hφ, if_pos h]; exact (hX _).2 (Or.inr (by rw [inv]; exact hρY a h))
    · have hn : ¬ Y a := fun h' => colY a h' h
      rw [hφ, if_neg hn]; exact (hX _).2 (Or.inl (hρY _ h))
  · intro a ha
    rcases (hX a).1 ha with h | h
    · rw [hφ a, if_pos h, hφ, if_neg (colY _ (hρY a h)), inv, hρρ a h]
    · have hn : ¬ Y a := fun h' => colY a h' h
      rw [hφ a, if_neg hn, hφ, if_pos (hρY _ h), hρρ _ h, inv]
  · intro a ha
    rcases (hX a).1 ha with h | h
    · rw [hφ (M.move 2 a), if_neg (colY a h), inv, hφ a, if_pos h, inv]
    · have hn : ¬ Y a := fun h' => colY a h' h
      rw [hφ (M.move 2 a), if_pos h, hφ a, if_neg hn]
  · intro a ha
    rcases (hX a).1 ha with h | h
    · rw [hφ, if_pos h, hYs a h, ← hYs _ (hρY a h)]; exact hs 2 _
    · have hn : ¬ Y a := fun h' => colY a h' h
      rw [hφ, if_neg hn, hYs _ (hρY _ h), ← hYs _ h]; exact hs 2 a
  · exact (hX _).2 (Or.inl hy0)
  · intro j
    by_cases hj : ∃ y, Y y ∧ face y = j
    · obtain ⟨y, hy, rfl⟩ := hj
      rw [hπface y hy]
      obtain ⟨y', hy', ho⟩ := hnext (ρ y) (hρY y hy)
      have e1 : face (M.move 2 (ρ y)) = face y' := (hface _ _).2 ho
      rw [e1, hπface y' hy']
      have := hrev (ρ y) y' (hρY y hy) hy' ho
      rw [hρρ y hy] at this
      exact (hface _ _).2 this
    · rw [hπoff j hj, hπoff j hj]
  · intro c
    apply Bool.eq_iff_iff.2
    rw [hPiff, hPiff]
    constructor
    · rintro ⟨y, hy, h⟩
      have := R1 _ _ h
      rw [inv] at this
      exact ⟨y, hy, this⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, R1 _ _ h⟩
  · intro c h1 h2
    apply Bool.eq_iff_iff.2
    rw [hPiff, hPiff]
    constructor
    · rintro ⟨y, hy, h⟩
      have := R0 _ _ h h2 (by rw [inv]; exact h1)
      rw [inv] at this
      exact ⟨y, hy, this⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨y, hy, R0 _ _ h h1 h2⟩
  · intro x hx
    rcases (hX x).1 hx with h | h
    · rw [hφ x, if_pos h, Pz _ (hρY x h), Ptrue x h, hπface x h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hface _ _).2 (osymm _ _ (o0 _))
    · have hn : ¬ Y x := fun h' => colY x h' h
      have hx2 : P x = true := by have := Pm2 _ h; rwa [inv] at this
      obtain ⟨y', hy', ho⟩ := hnext _ h
      rw [inv] at ho
      have e1 : face x = face y' := (hface _ _).2 ho
      rw [hφ x, if_neg hn, Pm0 _ (hρY _ h), hx2, e1, hπface y' hy']
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h3 := hrev (M.move 2 x) y' h hy' (by rw [inv]; exact ho)
      exact ((hface _ _).2 (osymm _ _ (o0 _))).trans ((hface _ _).2 (osymm _ _ h3))
  · have key : ∀ a b, face a = face b → P a = P b → R a b := by
      intro a b hab hPab
      by_cases hj : ∃ y, Y y ∧ face y = face a
      · obtain ⟨y, hy, hya⟩ := hj
        obtain ⟨u, hu, hu2⟩ := hprev y hy
        obtain ⟨-, -, -, cover⟩ := TA y u hy hu hu2
        have Oya : SameOrbit M.move {0, 1} y a := (hface y a).1 hya
        have Oyb : SameOrbit M.move {0, 1} y b := (hface y b).1 (hya.trans hab)
        have side : ∀ c, SameOrbit M.move {0, 1} y c →
            (P c = true → R y c) ∧ (P c = false → R (M.move 0 (M.move 2 u)) c) := by
          intro c hc
          refine ⟨fun h => (Pface y c hy hc).1 h, fun h => ?_⟩
          rcases cover c hc with h' | h'
          · rw [(Pface y c hy hc).2 h'] at h; exact absurd h (by decide)
          · exact h'
        cases hPa : P a
        · have hPb : P b = false := by rw [← hPab, hPa]
          exact Rtrans _ _ _ (Rsymm _ _ ((side a Oya).2 hPa)) ((side b Oyb).2 hPb)
        · have hPb : P b = true := by rw [← hPab, hPa]
          exact Rtrans _ _ _ (Rsymm _ _ ((side a Oya).1 hPa)) ((side b Oyb).1 hPb)
      · have noX : ∀ c, face c = face a → ¬ X c := by
          intro c hc hXc
          rcases (hX c).1 hXc with h | h
          · exact hj ⟨c, h, hc⟩
          · obtain ⟨y', hy', ho⟩ := hnext _ h
            rw [inv] at ho
            exact hj ⟨y', hy', ((hface _ _).2 ho).symm.trans hc⟩
        have all : ∀ c, SameOrbit M.move {0, 1} a c → R a c := by
          intro c hc
          induction hc with
          | refl => exact Rrefl a
          | @tail c d hac hcd ih =>
            obtain ⟨i, hi, rfl⟩ := hcd
            have hi' : i = 0 ∨ i = 1 := by
              rcases Finset.mem_insert.1 hi with h' | h'
              · exact Or.inl h'
              · exact Or.inr (Finset.mem_singleton.1 h')
            have fc : face c = face a := ((hface _ _).2 hac).symm
            rcases hi' with rfl | rfl
            · exact R0 _ _ ih (noX c fc)
                (noX _ (((hface _ _).2 (osymm _ _ (o0 c))).trans fc))
            · exact R1 _ _ ih
        exact all b ((hface a b).1 hab)
    rw [hR] at key
    exact key
  · intro a b ha hb hab
    obtain ⟨y, hy, hr⟩ := (hPiff a).1 ha
    have hya : face y = face a := (hface _ _).2 (Rorb _ _ hr)
    refine ⟨y, (hX y).2 (Or.inl hy), Or.inl ⟨hya, Ptrue y hy, ?_, ?_⟩⟩
    · rw [hφ y, if_pos hy, ← hab, ← hya, hπface y hy]
      exact (hface _ _).2 (osymm _ _ (o0 _))
    · rw [hφ y, if_pos hy]; exact Pz _ (hρY y hy)
  · intro j
    by_cases hj : ∃ y, Y y ∧ face y = j
    · obtain ⟨y, hy, rfl⟩ := hj
      rw [hπface y hy]
      obtain ⟨y', hy', ho⟩ := hnext (ρ y) (hρY y hy)
      have e1 : face (M.move 2 (ρ y)) = face y' := (hface _ _).2 ho
      rw [e1, setEq y hy, setEq y' hy']
      exact hcard' y y' hy hy' ho
    · rw [hπoff j hj]

theorem twin_of_data {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hM : HasDegrees M d t) (s : Flag e → Bool) (hs : ∀ i a, s (M.move i a) ≠ s a)
    (hdata : ∃ (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e), Y y0 ∧
            (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move 0 (M.move 2 y))) ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} y y' → y = y') ∧
            (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {0, 1} (M.move 2 y) y') ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 y) y' →
              SameOrbit M.move {0, 1} (M.move 2 (ρ y')) (ρ y)) ∧
            (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 0 ∧ (Y c ∨ Y (M.move 2 c) ∨ Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) a b) ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
              {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧
                ¬ (Y c ∨ Y (M.move 2 c)) ∧ ¬ (Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) y a}.ncard =
              {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧
                ¬ (Y c ∨ Y (M.move 2 c)) ∧ ¬ (Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) y' a}.ncard)) :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  obtain ⟨Y, ρ, y0, hy0, hY, hdist, hnext, hrev, hcut, hcard⟩ := hdata
  obtain ⟨vertex, face, hv, hface, hvc, hfc⟩ := hM
  have hcut' : ∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
      ¬ (i = 0 ∧ ((Y c ∨ Y (M.move 2 c)) ∨ (Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c)))))) a b := by
    intro a b
    have := hcut a b
    simpa only [or_assoc] using this
  obtain ⟨φ, x0, P, π, hX2, hX0, hφX, hφφ, hφ2, hφs, hx0, hcut2, hπ, hP1, hP0, hlink, hjoin,
    hcross, hcard2⟩ := cycle_data M s hs face hface Y ρ y0 hy0 (fun y hy => (hY y hy).1)
    (fun y hy => (hY y hy).2.1) (fun y hy => (hY y hy).2.2.1) (fun y hy => (hY y hy).2.2.2) hdist
    hnext hrev (fun a => Y a ∨ Y (M.move 2 a)) (fun a => Iff.rfl) hcut' hcard
  exact reglue_degrees M d t ⟨vertex, face, hv, hface, hvc, hfc⟩ face hface hfc s hs _ φ hX2 hX0
    hφX hφφ hφ2 hφs x0 hx0 hcut2 P π hπ hP1 hP0 hlink hjoin hcross hcard2

theorem data_of_short {e : ℕ} (M : FlagMap e) (s : Flag e → Bool)
    (h : ∃ (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e), Y y0 ∧
      (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move 0 (M.move 2 y))) ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} y y' → y = y') ∧
      (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {0, 1} (M.move 2 y) y') ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 y) y' →
        SameOrbit M.move {0, 1} (M.move 2 (ρ y')) (ρ y)) ∧
      let K := fun c => Y c ∨ Y (M.move 2 c) ∨ Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))
      let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ K c))
      (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 0 ∧ K c)) a b) ∧
      ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
        {a | R y a}.ncard = {a | R y' a}.ncard) :
    ∃ (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e), Y y0 ∧
            (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move 0 (M.move 2 y))) ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} y y' → y = y') ∧
            (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {0, 1} (M.move 2 y) y') ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 y) y' →
              SameOrbit M.move {0, 1} (M.move 2 (ρ y')) (ρ y)) ∧
            (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 0 ∧ (Y c ∨ Y (M.move 2 c) ∨ Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) a b) ∧
            (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
              {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧
                ¬ (Y c ∨ Y (M.move 2 c)) ∧ ¬ (Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) y a}.ncard =
              {a | Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧
                ¬ (Y c ∨ Y (M.move 2 c)) ∧ ¬ (Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))))) y' a}.ncard) := by
  obtain ⟨Y, ρ, y0, hy0, hY, hdist, hnext, hrev, hrest⟩ := h
  dsimp only at hrest
  obtain ⟨hcut, hcard⟩ := hrest
  refine ⟨Y, ρ, y0, hy0, hY, hdist, hnext, hrev, hcut, ?_⟩
  intro y y' hy hy' ho
  have := hcard y y' hy hy' ho
  simpa only [not_or, and_assoc] using this

theorem twin_of_short {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hM : HasDegrees M d t) (s : Flag e → Bool) (hs : ∀ i a, s (M.move i a) ≠ s a)
    (h : ∃ (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e), Y y0 ∧
      (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move 0 (M.move 2 y))) ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} y y' → y = y') ∧
      (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {0, 1} (M.move 2 y) y') ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 y) y' →
        SameOrbit M.move {0, 1} (M.move 2 (ρ y')) (ρ y)) ∧
      let K := fun c => Y c ∨ Y (M.move 2 c) ∨ Y (M.move 0 c) ∨ Y (M.move 2 (M.move 0 c))
      let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 0 c = d ∧ ¬ K c))
      (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 0 ∧ K c)) a b) ∧
      ∀ y y', Y y → Y y' → SameOrbit M.move {0, 1} (M.move 2 (ρ y)) y' →
        {a | R y a}.ncard = {a | R y' a}.ncard) :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' :=
  twin_of_data M d t hM s hs (data_of_short M s h)

theorem swap_mono {α : Type*} {r p : α → α → Prop} (H : ∀ a b, r a b → p a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (H _ _ hbc)

/-- Orbits after swapping the moves 0 and 2. -/
theorem swap_orbit {e : ℕ} (mv mw : Fin 3 → Flag e → Flag e)
    (h : ∀ i a, mw i a = mv (Fin.rev i) a) (I J : Finset (Fin 3))
    (hIJ : ∀ i, i ∈ I ↔ Fin.rev i ∈ J) (a b : Flag e) :
    SameOrbit mw I a b ↔ SameOrbit mv J a b := by
  unfold SameOrbit
  constructor
  · intro hab
    refine swap_mono (fun x y hxy => ?_) hab
    obtain ⟨i, hi, hxy⟩ := hxy
    refine ⟨Fin.rev i, (hIJ i).1 hi, ?_⟩
    rw [← h i x]; exact hxy
  · intro hab
    refine swap_mono (fun x y hxy => ?_) hab
    obtain ⟨j, hj, hxy⟩ := hxy
    refine ⟨Fin.rev j, (hIJ (Fin.rev j)).2 ?_, ?_⟩
    · rw [Fin.rev_rev]; exact hj
    · rw [h (Fin.rev j) x, Fin.rev_rev]; exact hxy

/-- The map with moves 0 and 2 swapped exists. -/
theorem swap_exists {e : ℕ} (M : FlagMap e) :
    ∃ D : FlagMap e, ∀ i a, D.move i a = M.move (Fin.rev i) a := by
  refine ⟨⟨fun i => M.move (Fin.rev i), fun i => M.involutive (Fin.rev i),
    fun i a => M.noFixedPoint (Fin.rev i) a, fun a => ?_, fun a => ?_, fun a b => ?_⟩,
    fun _ _ => rfl⟩
  · show M.move 2 (M.move 0 a) = M.move 0 (M.move 2 a)
    exact (M.commute a).symm
  · show M.move 2 (M.move 0 a) ≠ a
    rw [← M.commute a]
    exact M.edgeOrbitSizeFour a
  · exact (swap_orbit M.move (fun i => M.move (Fin.rev i)) (fun _ _ => rfl) Finset.univ Finset.univ
      (by decide) a b).2 (M.connected a b)

theorem swap_degrees {e n m : ℕ} (M D : FlagMap e) (h : ∀ i a, D.move i a = M.move (Fin.rev i) a)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (hM : HasDegrees M d t) : HasDegrees D t d := by
  obtain ⟨vertex, face, hv, hf, hvc, hfc⟩ := hM
  refine ⟨face, vertex, ?_, ?_, hfc, hvc⟩
  · intro a b
    rw [hf a b]
    exact (swap_orbit M.move D.move h {1, 2} {0, 1} (by decide) a b).symm
  · intro a b
    rw [hv a b]
    exact (swap_orbit M.move D.move h {0, 1} {1, 2} (by decide) a b).symm

/-- A twin for the swapped degree data is a twin for the degree data. -/
theorem swap_twin {e n m : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ)
    (h : ∃ M' : FlagMap e, HasDegrees M' t d ∧ ¬ IsOrientable M') :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  obtain ⟨M', hM', hno⟩ := h
  obtain ⟨D, hD⟩ := swap_exists M'
  refine ⟨D, swap_degrees M' D hD t d hM', fun ho => hno ?_⟩
  obtain ⟨side, hside⟩ := ho
  refine ⟨side, fun i a => ?_⟩
  have key := hside (Fin.rev i) a
  rw [hD, Fin.rev_rev] at key
  exact key

/-- Mirror data on move 2 gives a twin: the move-0 surgery on the swapped map. -/
theorem twin_of_swap_short {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hM : HasDegrees M d t) (s : Flag e → Bool) (hs : ∀ i a, s (M.move i a) ≠ s a)
    (h : ∃ (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e), Y y0 ∧
      (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move 2 (M.move 0 y))) ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {2, 1} y y' → y = y') ∧
      (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {2, 1} (M.move 0 y) y') ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {2, 1} (M.move 0 y) y' →
        SameOrbit M.move {2, 1} (M.move 0 (ρ y')) (ρ y)) ∧
      let K := fun c => Y c ∨ Y (M.move 0 c) ∨ Y (M.move 2 c) ∨ Y (M.move 0 (M.move 2 c))
      let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move 2 c = d ∧ ¬ K c))
      (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = 2 ∧ K c)) a b) ∧
      ∀ y y', Y y → Y y' → SameOrbit M.move {2, 1} (M.move 0 (ρ y)) y' →
        {a | R y a}.ncard = {a | R y' a}.ncard) :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  apply swap_twin
  obtain ⟨D, hD⟩ := swap_exists M
  have h0 : ∀ a, D.move 0 a = M.move 2 a := fun a => hD 0 a
  have h1 : ∀ a, D.move 1 a = M.move 1 a := fun a => hD 1 a
  have h2 : ∀ a, D.move 2 a = M.move 0 a := fun a => hD 2 a
  have hs' : ∀ i a, s (D.move i a) ≠ s a := by
    intro i a
    rw [hD]
    exact hs (Fin.rev i) a
  have hor : ∀ x y, SameOrbit D.move {0, 1} x y ↔ SameOrbit M.move {2, 1} x y :=
    fun x y => swap_orbit M.move D.move hD {0, 1} {2, 1} (by decide) x y
  have hrev02 : ∀ j : Fin 3, Fin.rev j = 0 → j = 2 := by decide
  obtain ⟨Y, ρ, y0, hy0, hY, hdist, hnext, hrev, hrest⟩ := h
  dsimp only at hrest
  obtain ⟨hcut, hcard⟩ := hrest
  refine twin_of_short D t d (swap_degrees M D hD d t hM) s hs' ⟨Y, ρ, y0, hy0, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [h2, h0]
    exact hY y hy
  · intro y y' hy hy' ho
    exact hdist y y' hy hy' ((hor y y').1 ho)
  · intro y hy
    obtain ⟨y', hy', ho⟩ := hnext y hy
    refine ⟨y', hy', ?_⟩
    rw [h2]
    exact (hor _ _).2 ho
  · intro y y' hy hy' ho
    rw [h2] at ho
    rw [h2]
    exact (hor _ _).2 (hrev y y' hy hy' ((hor _ _).1 ho))
  · dsimp only
    have hK : ∀ c, (Y c ∨ Y (D.move 2 c) ∨ Y (D.move 0 c) ∨ Y (D.move 2 (D.move 0 c))) ↔
        (Y c ∨ Y (M.move 0 c) ∨ Y (M.move 2 c) ∨ Y (M.move 0 (M.move 2 c))) := by
      intro c
      simp only [h0, h2]
    refine ⟨fun a b => ?_, fun y y' hy hy' ho => ?_⟩
    · refine swap_mono (fun c d hcd => ?_) (hcut a b)
      obtain ⟨i, hi, hni⟩ := hcd
      refine ⟨Fin.rev i, ?_, ?_⟩
      · rw [hD, Fin.rev_rev]; exact hi
      · intro hbad
        exact hni ⟨hrev02 i hbad.1, (hK c).1 hbad.2⟩
    · have hrel : (fun c d => D.move 1 c = d ∨ (D.move 0 c = d ∧
          ¬ (Y c ∨ Y (D.move 2 c) ∨ Y (D.move 0 c) ∨ Y (D.move 2 (D.move 0 c))))) =
          (fun c d => M.move 1 c = d ∨ (M.move 2 c = d ∧
          ¬ (Y c ∨ Y (M.move 0 c) ∨ Y (M.move 2 c) ∨ Y (M.move 0 (M.move 2 c))))) := by
        funext c d
        simp only [h0, h1, h2]
      rw [hrel]
      rw [h2] at ho
      exact hcard y y' hy hy' ((hor _ _).1 ho)

/-- Mirror data on move 0 or on move 2 gives a twin. -/
theorem twin_of_either {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hM : HasDegrees M d t) (s : Flag e → Bool) (hs : ∀ i a, s (M.move i a) ≠ s a)
    (h : ∃ (p q : Fin 3) (Y : Flag e → Prop) (ρ : Flag e → Flag e) (y0 : Flag e),
      (p = 0 ∧ q = 2 ∨ p = 2 ∧ q = 0) ∧ Y y0 ∧
      (∀ y, Y y → s y = s y0 ∧ Y (ρ y) ∧ ρ (ρ y) = y ∧ ¬ Y (M.move p (M.move q y))) ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} y y' → y = y') ∧
      (∀ y, Y y → ∃ y', Y y' ∧ SameOrbit M.move {p, 1} (M.move q y) y') ∧
      (∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q y) y' →
      SameOrbit M.move {p, 1} (M.move q (ρ y')) (ρ y)) ∧
      let K := fun c => Y c ∨ Y (M.move q c) ∨ Y (M.move p c) ∨ Y (M.move q (M.move p c))
      let R := Relation.ReflTransGen (fun c d => M.move 1 c = d ∨ (M.move p c = d ∧ ¬ K c))
      (∀ a b, Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ (i = p ∧ K c)) a b) ∧
      ∀ y y', Y y → Y y' → SameOrbit M.move {p, 1} (M.move q (ρ y)) y' →
      {a | R y a}.ncard = {a | R y' a}.ncard) :
    ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M' := by
  obtain ⟨p, q, Y, ρ, y0, hpq, h⟩ := h
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact twin_of_short M d t hM s hs ⟨Y, ρ, y0, h⟩
  · exact twin_of_swap_short M d t hM s hs ⟨Y, ρ, y0, h⟩

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hnm M s hM hs hA hB hC
  rcases lt_or_eq_of_le hnm with hlt | heq
  · exact twin_of_either M d t hM s hs (h2 e n m hn hm d t hd ht hsd hst hlt M s hM hs hA hB hC)
  · exact twin_of_either M d t hM s hs (h1 e n m hn hm d t hd ht hsd hst heq M s hM hs hA hB hC)

end OMA.R_arxiv_2008_00573_R1_H2_R1_H1_R1_H1_R1
