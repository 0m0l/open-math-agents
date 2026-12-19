import OMAReductions.R_arxiv_2008_00573_R1

/-!
# Twisting one edge of an orientable map

Step H2 of arxiv-2008.00573.R1 asks: an orientable flag map with prescribed vertex and face
degrees and n + m at most e can be traded for a nonorientable one with the same degrees.

This file proves the case where the map has a twistable edge, and leaves the rest as hypotheses.
Take a flag x whose edge has the same face on both sides (x and move 2 x in one face orbit)
and is not a bridge (in the flag graph with the two move-0 links of that edge removed, x
still reaches move 0 x). Replace move 0 on the four flags of the edge by move 0 after move 2.

* Moves 1 and 2 are unchanged, so the vertex orbits are literally the same.
* Every new face orbit lies inside an old one. The old face of the edge stays one orbit:
  otherwise the new orbit of x would contain exactly two edge flags of equal colour in the old
  2-colouring, while move 1 and the new move 0 pair up its other flags with opposite colours.
* If the new map had a 2-colouring, the flags where it agrees with the old colouring would be
  closed along every unchanged link, so x and move 0 x would agree in both. The twisted
  links force the opposite.

The two hypotheses are the remaining cases: no flag sees the same face across its edge (for
example the 3 by 3 square grid on the torus), or every such edge is a bridge. A brute-force check
of all flag maps with at most 4 edges found no counterexample to the parent step and confirmed
that the twist works exactly in the twistable case.

Source of the problem: arXiv 2008.00573. Proof written by Claude Code (AI), checked by Lean.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1

open OMA.S_arxiv_2008_00573

/-- The orientable case in which no edge has the same face on both sides. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
          (∀ x, ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

/-- The orientable case in which some edge has the same face on both sides, but every such
edge is a bridge: removing its two move-0 links separates x from move 0 x. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
          (∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)) →
          (∀ x, SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
              ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
                a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

theorem bool_aux1 : ∀ a b c : Bool, b ≠ a → c ≠ b → c = a := by decide

theorem bool_aux2 : ∀ p q r t : Bool, q ≠ p → t ≠ r → ((p = r) ↔ (q = t)) := by decide

theorem bool_aux3 : ∀ p q r u v w : Bool, (p = u ↔ r = w) → q ≠ p → r ≠ q → v ≠ u → w ≠ u →
    False := by decide

theorem rtg_lift {α : Type} {r r' : α → α → Prop}
    (hstep : ∀ a b, r a b → Relation.ReflTransGen r' a b) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r' a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.trans ih (hstep _ _ hst)

theorem rtg_invariant {α : Type} {r : α → α → Prop} (P : α → Prop)
    (hstep : ∀ a b, r a b → (P a ↔ P b)) {a b : α}
    (h : Relation.ReflTransGen r a b) : (P a ↔ P b) := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hst ih => exact ih.trans (hstep _ _ hst)

theorem sameOrbit_symm {e : ℕ} (mv : Fin 3 → Flag e → Flag e)
    (hinv : ∀ i, Function.Involutive (mv i)) (I : Finset (Fin 3)) {a b : Flag e}
    (h : SameOrbit mv I a b) : SameOrbit mv I b a := by
  unfold SameOrbit at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨i, hi, rfl⟩ := hst
    exact Relation.ReflTransGen.head ⟨i, hi, hinv i _⟩ ih

theorem twist {e : ℕ} (M : FlagMap e) (x : Flag e)
    (hface : SameOrbit M.move {0, 1} x (M.move 2 x))
    (horient : IsOrientable M)
    (hconn : Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨ a = M.move 0 (M.move 2 x))))
      x (M.move 0 x)) :
    ∃ M' : FlagMap e, (∀ a b, SameOrbit M'.move {1, 2} a b ↔ SameOrbit M.move {1, 2} a b) ∧
      (∀ a b, SameOrbit M'.move {0, 1} a b ↔ SameOrbit M.move {0, 1} a b) ∧
      ¬ IsOrientable M' := by
  classical
  have inv : ∀ i a, M.move i (M.move i a) = a := fun i a => M.involutive i a
  have comm : ∀ a, M.move 0 (M.move 2 a) = M.move 2 (M.move 0 a) := M.commute
  obtain ⟨E, hE⟩ : ∃ E : Flag e → Prop, ∀ a, E a ↔
      (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨ a = M.move 0 (M.move 2 x)) :=
    ⟨_, fun _ => Iff.rfl⟩
  have hxE : E x := (hE x).2 (Or.inl rfl)
  have E0 : ∀ a, E a → E (M.move 0 a) := by
    intro a h
    rw [hE] at h ⊢
    rcases h with h | h | h | h <;> subst h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (inv 0 _)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (inv 0 _)))
  have E2 : ∀ a, E a → E (M.move 2 a) := by
    intro a h
    rw [hE] at h ⊢
    rcases h with h | h | h | h <;> subst h
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (comm _).symm))
    · exact Or.inl (inv 2 _)
    · exact Or.inr (Or.inl (by rw [← comm, inv 2]))
  have N0 : ∀ a, ¬ E a → ¬ E (M.move 0 a) := by
    intro a h h'
    have := E0 _ h'
    rw [inv 0 a] at this
    exact h this
  have N2 : ∀ a, ¬ E a → ¬ E (M.move 2 a) := by
    intro a h h'
    have := E2 _ h'
    rw [inv 2 a] at this
    exact h this
  obtain ⟨mv, h0E, h0N, hne⟩ : ∃ mv : Fin 3 → Flag e → Flag e,
      (∀ a, E a → mv 0 a = M.move 0 (M.move 2 a)) ∧ (∀ a, ¬ E a → mv 0 a = M.move 0 a) ∧
      (∀ i a, i ≠ 0 → mv i a = M.move i a) :=
    ⟨fun i a => if i = 0 ∧ E a then M.move 0 (M.move 2 a) else M.move i a,
      fun a ha => by simp [ha], fun a ha => by simp [ha], fun i a hi => by simp [hi]⟩
  have h1 : ∀ a, mv 1 a = M.move 1 a := fun a => hne 1 a (by decide)
  have h2 : ∀ a, mv 2 a = M.move 2 a := fun a => hne 2 a (by decide)
  have hinv' : ∀ i, Function.Involutive (mv i) := by
    intro i a
    by_cases hi : i = 0
    · subst hi
      by_cases ha : E a
      · rw [h0E a ha, h0E _ (E0 _ (E2 _ ha)), ← comm (M.move 2 a), inv 2, inv 0]
      · rw [h0N a ha, h0N _ (N0 _ ha), inv 0]
    · rw [hne i a hi, hne i _ hi, inv i]
  have hnfp' : ∀ i a, mv i a ≠ a := by
    intro i a
    by_cases hi : i = 0
    · subst hi
      by_cases ha : E a
      · rw [h0E a ha]; exact M.edgeOrbitSizeFour a
      · rw [h0N a ha]; exact M.noFixedPoint 0 a
    · rw [hne i a hi]; exact M.noFixedPoint i a
  have hcomm' : ∀ a, mv 0 (mv 2 a) = mv 2 (mv 0 a) := by
    intro a
    rw [h2, h2]
    by_cases ha : E a
    · rw [h0E _ (E2 _ ha), h0E a ha, inv 2, ← comm (M.move 2 a), inv 2]
    · rw [h0N _ (N2 _ ha), h0N a ha]
      exact comm a
  have hfour' : ∀ a, mv 0 (mv 2 a) ≠ a := by
    intro a
    rw [h2]
    by_cases ha : E a
    · rw [h0E _ (E2 _ ha), inv 2]; exact M.noFixedPoint 0 a
    · rw [h0N _ (N2 _ ha)]; exact M.edgeOrbitSizeFour a
  have hstep_univ : ∀ i a, SameOrbit mv Finset.univ a (M.move i a) := by
    intro i a
    by_cases h : i = 0 ∧ E a
    · obtain ⟨rfl, ha⟩ := h
      have e1 : mv 2 (mv 0 a) = M.move 0 a := by
        rw [h0E a ha, h2, ← comm, inv 2]
      rw [← e1]
      exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single ⟨0, Finset.mem_univ _, rfl⟩) ⟨2, Finset.mem_univ _, rfl⟩
    · have hm : mv i a = M.move i a := by
        by_cases hi : i = 0
        · subst hi; exact h0N a (fun ha => h ⟨rfl, ha⟩)
        · exact hne i a hi
      rw [← hm]
      exact Relation.ReflTransGen.single ⟨i, Finset.mem_univ _, rfl⟩
  have hconn' : ∀ a b, SameOrbit mv Finset.univ a b := by
    intro a b
    refine rtg_lift (fun c d hcd => ?_) (M.connected a b)
    obtain ⟨i, -, rfl⟩ := hcd
    exact hstep_univ i c
  let M' : FlagMap e := ⟨mv, hinv', hnfp', hcomm', hfour', hconn'⟩
  obtain ⟨s, hs⟩ := horient
  have oldE : ∀ a, E a → SameOrbit M.move {0, 1} x a := by
    intro a ha
    rw [hE] at ha
    rcases ha with h | h | h | h <;> subst h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, by decide, rfl⟩
    · exact hface
    · exact Relation.ReflTransGen.tail hface ⟨0, by decide, rfl⟩
  have k1 : SameOrbit mv {0, 1} x (M.move 0 (M.move 2 x)) :=
    Relation.ReflTransGen.single ⟨0, by decide, h0E x hxE⟩
  have k2 : SameOrbit mv {0, 1} (M.move 0 x) (M.move 2 x) :=
    Relation.ReflTransGen.single ⟨0, by decide, by rw [h0E _ (E0 x hxE), ← comm, inv 0]⟩
  have hsame : s (M.move 0 (M.move 2 x)) = s x := bool_aux1 _ _ _ (hs 2 x) (hs 0 _)
  have key : SameOrbit mv {0, 1} x (M.move 0 x) := by
    by_contra hk
    have hk2 : ¬ SameOrbit mv {0, 1} x (M.move 2 x) := by
      intro h
      apply hk
      have h' : SameOrbit mv {0, 1} x (mv 0 (M.move 2 x)) :=
        Relation.ReflTransGen.tail h ⟨0, by decide, rfl⟩
      rwa [h0E _ (E2 x hxE), inv 2] at h'
    set A := Finset.univ.filter (fun a => SameOrbit mv {0, 1} x a) with hAdef
    have memA : ∀ a, a ∈ A ↔ SameOrbit mv {0, 1} x a := by
      intro a; simp [hAdef]
    let σ : Flag e → ℤ := fun a => if s a then 1 else -1
    have hσ : ∀ a b, s b ≠ s a → σ a + σ b = 0 := by
      intro a b hab
      simp only [σ]
      cases ha : s a <;> cases hb : s b <;> simp_all
    have hA : ∑ a ∈ A, σ a = 0 := by
      refine Finset.sum_involution (fun a _ => M.move 1 a) (fun a _ => hσ _ _ (hs 1 a))
        (fun a _ _ => M.noFixedPoint 1 a) (fun a ha => ?_) (fun a _ => inv 1 a)
      rw [memA] at ha ⊢
      rw [← h1]
      exact Relation.ReflTransGen.tail ha ⟨1, by decide, rfl⟩
    have hN : ∑ a ∈ A.filter (fun a => ¬ E a), σ a = 0 := by
      refine Finset.sum_involution (fun a _ => M.move 0 a) (fun a _ => hσ _ _ (hs 0 a))
        (fun a _ _ => M.noFixedPoint 0 a) (fun a ha => ?_) (fun a _ => inv 0 a)
      rw [Finset.mem_filter, memA] at ha ⊢
      refine ⟨?_, N0 a ha.2⟩
      rw [← h0N a ha.2]
      exact Relation.ReflTransGen.tail ha.1 ⟨0, by decide, rfl⟩
    have hne2 : x ≠ M.move 0 (M.move 2 x) := fun h => M.edgeOrbitSizeFour x h.symm
    have hAE : A.filter E = {x, M.move 0 (M.move 2 x)} := by
      ext a
      rw [Finset.mem_filter, memA, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, ha⟩
        rw [hE] at ha
        rcases ha with h | h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ hxa) hk
        · exact absurd (h ▸ hxa) hk2
        · exact Or.inr h
      · rintro (h | h)
        · subst h; exact ⟨Relation.ReflTransGen.refl, hxE⟩
        · subst h; exact ⟨k1, E0 _ (E2 _ hxE)⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not A E σ
    rw [hA, hAE, Finset.sum_pair hne2, hN, add_zero] at hsplit
    simp only [σ, hsame] at hsplit
    cases hx : s x <;> simp [hx] at hsplit
  have newE : ∀ a, E a → SameOrbit mv {0, 1} x a := by
    intro a ha
    rw [hE] at ha
    rcases ha with h | h | h | h <;> subst h
    · exact Relation.ReflTransGen.refl
    · exact key
    · exact Relation.ReflTransGen.trans key k2
    · exact k1
  refine ⟨M', ?_, ?_, ?_⟩
  · intro a b
    have hrel : (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), mv i a = b) =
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
    show Relation.ReflTransGen (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), mv i a = b) a b ↔
      Relation.ReflTransGen (fun a b => ∃ i ∈ ({1, 2} : Finset (Fin 3)), M.move i a = b) a b
    rw [hrel]
  · intro a b
    show SameOrbit mv {0, 1} a b ↔ SameOrbit M.move {0, 1} a b
    constructor
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      by_cases hc : i = 0 ∧ E c
      · obtain ⟨rfl, hc⟩ := hc
        rw [h0E c hc]
        exact Relation.ReflTransGen.trans
          (sameOrbit_symm M.move M.involutive _ (oldE c hc)) (oldE _ (E0 _ (E2 _ hc)))
      · have hm : mv i c = M.move i c := by
          by_cases hi0 : i = 0
          · subst hi0; exact h0N c (fun h => hc ⟨rfl, h⟩)
          · exact hne i c hi0
        rw [hm]
        exact Relation.ReflTransGen.single ⟨i, hi, rfl⟩
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      by_cases hc : i = 0 ∧ E c
      · obtain ⟨rfl, hc⟩ := hc
        exact Relation.ReflTransGen.trans
          (sameOrbit_symm mv hinv' _ (newE c hc)) (newE _ (E0 _ hc))
      · have hm : mv i c = M.move i c := by
          by_cases hi0 : i = 0
          · subst hi0; exact h0N c (fun h => hc ⟨rfl, h⟩)
          · exact hne i c hi0
        rw [← hm]
        exact Relation.ReflTransGen.single ⟨i, hi, rfl⟩
  · rintro ⟨s', hs'⟩
    have hs'' : ∀ i a, s' (mv i a) ≠ s' a := hs'
    have prop : (s' x = s x ↔ s' (M.move 0 x) = s (M.move 0 x)) := by
      refine rtg_invariant (fun a => s' a = s a) (fun c d hcd => ?_) hconn
      obtain ⟨i, rfl, hi⟩ := hcd
      have hm : mv i c = M.move i c := by
        by_cases hi0 : i = 0
        · subst hi0; exact h0N c (fun hc => hi ⟨rfl, (hE c).1 hc⟩)
        · exact hne i c hi0
      have a1 : s' (M.move i c) ≠ s' c := by rw [← hm]; exact hs'' i c
      exact bool_aux2 _ _ _ _ a1 (hs i c)
    have q1 : s' (M.move 2 x) ≠ s' x := by rw [← h2]; exact hs'' 2 x
    have q2 : s' (M.move 0 x) ≠ s' (M.move 2 x) := by
      have := hs'' 0 (M.move 2 x)
      rwa [h0E _ (E2 x hxE), inv 2] at this
    exact bool_aux3 _ _ _ _ _ _ prop q1 q2 (hs 2 x) (hs 0 x)

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1.H2 := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hc M hM horient
  by_cases hex : ∃ x, SameOrbit M.move {0, 1} x (M.move 2 x) ∧
      Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
        ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨ a = M.move 0 (M.move 2 x))))
        x (M.move 0 x)
  · obtain ⟨x, hface, hconn⟩ := hex
    obtain ⟨M', hv, hf, hno⟩ := twist M x hface horient hconn
    obtain ⟨vertex, face, hvx, hfx, hvc, hfc⟩ := hM
    exact ⟨M', ⟨vertex, face, fun a b => (hvx a b).trans (hv a b).symm,
      fun a b => (hfx a b).trans (hf a b).symm, hvc, hfc⟩, hno⟩
  · by_cases hsf : ∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)
    · exact h2 e n m hn hm d t hd ht hsd hst hc M hM horient hsf
        (fun x hx hcx => hex ⟨x, hx, hcx⟩)
    · exact h1 e n m hn hm d t hd ht hsd hst hc M hM horient (fun x hx => hsf ⟨x, hx⟩)

end OMA.R_arxiv_2008_00573_R1_H2_R1
