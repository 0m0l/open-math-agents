import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1
import Mathlib

/-!
High red degree and the 2-core suffice. If a red neighborhood contains a
four-cycle, its center and that cycle give the forbidden H5. Large red
neighborhoods can therefore use the known Ramsey size-linearity of C4
(Erdos, Faudree, Rousseau and Schelp, 1993, Theorem 4). Otherwise the red
maximum degree is at most half the host order. In that case, after embedding
a minimum-degree-two subgraph, vertices deleted during leaf pruning can be
added back greedily: each has at most one previously embedded neighbor,
and the forbidden images occupy less than the host order.
-/

namespace OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- Known cycle case, allowing any finite host with sufficiently many vertices. -/
def H1 : Prop := ∃ B : ℕ, 1 ≤ B ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
  (∀ v, ∃ w, H.Adj v w) →
  ∀ (V : Type) [Fintype V] (C : SimpleGraph V),
    B * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ Fintype.card V →
    (¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0)) →
    ∃ g : Fin n → V, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v)

/-- The genuinely open case: the source subgraph has minimum degree at least
two, and the H5-free host has red maximum degree at most half its order.
The number of edges in the original isolate-free graph provides the budget. -/
def H2 : Prop := ∃ B : ℕ, 1 ≤ B ∧ ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
  (∀ v, ∃ w, H.Adj v w) →
  ∀ (N : ℕ) (C : SimpleGraph (Fin N)), 0 < N →
    B * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ N →
    (¬ ∃ v : Fin 5 → Fin N, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)) →
    (∀ v : Fin N, 2 * (Finset.univ.filter (C.Adj v)).card ≤ N) →
    ∀ S : Finset (Fin n), (∀ u ∈ S, 2 ≤ (S.filter (H.Adj u)).card) →
      ∃ g : Fin n → Fin N, Set.InjOn g S ∧
        ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v)

theorem vertices_twice {n : ℕ} (H : SimpleGraph (Fin n))
    (hH : ∀ v, ∃ w, H.Adj v w) :
    n ≤ 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  classical
  choose f hf using hH
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  let D := Finset.univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)
  have hD : D ⊆ E ∪ E.image Prod.swap := by
    intro p hp
    have hpa : H.Adj p.1 p.2 := by simpa [D] using hp
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Finset.mem_union_left _ (by simp [E,hlt,hpa])
    · exact False.elim (H.irrefl (heq ▸ hpa))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.swap,by simp [E,hgt,hpa.symm],Prod.swap_swap _⟩)
  have hcard : n ≤ D.card := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ D.card := Finset.card_le_card_of_injOn (fun v => (v,f v))
        (by intro v hv; simp [D,hf]) (by intro u hu v hv heq; exact congrArg Prod.fst heq)
  calc
    n ≤ D.card := hcard
    _ ≤ (E ∪ E.image Prod.swap).card := Finset.card_le_card hD
    _ ≤ E.card + (E.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ 2 * E.card := by have := Finset.card_image_le (s := E) (f := Prod.swap); omega

theorem pruning {n N : ℕ} (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (hN : 2*n < N) (hdeg : ∀ v : Fin N, 2*(Finset.univ.filter (C.Adj v)).card ≤ N)
    (hcore : ∀ S : Finset (Fin n), (∀ u ∈ S, 2 ≤ (S.filter (H.Adj u)).card) →
       ∃ g : Fin n → Fin N, Set.InjOn g S ∧
         ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v)) :
    ∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v) := by
  classical
  have allS (S : Finset (Fin n)) : ∃ g : Fin n → Fin N, Set.InjOn g S ∧
         ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases h : ∀ u ∈ S, 2 ≤ (S.filter (H.Adj u)).card
      · exact hcore S h
      · push Not at h
        obtain ⟨u,hu,hlt⟩ := h
        let U := S.erase u
        obtain ⟨g,hgi,hgp⟩ := ih U (Finset.erase_ssubset hu)
        let B := U.filter (H.Adj u)
        have hB : B.card ≤ 1 := by
          have := Finset.card_le_card (show B ⊆ S.filter (H.Adj u) from
            Finset.filter_subset_filter _ (Finset.erase_subset _ _))
          omega
        let F : Finset (Fin N) := U.image g ∪ B.biUnion (fun v => Finset.univ.filter (C.Adj (g v)))
        have hF : F.card < N := by
          have hcard1 : (U.image g).card ≤ n := Finset.card_image_le.trans (by simpa using U.card_le_univ)
          have hcard2 : 2*(B.biUnion (fun v => Finset.univ.filter (C.Adj (g v)))).card ≤ N := by
            rcases Finset.card_le_one.mp hB with h
            by_cases hne : B.Nonempty
            · obtain ⟨v,hv⟩ := hne
              have hb : B = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => h w hw v hv⟩
              simp [hb,hdeg]
            · have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              simp [hb]
          have := Finset.card_union_le (U.image g) (B.biUnion (fun v => Finset.univ.filter (C.Adj (g v))))
          change F.card ≤ _ at this
          omega
        obtain ⟨x,hx⟩ : ∃ x : Fin N, x ∉ F := by
          by_contra! bad
          have hFu : F = Finset.univ := Finset.eq_univ_of_forall bad
          simp [hFu] at hF
        have hU (v : Fin n) (hv : v ∈ S) (hvu : v ≠ u) : v ∈ U := Finset.mem_erase.mpr ⟨hvu,hv⟩
        have hx1 (v : Fin n) (hv : v ∈ U) : x ≠ g v := by
          intro heq; apply hx
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,heq.symm⟩)
        have hx2 (v : Fin n) (hv : v ∈ U) (ha : H.Adj u v) : ¬ C.Adj (g v) x := by
          intro hc; apply hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩,by simp [hc]⟩)
        let g' : Fin n → Fin N := fun v => if v=u then x else g v
        refine ⟨g', ?_, ?_⟩
        · intro a ha b hb eq
          change a ∈ S at ha
          change b ∈ S at hb
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · exact h₁.trans h₂.symm
          · exact False.elim (hx1 b (hU b hb h₂) (by simpa [g',h₁,h₂] using eq))
          · exact False.elim (hx1 a (hU a ha h₁) (by simpa [g',h₁,h₂] using eq.symm))
          · exact hgi (hU a ha h₁) (hU b hb h₂) (by simpa [g',h₁,h₂] using eq)
        · intro a ha b hb hab
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · subst a; subst b; exact False.elim (H.irrefl hab)
          · subst a
            simpa [g',h₂,C.adj_comm] using hx2 b (hU b hb h₂) hab
          · subst b
            simpa [g',h₁] using hx2 a (hU a ha h₁) hab.symm
          · simpa [g',h₁,h₂] using hgp a (hU a ha h₁) b (hU b hb h₂) hab
  obtain ⟨g,hgi,hgp⟩ := allS Finset.univ
  exact ⟨g,by simpa using hgi,fun u v h => hgp u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩

theorem neighborhood_C4_free {V : Type} (C : SimpleGraph V)
    (hfree : ¬ ∃ v : Fin 5 → V, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3))
    (w : V) :
    ¬ ∃ v : Fin 4 → {x : V // C.Adj w x}, Function.Injective v ∧
      C.Adj (v 0).val (v 1).val ∧ C.Adj (v 1).val (v 2).val ∧
      C.Adj (v 2).val (v 3).val ∧ C.Adj (v 3).val (v 0).val := by
  rintro ⟨v, hv, h01,h12,h23,h30⟩
  apply hfree
  let z : Fin 5 → V := ![(v 0).val,w,(v 1).val,(v 2).val,(v 3).val]
  have hww (i : Fin 4) : w ≠ (v i).val := by
    intro h
    exact C.irrefl (h.symm ▸ (v i).property)
  have hneq (i j : Fin 4) (h : i ≠ j) : (v i).val ≠ (v j).val := by
    intro he
    exact h (hv (Subtype.ext he))
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hh
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals exfalso
    all_goals simp [z] at hh
    all_goals first
      | exact hww _ hh
      | exact hww _ hh.symm
      | exact hneq _ _ (by decide) hh
  · exact (v 0).property.symm
  · exact (v 1).property
  · exact h12
  · exact h23
  · exact h30
  · exact h01
  · exact (v 2).property

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_iii_R1.H2 := by
  classical
  rintro ⟨B₁,hB₁,h₁⟩ ⟨B₂,hB₂,h₂⟩
  refine ⟨2*B₁+B₂+5,by omega,?_⟩
  intro n H hH C
  let m := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  let N := (2*B₁+B₂+5)*m
  have hnm : n ≤ 2*m := vertices_twice H hH
  by_cases hm : m = 0
  · have hn : n=0 := by omega
    subst n
    exact Or.inr ⟨Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩
  change SimpleGraph (Fin N) at C
  have hN : 2*n < N := by
    have h5 : 5*m ≤ N := Nat.mul_le_mul_right m (by omega : 5 ≤ 2*B₁+B₂+5)
    omega
  have hN₁ : 2*(B₁*m) ≤ N := by dsimp [N]; nlinarith
  have hN₂ : B₂*m ≤ N := by dsimp [N]; nlinarith
  by_cases hr : ∃ v : Fin 5 → Fin N, Function.Injective v ∧
      C.Adj (v 0) (v 1) ∧ C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧
      C.Adj (v 3) (v 4) ∧ C.Adj (v 4) (v 0) ∧ C.Adj (v 0) (v 2) ∧ C.Adj (v 1) (v 3)
  · exact Or.inl hr
  right
  by_cases hd : ∀ v : Fin N, 2 * (Finset.univ.filter (C.Adj v)).card ≤ N
  · exact pruning H C hN hd (h₂ n H hH N C (by omega) hN₂ hr hd)
  · push Not at hd
    obtain ⟨w,hw⟩ := hd
    let W := {v : Fin N // C.Adj w v}
    let D : SimpleGraph W := C.comap Subtype.val
    have hW : B₁*m ≤ Fintype.card W := by
      have hcard : Fintype.card W = (Finset.univ.filter (C.Adj w)).card := by
        simpa [W] using (Fintype.card_subtype (C.Adj w))
      omega
    obtain ⟨g,hgi,hgp⟩ := h₁ n H hH W D hW (neighborhood_C4_free C hr w)
    exact ⟨fun u => (g u).val,fun u v h => hgi (Subtype.ext h),hgp⟩

end OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1
