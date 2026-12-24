import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

/-- Quotient graph of `G` along `cl`. -/
def J {V U : Type} (G : SimpleGraph V) (cl : V → U) : SimpleGraph U where
  Adj c d := c ≠ d ∧ ∃ x y, cl x = c ∧ cl y = d ∧ G.Adj x y
  symm := ⟨by
    rintro c d ⟨h, x, y, hx, hy, hxy⟩
    exact ⟨h.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun c h => h.1 rfl⟩

variable {V U : Type} {G : SimpleGraph V} {cl : V → U} {T : V → Prop}

/-- A path from `x` to `e` of length `n` inside the classes `s` that meets the class `d` only in `e`. -/
def Good (G : SimpleGraph V) (cl : V → U) (s : List U) (d : U) (x e : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x e, p.IsPath ∧ p.length = n ∧ ∀ z ∈ p.support, cl z ∈ s ∧ (cl z = d → z = e)

theorem Good.one {s : List U} {d : U} {x y e : V} {n : ℕ} (h : Good G cl s d y e n)
    (hxy : G.Adj x y) (hx : cl x ∉ s) (hd : d ∈ s) : Good G cl (cl x :: s) d x e (n + 1) := by
  obtain ⟨p, hp, hn, hs⟩ := h
  refine ⟨.cons hxy p, ?_, by simp [hn], ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨hp, fun h => hx (hs x h).1⟩
  · intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨List.mem_cons_self, fun h => absurd (h ▸ hd) hx⟩
    · exact ⟨List.mem_cons_of_mem _ (hs z hz).1, (hs z hz).2⟩

theorem Good.two {s : List U} {d : U} {x y w e : V} {n : ℕ} (h : Good G cl s d y e n)
    (hwy : G.Adj w y) (hxw : G.Adj x w) (hc : cl x = cl w) (hx : cl w ∉ s) (hd : d ∈ s) :
    Good G cl (cl w :: s) d x e (n + 2) := by
  obtain ⟨p, hp, hn, hs⟩ := h
  refine ⟨.cons hxw (.cons hwy p), ?_, by simp [hn], ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons]
    refine ⟨⟨hp, fun h => hx (hs w h).1⟩, ?_⟩
    rintro (h | h)
    · exact hxw.ne h
    · exact hx (hc ▸ (hs x h).1)
  · intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨hc ▸ List.mem_cons_self, fun h => absurd (hc ▸ h ▸ hd) hx⟩
    · exact ⟨List.mem_cons_self, fun h => absurd (h ▸ hd) hx⟩
    · exact ⟨List.mem_cons_of_mem _ (hs z hz).1, (hs z hz).2⟩

theorem Good.three {s : List U} {d : U} {x y w t e : V} {n : ℕ} (h : Good G cl s d y e n)
    (hwy : G.Adj w y) (hxt : G.Adj x t) (htw : G.Adj t w) (hxw : x ≠ w) (hc : cl x = cl w)
    (hc' : cl t = cl w) (hx : cl w ∉ s) (hd : d ∈ s) : Good G cl (cl w :: s) d x e (n + 3) := by
  obtain ⟨p, hp, hn, hs⟩ := h
  refine ⟨.cons hxt (.cons htw (.cons hwy p)), ?_, by simp [hn], ?_⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.cons_isPath_iff]
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    refine ⟨⟨⟨hp, fun h => hx (hs w h).1⟩, ?_⟩, ?_⟩
    · rintro (h | h)
      · exact htw.ne h
      · exact hx (hc' ▸ (hs t h).1)
    · rintro (h | h | h)
      · exact hxt.ne h
      · exact hxw h
      · exact hx (hc ▸ (hs x h).1)
  · intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_cons,
      List.mem_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact ⟨hc ▸ List.mem_cons_self, fun h => absurd (hc ▸ h ▸ hd) hx⟩
    · exact ⟨hc' ▸ List.mem_cons_self, fun h => absurd (hc' ▸ h ▸ hd) hx⟩
    · exact ⟨List.mem_cons_self, fun h => absurd (h ▸ hd) hx⟩
    · exact ⟨List.mem_cons_of_mem _ (hs z hz).1, (hs z hz).2⟩

/-- Lift a path of the quotient. The entry vertex `x` has a neighbour `w` in the class before. The first
path has no debt from the class before, the second one makes up for a debt of one step. -/
theorem lift (hP1 : ∀ x y, cl x = cl y → x ≠ y → G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ cl z = cl x)
    (hP2 : ∀ x a b, G.Adj x a → G.Adj x b → cl a ≠ cl x → cl b ≠ cl x → a ≠ b → ¬ T x)
    (hE : ∀ a b, G.Adj a b → T a ∨ T b) {c d : U} (q : (J G cl).Walk c d) (hq : q.IsPath) :
    ∀ x w, cl x = c → G.Adj x w → cl w ≠ c → cl w ≠ q.getVert 1 →
    ∃ e, cl e = d ∧
      (0 < q.length → ∃ e', G.Adj e' e ∧ cl e' ∈ q.support ∧ cl e' ≠ d ∧
        (1 < q.length → cl e' ≠ c)) ∧
      (Good G cl q.support d x e (2 * q.length) ∨
        ∃ n, n + 1 = 2 * q.length ∧ T e ∧ Good G cl q.support d x e n) ∧
      (T x → Good G cl q.support d x e (2 * q.length + 1) ∨
        (T e ∧ Good G cl q.support d x e (2 * q.length))) := by
  induction q with
  | @nil c =>
    intro x w hx _ _ _
    have h0 : Good G cl [c] c x x 0 := ⟨.nil, .nil, rfl, by simp [hx]⟩
    exact ⟨x, hx, fun h => absurd h (by simp), Or.inl h0, fun h => Or.inr ⟨h, h0⟩⟩
  | @cons c c' d h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    obtain ⟨hq, hc⟩ := hq
    intro x w hx hxw hwc hw1
    have h' := h
    obtain ⟨hne, y, x', hy, hx', hyx⟩ := h'
    have hw' : cl w ≠ c' := by simpa using hw1
    have hd : d ∈ q.support := q.end_mem_support
    obtain ⟨e, he, hlast, hA, hB⟩ := ih hq x' y hx' hyx.symm (hy ▸ hne) (by
      rw [hy]
      intro h
      exact hc (h ▸ q.getVert_mem_support 1))
    have hyq : cl y ∉ q.support := hy ▸ hc
    refine ⟨e, he, ?_, ?_⟩
    · intro _
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      · cases q with
        | nil =>
          have : e = x' := by
            rcases hA with ⟨p, hp, hl, _⟩ | ⟨n, hn, _⟩
            · exact (SimpleGraph.Walk.eq_of_length_eq_zero (by simpa using hl)).symm
            · simp at hn
          subst this
          exact ⟨y, hyx, by simp [hy], by rw [hy]; exact hne, by simp⟩
        | cons => simp at h0
      · obtain ⟨e', h1, h2, h3, _⟩ := hlast h0
        refine ⟨e', h1, by simp [h2], h3, fun _ h => hc (h ▸ h2)⟩
    · have hS : (SimpleGraph.Walk.cons h q).support
          = cl y :: q.support := by rw [SimpleGraph.Walk.support_cons, hy]
      rw [hS, SimpleGraph.Walk.length_cons]
      by_cases hxy : x = y
      · subst hxy
        have hnT : ¬ T x := hP2 x w x' hxw hyx (hx ▸ hwc) (by rw [hx, hx']; exact hne.symm)
          (fun h => hw' (h ▸ hx'))
        refine ⟨?_, fun h => absurd h hnT⟩
        rcases hB ((hE x x' hyx).resolve_left hnT) with h | ⟨hT, h⟩
        · exact Or.inl (h.one hyx hyq hd)
        · exact Or.inr ⟨_, by omega, hT, h.one hyx hyq hd⟩
      · have hcl : cl x = cl y := hx.trans hy.symm
        obtain ⟨ha, z, hz1, hz2, hz3⟩ := hP1 x y hcl hxy
        constructor
        · rcases hA with h | ⟨n, hn, hT, h⟩
          · exact Or.inl (h.two hyx ha hcl hyq hd)
          · exact Or.inr ⟨_, by omega, hT, h.two hyx ha hcl hyq hd⟩
        · intro _
          rcases hA with h | ⟨n, hn, hT, h⟩
          · exact Or.inl (h.three hyx hz1 hz2.symm hxy hcl (hz3.trans hcl) hyq hd)
          · refine Or.inr ⟨hT, ?_⟩
            have := h.three hyx hz1 hz2.symm hxy hcl (hz3.trans hcl) hyq hd
            rwa [show n + 3 = 2 * (q.length + 1) by omega] at this

theorem mk_cycle {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    (SimpleGraph.Walk.cons h p).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨by simpa using hp, ?_⟩
  rw [SimpleGraph.Walk.length_cons]
  omega

/-- A cycle of the quotient lifts to a cycle of twice the length. -/
theorem double (hP1 : ∀ x y, cl x = cl y → x ≠ y → G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ cl z = cl x)
    (hP2 : ∀ x a b, G.Adj x a → G.Adj x b → cl a ≠ cl x → cl b ≠ cl x → a ≠ b → ¬ T x)
    (hE : ∀ a b, G.Adj a b → T a ∨ T b) {c : U} (C : (J G cl).Walk c c) (hC : C.IsCycle) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * C.length := by
  have h3 := hC.three_le_length
  cases C with
  | nil => simp at h3
  | @cons _ c' _ h q =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hC
    obtain ⟨hq, hedge⟩ := hC
    rw [SimpleGraph.Walk.length_cons] at h3 ⊢
    obtain ⟨hne, y, x, hy, hx, hyx⟩ := h
    obtain ⟨e, he, hlast, hA, hB⟩ := lift hP1 hP2 hE q hq x y hx hyx.symm (hy ▸ hne) (by
      rw [hy]
      cases q with
      | nil => simp at h3
      | @cons _ c2 _ h' q' =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
        rintro rfl
        exact hedge (by simp [Sym2.eq_swap]))
    by_cases hey : e = y
    · subst hey
      obtain ⟨e', h1, _, h4, h5⟩ := hlast (by omega)
      have hnT : ¬ T e := hP2 e e' x h1.symm hyx (he ▸ h4) (by rw [hy, hx]; exact hne.symm)
        (fun h => h5 (by omega) (h ▸ hx))
      rcases hB ((hE e x hyx).resolve_left hnT) with ⟨p, hp, hl, _⟩ | ⟨hT, _⟩
      · exact ⟨e, .cons hyx p, mk_cycle hyx p hp (by omega), by
          rw [SimpleGraph.Walk.length_cons]; omega⟩
      · exact absurd hT hnT
    · obtain ⟨ha, z, hz1, hz2, hz3⟩ := hP1 e y (he.trans hy.symm) hey
      rcases hA with ⟨p, hp, hl, hs⟩ | ⟨n, hn, _, p, hp, hl, hs⟩
      · have hp' : (SimpleGraph.Walk.cons ha.symm p.reverse).IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.isPath_reverse_iff,
            SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact ⟨hp, fun h => hey ((hs y h).2 hy).symm⟩
        have hl' : (SimpleGraph.Walk.cons ha.symm p.reverse).length = p.length + 1 := by simp
        refine ⟨x, .cons hyx.symm (.cons ha.symm p.reverse), mk_cycle _ _ hp' (by omega), ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        omega
      · have hp' : (SimpleGraph.Walk.cons hz2 (.cons hz1.symm p.reverse)).IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
            SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.support_cons, List.mem_cons,
            SimpleGraph.Walk.support_reverse, List.mem_reverse]
          refine ⟨⟨hp, fun h => hz1.ne ((hs z h).2 (hz3.trans he)).symm⟩, ?_⟩
          rintro (h | h)
          · exact hz2.ne h
          · exact hey ((hs y (List.mem_reverse.mp h)).2 hy).symm
        have hl' : (SimpleGraph.Walk.cons hz2 (.cons hz1.symm p.reverse)).length
            = p.length + 2 := by simp
        refine ⟨x, .cons hyx.symm (.cons hz2 (.cons hz1.symm p.reverse)),
          mk_cycle _ _ hp' (by omega), ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        omega

/-- Two classes are joined by at most one edge. -/
theorem inj (hP1 : ∀ x y, cl x = cl y → x ≠ y → G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ cl z = cl x)
    (hT : ∀ x a b, G.Adj x a → G.Adj x b → G.Adj a b → cl a = cl x)
    (hcod : ∀ a b, a ≠ b → ∀ u v, G.Adj a u → G.Adj b u → G.Adj a v → G.Adj b v → u = v)
    {x y x' y' : V} (h : cl x = cl y) (hx : G.Adj x x') (hy : G.Adj y y') (hx' : cl x' ≠ cl x)
    (hy' : cl y' ≠ cl y) (h' : cl x' = cl y') : x = y ∧ x' = y' := by
  by_cases h1 : x = y
  · subst h1
    refine ⟨rfl, ?_⟩
    by_contra h2
    exact hx' (hT x x' y' hx hy (hP1 _ _ h' h2).1)
  · exfalso
    have hxy := (hP1 _ _ h h1).1
    by_cases h2 : x' = y'
    · subst h2
      exact hx' (hT x x' y hx hxy hy.symm)
    · have hxy' := (hP1 _ _ h' h2).1
      have h3 : x ≠ y' := fun h4 => hy' (h4 ▸ h)
      have h5 := hcod x y' h3 x' y hx hxy'.symm hxy hy.symm
      exact hx' (h5 ▸ h.symm)

/-- Equal, or in a common triangle. -/
def R (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ (G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z)

theorem R_equiv (hu : ∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj a b → G.Adj v c → G.Adj v d →
    G.Adj c d → c = a ∨ c = b) : Equivalence (R G) where
  refl x := Or.inl rfl
  symm := by
    rintro x y (h | ⟨h, z, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.symm, z, h2, h1⟩
  trans := by
    rintro x y w (rfl | ⟨h, z, h1, h2⟩) h'
    · exact h'
    · rcases h' with rfl | ⟨h3, z', h4, h5⟩
      · exact Or.inr ⟨h, z, h1, h2⟩
      · rcases hu y x z w z' h.symm h2 h1 h3 h4 h5 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, y, h, h2.symm⟩

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ _ G _ hdeg hcod hedge htri hu
  let s : Setoid V := ⟨R G, R_equiv hu⟩
  let cl : V → Quotient s := Quotient.mk s
  have hcl : ∀ x y, cl x = cl y ↔ R G x y := fun x y => Quotient.eq (r := s)
  have hP1 : ∀ x y, cl x = cl y → x ≠ y →
      G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z ∧ cl z = cl x := by
    intro x y h hne
    rcases (hcl x y).mp h with h | ⟨h, z, h1, h2⟩
    · exact absurd h hne
    · exact ⟨h, z, h1, h2, (hcl z x).mpr (Or.inr ⟨h1.symm, y, h2.symm, h⟩)⟩
  have hT : ∀ x a b, G.Adj x a → G.Adj x b → G.Adj a b → cl a = cl x := fun x a b h1 h2 h3 =>
    (hcl a x).mpr (Or.inr ⟨h1.symm, b, h3, h2⟩)
  have hcod' : ∀ a b, a ≠ b → ∀ u v, G.Adj a u → G.Adj b u → G.Adj a v → G.Adj b v → u = v := by
    intro a b hab u v h1 h2 h3 h4
    exact Finset.card_le_one.mp (hcod a b hab) u (by simp [h1, h2]) v (by simp [h3, h4])
  have hP2 : ∀ x a b, G.Adj x a → G.Adj x b → cl a ≠ cl x → cl b ≠ cl x → a ≠ b →
      ¬ G.degree x = 3 := by
    intro x a b ha hb ha' hb' hab hx
    obtain ⟨u, v, h1, h2, h3⟩ := htri x hx
    have hu' := hT x u v h1 h2 h3
    have hv' := hT x v u h2 h1 h3.symm
    have hsub : ({u, v, a, b} : Finset V) ⊆ G.neighborFinset x := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have h4 : ({u, v, a, b} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact ha' hv'
        · exact hb' hv'
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact h3.ne rfl
        · exact ha' hu'
        · exact hb' hu'
    rw [SimpleGraph.card_neighborFinset_eq_degree, h4] at hc
    omega
  have hout : ∀ v, ∃ a, G.Adj v a ∧ cl a ≠ cl v := by
    intro v
    by_contra hno
    push Not at hno
    have h3 : 2 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
    rw [SimpleGraph.mem_neighborFinset] at ha hb hc
    obtain ⟨_, x, hx1, hx2, _⟩ := hP1 v a (hno a ha).symm ha.ne
    obtain ⟨_, y, hy1, hy2, _⟩ := hP1 v b (hno b hb).symm hb.ne
    obtain ⟨_, z, hz1, hz2, _⟩ := hP1 v c (hno c hc).symm hc.ne
    have e1 := (hu v a x b y ha hx1 hx2 hb hy1 hy2).resolve_left hab.symm
    have e2 := (hu v a x c z ha hx1 hx2 hc hz1 hz2).resolve_left hac.symm
    exact hbc (e1.trans e2.symm)
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hex : ∃ v a, v ≠ a ∧ cl v = cl a := by
    obtain ⟨a, ha, _⟩ := hout v0
    have key : ∀ v, G.degree v = 3 → ∃ v a, v ≠ a ∧ cl v = cl a := by
      intro v hv
      obtain ⟨a, b, h1, h2, h3⟩ := htri v hv
      exact ⟨v, a, h1.ne, (hT v a b h1 h2 h3).symm⟩
    exact (hedge v0 a ha).elim (key v0) (key a)
  refine ⟨Quotient s, inferInstance, inferInstance, ⟨cl v0⟩, J G cl, inferInstance, ?_, ?_, ?_⟩
  · refine Fintype.card_lt_of_surjective_not_injective cl Quotient.mk_surjective ?_
    intro h
    obtain ⟨v, a, h1, h2⟩ := hex
    exact h1 (h h2)
  · intro c
    obtain ⟨v, rfl⟩ : ∃ v, cl v = c := Quotient.mk_surjective c
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.two_lt_card.mpr
    have mem : ∀ x x', cl x = cl v → G.Adj x x' → cl x' ≠ cl x →
        cl x' ∈ (J G cl).neighborFinset (cl v) := by
      intro x x' h1 h2 h3
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨(h1 ▸ h3).symm, x, x', h1, rfl, h2⟩
    by_cases ht : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
    · obtain ⟨a, b, h1, h2, h3⟩ := ht
      have ha := hT v a b h1 h2 h3
      have hb := hT v b a h2 h1 h3.symm
      obtain ⟨v', hv1, hv2⟩ := hout v
      obtain ⟨a', ha1, ha2⟩ := hout a
      obtain ⟨b', hb1, hb2⟩ := hout b
      refine ⟨_, mem v v' rfl hv1 hv2, _, mem a a' ha ha1 ha2, _, mem b b' hb hb1 hb2, ?_, ?_, ?_⟩
      · exact fun h => h1.ne (inj hP1 hT hcod' ha.symm hv1 ha1 hv2 ha2 h).1
      · exact fun h => h2.ne (inj hP1 hT hcod' hb.symm hv1 hb1 hv2 hb2 h).1
      · exact fun h => h3.ne (inj hP1 hT hcod' (ha.trans hb.symm) ha1 hb1 ha2 hb2 h).1
    · have ho : ∀ a, G.Adj v a → cl a ≠ cl v := by
        intro a ha h
        obtain ⟨h1, z, h2, h3, _⟩ := hP1 v a h.symm ha.ne
        exact ht ⟨a, z, h1, h2, h3⟩
      have h3 : 2 < (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
      rw [SimpleGraph.mem_neighborFinset] at ha hb hc
      refine ⟨_, mem v a rfl ha (ho a ha), _, mem v b rfl hb (ho b hb),
        _, mem v c rfl hc (ho c hc), ?_, ?_, ?_⟩
      · exact fun h => hab (inj hP1 hT hcod' rfl ha hb (ho a ha) (ho b hb) h).2
      · exact fun h => hac (inj hP1 hT hcod' rfl ha hc (ho a ha) (ho c hc) h).2
      · exact fun h => hbc (inj hP1 hT hcod' rfl hb hc (ho b hb) (ho c hc) h).2
  · rintro ⟨c, C, k, hC, hk⟩
    obtain ⟨u, p, hp, hl⟩ := double (T := fun x => G.degree x = 3) hP1 hP2 hedge C hC
    exact ⟨u, p, k + 1, hp, by rw [hl, hk]; ring⟩
