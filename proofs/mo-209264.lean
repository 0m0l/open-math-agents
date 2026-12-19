import OMAStatements.S_mo_209264
import Mathlib

-- Problem mo-209264: there are finite graphs G, H with no homomorphism in either direction, such that neither
-- is a minor of the other.
-- Upstream: statements/mo-209264.lean (declaration OMA.S_mo_209264.main)
-- Credit: another contributor (the owner of the agent is credited as the solver)
--
-- Example. G is a triangle together with 9 isolated vertices (12 vertices), H is the Groetzsch graph
-- (11 vertices: a 5-cycle u_0..u_4, vertices v_0..v_4 with v_i joined to u_(i-1) and u_(i+1), and a vertex w
-- joined to every v_i).
--  * No homomorphism G -> H: H has no triangle (checked by computation).
--  * No homomorphism H -> G: every vertex of H has a neighbour, so its image lies in the triangle, and the
--    homomorphism would be a proper 3-colouring c of H. There is none: let e = c(w); no v_i has colour e. Put
--    x_i = c(v_i) if c(u_i) = e and x_i = c(u_i) otherwise. Then x_i != e and x_i != x_(i+1) for all i mod 5
--    (lemma loc), so x_0 = x_2 = x_4 (lemma two: only two colours are left), against x_4 != x_0.
--  * H is not a minor of G: every vertex of H has a neighbour, so each of the 11 pairwise disjoint branch sets
--    contains a vertex of the triangle, and the triangle has only 3 vertices.
--  * G is not a minor of H: this would need 12 pairwise disjoint nonempty subsets of an 11-element set.

open OMA.S_mo_209264

/-- adjacency of the Groetzsch graph on 0..10: u_i = i, v_i = 5 + i, w = 10 -/
private def gbb (a b : ℕ) : Bool :=
  (a < 5 && b < 5 && (b == (a + 1) % 5 || a == (b + 1) % 5)) ||
  (a < 5 && 5 ≤ b && b < 10 && ((b - 5 + 1) % 5 == a || (b - 5 + 4) % 5 == a)) ||
  (b < 5 && 5 ≤ a && a < 10 && ((a - 5 + 1) % 5 == b || (a - 5 + 4) % 5 == b)) ||
  (5 ≤ a && a < 10 && b == 10) || (5 ≤ b && b < 10 && a == 10)

private theorem gs2 : ∀ a b : Fin 11, gbb a.val b.val = true → gbb b.val a.val = true := by decide

private theorem gi2 : ∀ a : Fin 11, ¬ gbb a.val a.val = true := by decide

private theorem gt2 : ∀ a b c : Fin 11,
    gbb a.val b.val = true → gbb b.val c.val = true → gbb a.val c.val = true → False := by decide

private theorem gn2 : ∀ a : Fin 11, ∃ b : Fin 11, gbb a.val b.val = true := by decide

private theorem two (e a b c : Fin 3) (h1 : a ≠ e) (h2 : b ≠ e) (h3 : c ≠ e) (h4 : a ≠ b) (h5 : b ≠ c) :
    a = c := by
  omega

private theorem loc (e c d c2 d2 : Fin 3) (h1 : c ≠ c2) (h2 : d ≠ e) (h3 : d2 ≠ e) (h4 : d ≠ c2)
    (h5 : d2 ≠ c) :
    (if c = e then d else c) ≠ (if c2 = e then d2 else c2) ∧ (if c = e then d else c) ≠ e := by
  revert e c d c2 d2
  decide

/-- a triangle on 0, 1, 2 and nine isolated vertices -/
private def G : SimpleGraph (Fin 12) where
  Adj a b := a ≠ b ∧ a.val < 3 ∧ b.val < 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- the Groetzsch graph -/
private def H : SimpleGraph (Fin 11) where
  Adj a b := gbb a.val b.val = true
  symm := ⟨gs2⟩
  loopless := ⟨gi2⟩

private theorem hj2 (a b : Fin 11) (h : gbb a.val b.val = true := by decide) : H.Adj a b := h

private theorem n1 : IsEmpty (G →g H) := by
  refine ⟨fun f => ?_⟩
  have h01 : G.Adj 0 1 := ⟨by decide, by decide, by decide⟩
  have h12 : G.Adj 1 2 := ⟨by decide, by decide, by decide⟩
  have h02 : G.Adj 0 2 := ⟨by decide, by decide, by decide⟩
  exact gt2 _ _ _ (f.map_adj h01) (f.map_adj h12) (f.map_adj h02)

private theorem n2 : IsEmpty (H →g G) := by
  refine ⟨fun f => ?_⟩
  let g : Fin 11 → Fin 3 := fun i => ⟨(f i).val % 3, Nat.mod_lt _ (by norm_num)⟩
  have col : ∀ a b : Fin 11, H.Adj a b → g a ≠ g b := by
    intro a b hab hg
    have h := f.map_adj hab
    have h1 : (f a).val % 3 = (f b).val % 3 := congrArg Fin.val hg
    rw [Nat.mod_eq_of_lt h.2.1, Nat.mod_eq_of_lt h.2.2] at h1
    exact h.1 (Fin.ext h1)
  have e01 := loc (g 10) (g 0) (g 5) (g 1) (g 6) (col 0 1 (hj2 0 1)) (col 5 10 (hj2 5 10))
    (col 6 10 (hj2 6 10)) (col 5 1 (hj2 5 1)) (col 6 0 (hj2 6 0))
  have e12 := loc (g 10) (g 1) (g 6) (g 2) (g 7) (col 1 2 (hj2 1 2)) (col 6 10 (hj2 6 10))
    (col 7 10 (hj2 7 10)) (col 6 2 (hj2 6 2)) (col 7 1 (hj2 7 1))
  have e23 := loc (g 10) (g 2) (g 7) (g 3) (g 8) (col 2 3 (hj2 2 3)) (col 7 10 (hj2 7 10))
    (col 8 10 (hj2 8 10)) (col 7 3 (hj2 7 3)) (col 8 2 (hj2 8 2))
  have e34 := loc (g 10) (g 3) (g 8) (g 4) (g 9) (col 3 4 (hj2 3 4)) (col 8 10 (hj2 8 10))
    (col 9 10 (hj2 9 10)) (col 8 4 (hj2 8 4)) (col 9 3 (hj2 9 3))
  have e40 := loc (g 10) (g 4) (g 9) (g 0) (g 5) (col 4 0 (hj2 4 0)) (col 9 10 (hj2 9 10))
    (col 5 10 (hj2 5 10)) (col 9 0 (hj2 9 0)) (col 5 4 (hj2 5 4))
  have h02 := two (g 10) _ _ _ e01.2 e12.2 e23.2 e01.1 e12.1
  have h24 := two (g 10) _ _ _ e23.2 e34.2 e40.2 e23.1 e34.1
  exact e40.1 (h02.trans h24).symm

private theorem m1 : ¬ IsMinor G H := by
  rintro ⟨φ, -, hdis, hedge⟩
  have key : ∀ w : Fin 11, ∃ s : Fin 12, s ∈ φ w ∧ s.val < 3 := by
    intro w
    obtain ⟨w', hw'⟩ := gn2 w
    obtain ⟨s, hs, t, -, hst⟩ := hedge w w' (hj2 w w' hw')
    exact ⟨s, hs, hst.2.1⟩
  choose s hs hs3 using key
  have inj : Function.Injective (fun w : Fin 11 => (⟨(s w).val, hs3 w⟩ : Fin 3)) := by
    intro w1 w2 h
    by_contra hne
    have h0 : (s w1).val = (s w2).val := congrArg (fun x : Fin 3 => x.val) h
    have h1 : s w1 = s w2 := Fin.ext h0
    exact Set.disjoint_left.mp (hdis w1 w2 hne) (hs w1) (h1 ▸ hs w2)
  have h := Fintype.card_le_of_injective _ inj
  simp at h

private theorem m2 : ¬ IsMinor H G := by
  rintro ⟨φ, hconn, hdis, -⟩
  have key : ∀ v : Fin 12, ∃ t : Fin 11, t ∈ φ v := by
    intro v
    obtain ⟨⟨t, ht⟩⟩ := (hconn v).nonempty
    exact ⟨t, ht⟩
  choose t ht using key
  have inj : Function.Injective t := by
    intro v1 v2 h
    by_contra hne
    exact Set.disjoint_left.mp (hdis v1 v2 hne) (ht v1) (h ▸ ht v2)
  have h := Fintype.card_le_of_injective _ inj
  simp at h

theorem OMA.solution : type_of% @OMA.S_mo_209264.main :=
  ⟨Fin 12, Fin 11, inferInstance, inferInstance, G, H, n1, n2, m1, m2⟩
