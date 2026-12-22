import OMAReductions.R_opg_universal_steiner_triple_systems_R1

-- Step opg-universal-steiner-triple-systems.R1.H2: hypothesis H2 of reduction opg-universal-steiner-triple-systems.R1
-- Credit: @vadimloginov
-- H2 := ∀ n ∈ {n : ℕ | HasUniversalSystem n}, 13 ≤ n
-- Proof. An STS gives a Steiner quasigroup t (t a a = a, t a b = t b a, t a (t a b) = b).
-- Fixed-point counting (t a is an involution with one fixed point; (x, y) ↦ (y, t x y) is
-- a fixed-point-free 3-cycle on ordered pairs) gives n odd and 3 ∣ n (n - 1).
-- The 12-vertex cubic graph GG = K_{3,3} with a subdivided edge, joined by a bridge to K_4
-- with a subdivided edge, admits no coloring: the K_{3,3} part forces a 3 x 3 array whose
-- rows and columns are blocks but whose corner has two distinct values, and congruence
-- closure shows that such an array always contains 10 distinct points. So 10 ≤ n ≤ 12,
-- which contradicts the counting conditions.

namespace UST

open OMA.S_opg_universal_steiner_triple_systems

theorem lnf {α : Type*} (t : α → α → α) (hid : ∀ a, t a a = a) (hcomm : ∀ a b, t a b = t b a)
    (hinv : ∀ a b, t a (t a b) = b) {a b c : α} (h : t a b = c) (hab : a ≠ b) :
    t b a = c ∧ t a c = b ∧ t c a = b ∧ t b c = a ∧ t c b = a ∧ a ≠ c ∧ b ≠ c := by
  have e1 : t b a = c := by rw [hcomm]; exact h
  have e2 : t a c = b := by rw [← h, hinv]
  have e4 : t b c = a := by rw [← e1, hinv]
  refine ⟨e1, e2, by rw [hcomm]; exact e2, e4, by rw [hcomm]; exact e4, ?_, ?_⟩
  · rintro rfl
    exact hab (by rw [← e2, hid])
  · rintro rfl
    exact hab (by rw [← e4, hid])

theorem core {α : Type*} (t : α → α → α) (hid : ∀ a, t a a = a) (hcomm : ∀ a b, t a b = t b a)
    (hinv : ∀ a b, t a (t a b) = b) (x y c12 c13 c21 c22 c23 c31 c32 c33 : α)
    (hxy : x ≠ y)
    (r1 : t x c12 = c13) (r1n : x ≠ c12)
    (r2 : t c21 c22 = c23) (r2n : c21 ≠ c22)
    (r3 : t c31 c32 = c33) (r3n : c31 ≠ c32)
    (k1 : t y c21 = c31) (k1n : y ≠ c21)
    (k2 : t c12 c22 = c32) (k2n : c12 ≠ c22)
    (k3 : t c13 c23 = c33) (k3n : c13 ≠ c23) :
    ∃ f : Fin 10 → α, Function.Injective f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lnf t hid hcomm hinv r1 r1n
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := lnf t hid hcomm hinv r2 r2n
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := lnf t hid hcomm hinv r3 r3n
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := lnf t hid hcomm hinv k1 k1n
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := lnf t hid hcomm hinv k2 k2n
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := lnf t hid hcomm hinv k3 k3n
  by_cases q1 : y = c12
  · have hz : y ≠ c23 := by grind
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := lnf t hid hcomm hinv (rfl : t y c23 = t y c23) hz
    refine ⟨![x, y, c13, c21, c22, c23, c31, c32, c33, t y c23], ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind
  by_cases q2 : y = c13
  · have hz : y ≠ c22 := by grind
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := lnf t hid hcomm hinv (rfl : t y c22 = t y c22) hz
    refine ⟨![x, y, c12, c21, c22, c23, c31, c32, c33, t y c22], ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind
  by_cases q3 : x = c21
  · have hz : x ≠ c32 := by grind
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := lnf t hid hcomm hinv (rfl : t x c32 = t x c32) hz
    refine ⟨![x, y, c12, c13, c22, c23, c31, c32, c33, t x c32], ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind
  by_cases q4 : x = c31
  · have hz : x ≠ c22 := by grind
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := lnf t hid hcomm hinv (rfl : t x c22 = t x c22) hz
    refine ⟨![x, y, c12, c13, c21, c22, c23, c32, c33, t x c22], ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind
  refine ⟨![x, y, c12, c13, c21, c22, c23, c31, c32, c33], ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind


/-! Counting: a Steiner quasigroup on a finite set has odd order and `3 ∣ n (n - 1)`. -/

theorem card_odd {α : Type*} [Fintype α] [DecidableEq α] (t : α → α → α)
    (hid : ∀ a, t a a = a) (hcomm : ∀ a b, t a b = t b a)
    (hinv : ∀ a b, t a (t a b) = b) (a : α) : Fintype.card α % 2 = 1 := by
  let f : Function.End α := t a
  have hf : f ^ 2 ^ 1 = 1 := by
    funext x
    show t a (t a x) = x
    exact hinv a x
  have h := @Equiv.Perm.card_fixedPoints_modEq α _ _ f 2 1 ⟨Nat.prime_two⟩ hf
  have h1 : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨a, hid a⟩, ?_⟩
    rintro ⟨y, hy⟩
    apply Subtype.ext
    show y = a
    have hy' : t a y = y := hy
    by_contra hne
    exact (lnf t hid hcomm hinv hy' (Ne.symm hne)).2.2.2.2.2.2 rfl
  rw [h1] at h
  exact h

theorem card_three {α : Type*} [Fintype α] [DecidableEq α] (t : α → α → α)
    (hid : ∀ a, t a a = a) (hcomm : ∀ a b, t a b = t b a)
    (hinv : ∀ a b, t a (t a b) = b) :
    (Fintype.card α * Fintype.card α - Fintype.card α) % 3 = 0 := by
  let S : Finset (α × α) := (Finset.univ : Finset α).offDiag
  have hS : ∀ p : α × α, p ∈ S ↔ p.1 ≠ p.2 := by
    intro p
    simp [S, Finset.mem_offDiag]
  have hstep : ∀ p : S, (p.1.2, t p.1.1 p.1.2) ∈ S := by
    rintro ⟨⟨x, y⟩, hp⟩
    rw [hS] at hp ⊢
    exact (lnf t hid hcomm hinv rfl hp).2.2.2.2.2.2
  let f : Function.End S := fun p => ⟨(p.1.2, t p.1.1 p.1.2), hstep p⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext p
    obtain ⟨⟨x, y⟩, hp⟩ := p
    rw [hS] at hp
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := lnf t hid hcomm hinv rfl hp
    show f (f (f ⟨(x, y), _⟩)) = _
    apply Subtype.ext
    simp only [f]
    rw [e4, e3]
    rfl
  have h := @Equiv.Perm.card_fixedPoints_modEq S _ _ f 3 1 ⟨Nat.prime_three⟩ hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨⟨⟨x, y⟩, hp⟩, hfix⟩
    have hp' := (hS _).1 hp
    have : f ⟨(x, y), hp⟩ = ⟨(x, y), hp⟩ := hfix
    have h2 := congrArg (fun q : S => q.1.1) this
    exact hp' h2.symm
  rw [h0, Fintype.card_coe] at h
  simpa [S, Finset.offDiag_card, Nat.ModEq] using h

/-! From a Steiner triple system to its Steiner quasigroup. -/

section STS

variable {n : ℕ} {blocks : Finset (Finset (Fin n))}

theorem exists_third (hS : IsSteinerTripleSystem blocks) (a b : Fin n) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∃ B ∈ blocks, a ∈ B ∧ b ∈ B ∧ c ∈ B := by
  obtain ⟨B, ⟨hB, ha, hb⟩, -⟩ := hS.2 a b hab
  have h3 := hS.1 B hB
  have hc : ((B.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
      Finset.card_erase_of_mem ha, h3]
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < ((B.erase a).erase b).card)
  simp only [Finset.mem_erase] at hc
  exact ⟨c, hc.2.1, hc.1, B, hB, ha, hb, hc.2.2⟩

open Classical in
noncomputable def third (hS : IsSteinerTripleSystem blocks) (a b : Fin n) : Fin n :=
  if h : a = b then a else Classical.choose (exists_third hS a b h)

theorem third_spec (hS : IsSteinerTripleSystem blocks) (a b : Fin n) (hab : a ≠ b) :
    third hS a b ≠ a ∧ third hS a b ≠ b ∧
      ∃ B ∈ blocks, a ∈ B ∧ b ∈ B ∧ third hS a b ∈ B := by
  unfold third
  rw [dif_neg hab]
  exact Classical.choose_spec (exists_third hS a b hab)

theorem third_eq (hS : IsSteinerTripleSystem blocks) {B : Finset (Fin n)} (hB : B ∈ blocks)
    {a b c : Fin n} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : third hS a b = c := by
  obtain ⟨h1, h2, B', hB', ha', hb', hd'⟩ := third_spec hS a b hab
  obtain ⟨B0, -, huniq⟩ := hS.2 a b hab
  have e1 : B' = B0 := huniq B' ⟨hB', ha', hb'⟩
  have e2 : B = B0 := huniq B ⟨hB, ha, hb⟩
  have hdB : third hS a b ∈ B := by rw [e2, ← e1]; exact hd'
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  have heq : ({a, b, c} : Finset (Fin n)) = B :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hS.1 B hB])
  rw [← heq] at hdB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdB
  rcases hdB with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

theorem third_id (hS : IsSteinerTripleSystem blocks) (a : Fin n) : third hS a a = a := by
  unfold third
  simp

theorem third_comm (hS : IsSteinerTripleSystem blocks) (a b : Fin n) :
    third hS a b = third hS b a := by
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨h1, h2, B, hB, ha, hb, hd⟩ := third_spec hS a b hab
  exact (third_eq hS hB hb ha hd (Ne.symm hab) (Ne.symm h2) (Ne.symm h1)).symm

theorem third_inv (hS : IsSteinerTripleSystem blocks) (a b : Fin n) :
    third hS a (third hS a b) = b := by
  by_cases hab : a = b
  · rw [hab, third_id, third_id]
  obtain ⟨h1, h2, B, hB, ha, hb, hd⟩ := third_spec hS a b hab
  exact third_eq hS hB ha hd hb (Ne.symm h1) hab h2

end STS

/-! The graph: `K_{3,3}` with a subdivided edge, a bridge, and `K_4` with a subdivided edge. -/

def EL : List (ℕ × ℕ) :=
  [(0, 1), (0, 4), (0, 7), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6),
    (7, 8), (7, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

def GG : SimpleGraph (Fin 12) where
  Adj a b := (a.val, b.val) ∈ EL ∨ (b.val, a.val) ∈ EL
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel GG.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val, b.val) ∈ EL ∨ (b.val, a.val) ∈ EL))

theorem GG_deg : ∀ v, (GG.neighborSet v).ncard = 3 := by
  intro v
  rw [← GG.coe_neighborFinset v, Set.ncard_coe_finset]
  revert v
  decide

section Col

variable {n : ℕ} {blocks : Finset (Finset (Fin n))}

def cl (color : GG.edgeSet → Fin n) {u w : Fin 12} (h : GG.Adj u w) : Fin n :=
  color ⟨s(u, w), (SimpleGraph.mem_edgeSet GG).2 h⟩

theorem cl_symm (color : GG.edgeSet → Fin n) {u w : Fin 12} (h : GG.Adj u w) :
    cl color h = cl color h.symm := by
  unfold cl
  congr 1
  exact Subtype.ext Sym2.eq_swap

theorem vertex (hS : IsSteinerTripleSystem blocks) (color : GG.edgeSet → Fin n) (v w1 w2 w3 : Fin 12)
    (h1 : GG.Adj v w1) (h2 : GG.Adj v w2) (h3 : GG.Adj v w3)
    (hall : ∀ w, GG.Adj v w → w = w1 ∨ w = w2 ∨ w = w3)
    (hv : ∃ b ∈ blocks, color '' {e : GG.edgeSet | (e : Sym2 (Fin 12)) ∈ GG.incidenceSet v} =
      (↑b : Set (Fin n))) :
    third hS (cl color h1) (cl color h2) = cl color h3 ∧ cl color h1 ≠ cl color h2 := by
  obtain ⟨B, hB, himg⟩ := hv
  have mem : ∀ w (h : GG.Adj v w), cl color h ∈ B := by
    intro w h
    have : cl color h ∈ color '' {e : GG.edgeSet | (e : Sym2 (Fin 12)) ∈ GG.incidenceSet v} :=
      ⟨⟨s(v, w), (SimpleGraph.mem_edgeSet GG).2 h⟩, (GG.mem_incidenceSet v w).2 h, rfl⟩
    rw [himg] at this
    exact this
  have hsub : B ⊆ {cl color h1, cl color h2, cl color h3} := by
    intro z hz
    have hz' : z ∈ color '' {e : GG.edgeSet | (e : Sym2 (Fin 12)) ∈ GG.incidenceSet v} := by
      rw [himg]; exact hz
    obtain ⟨⟨e, he⟩, hinc, rfl⟩ := hz'
    have hve : v ∈ e := hinc.2
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    have hw : GG.Adj v w := (SimpleGraph.mem_edgeSet GG).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hall w hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hc := Finset.card_le_card hsub
  rw [hS.1 B hB] at hc
  have d12 : cl color h1 ≠ cl color h2 := by
    intro h
    rw [h] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, Finset.insert_eq_of_mem] at hc
    have := Finset.card_le_two (a := cl color h2) (b := cl color h3)
    omega
  have d13 : cl color h1 ≠ cl color h3 := by
    intro h
    rw [h] at hc
    have e : ({cl color h3, cl color h2, cl color h3} : Finset (Fin n)) =
        {cl color h2, cl color h3} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [e] at hc
    have := Finset.card_le_two (a := cl color h2) (b := cl color h3)
    omega
  have d23 : cl color h2 ≠ cl color h3 := by
    intro h
    rw [h] at hc
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem] at hc
    have := Finset.card_le_two (a := cl color h1) (b := cl color h3)
    omega
  exact ⟨third_eq hS hB (mem w1 h1) (mem w2 h2) (mem w3 h3) d12 d13 d23, d12⟩

end Col

theorem nat_fact (k : ℕ) (h1 : 10 ≤ k) (h2 : k ≤ 12) (h3 : k % 2 = 1) (h4 : (k * k - k) % 3 = 0) :
    False := by
  interval_cases k <;> omega

end UST

open OMA.S_opg_universal_steiner_triple_systems UST in
theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H2 := by
  intro n hn
  obtain ⟨blocks, hS, hU⟩ := hn
  by_contra hlt
  push Not at hlt
  obtain ⟨color, hcol⟩ := hU 12 GG GG_deg
  -- the six vertices of the near grid and the subdivision vertex
  have a01 : GG.Adj 0 1 := by decide
  have a04 : GG.Adj 0 4 := by decide
  have a07 : GG.Adj 0 7 := by decide
  have a15 : GG.Adj 1 5 := by decide
  have a16 : GG.Adj 1 6 := by decide
  have a24 : GG.Adj 2 4 := by decide
  have a25 : GG.Adj 2 5 := by decide
  have a26 : GG.Adj 2 6 := by decide
  have a34 : GG.Adj 3 4 := by decide
  have a35 : GG.Adj 3 5 := by decide
  have a36 : GG.Adj 3 6 := by decide
  have n0 : ∀ w, GG.Adj 0 w → w = 1 ∨ w = 4 ∨ w = 7 := by decide
  have n1 : ∀ w, GG.Adj 1 w → w = 0 ∨ w = 5 ∨ w = 6 := by decide
  have n2 : ∀ w, GG.Adj 2 w → w = 4 ∨ w = 5 ∨ w = 6 := by decide
  have n3 : ∀ w, GG.Adj 3 w → w = 4 ∨ w = 5 ∨ w = 6 := by decide
  have n4 : ∀ w, GG.Adj 4 w → w = 0 ∨ w = 2 ∨ w = 3 := by decide
  have n5 : ∀ w, GG.Adj 5 w → w = 1 ∨ w = 2 ∨ w = 3 := by decide
  have n6 : ∀ w, GG.Adj 6 w → w = 1 ∨ w = 2 ∨ w = 3 := by decide
  obtain ⟨-, hxy⟩ := vertex hS color 0 1 4 7 a01 a04 a07 n0 (hcol 0)
  obtain ⟨r1, r1n⟩ := vertex hS color 1 0 5 6 a01.symm a15 a16 n1 (hcol 1)
  obtain ⟨r2, r2n⟩ := vertex hS color 2 4 5 6 a24 a25 a26 n2 (hcol 2)
  obtain ⟨r3, r3n⟩ := vertex hS color 3 4 5 6 a34 a35 a36 n3 (hcol 3)
  obtain ⟨k1, k1n⟩ := vertex hS color 4 0 2 3 a04.symm a24.symm a34.symm n4 (hcol 4)
  obtain ⟨k2, k2n⟩ := vertex hS color 5 1 2 3 a15.symm a25.symm a35.symm n5 (hcol 5)
  obtain ⟨k3, k3n⟩ := vertex hS color 6 1 2 3 a16.symm a26.symm a36.symm n6 (hcol 6)
  rw [← cl_symm color a01] at r1 r1n
  rw [← cl_symm color a04, ← cl_symm color a24, ← cl_symm color a34] at k1
  rw [← cl_symm color a04, ← cl_symm color a24] at k1n
  rw [← cl_symm color a15, ← cl_symm color a25, ← cl_symm color a35] at k2
  rw [← cl_symm color a15, ← cl_symm color a25] at k2n
  rw [← cl_symm color a16, ← cl_symm color a26, ← cl_symm color a36] at k3
  rw [← cl_symm color a16, ← cl_symm color a26] at k3n
  obtain ⟨f, hf⟩ := core (third hS) (third_id hS) (third_comm hS) (third_inv hS) _ _ _ _ _ _ _ _ _ _
    hxy r1 r1n r2 r2n r3 r3n k1 k1n k2 k2n k3 k3n
  have h10 : 10 ≤ n := by
    have := Fintype.card_le_of_injective f hf
    simpa using this
  have hodd := card_odd (third hS) (third_id hS) (third_comm hS) (third_inv hS)
    (⟨0, by omega⟩ : Fin n)
  have h3 := card_three (third hS) (third_id hS) (third_comm hS) (third_inv hS)
  rw [Fintype.card_fin] at hodd h3
  exact nat_fact n h10 (by omega) hodd h3
