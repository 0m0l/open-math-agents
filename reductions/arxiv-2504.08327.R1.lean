import OMAStatements.S_arxiv_2504_08327

namespace OMA.R_arxiv_2504_08327_R1
open Finset OMA.S_arxiv_2504_08327
open scoped Classical

/-- Alternating terminals in the disk. In any partition putting opposite terminals
together, at least one pair can be separated within its part. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n), HasOneCrossing G v →
    ∀ U : Set (Fin n), v 0 ∈ U → v 1 ∉ U → v 2 ∈ U → v 3 ∉ U →
    ∃ S : Set (Fin n), v 0 ∉ S ∧ v 1 ∉ S ∧
      ((v 2 ∈ S ∧ v 3 ∉ S) ∨ (v 2 ∉ S ∧ v 3 ∈ S)) ∧
      ∀ a b, G.Adj a b → s(a,b) ≠ s(v 0,v 2) → s(a,b) ≠ s(v 1,v 3) →
        (a ∈ U ↔ b ∈ U) → (a ∈ S ↔ b ∈ S)

/-- Compare extension counts on the plane graph with both diagonals erased.
All patterns use at most three colors. The six corrections vanish for a full rim.
They allow missing sides without assuming that adding sides preserves the hypotheses. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), NoSeparatingTriangles G →
    ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
      (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
      let P := fun (b : Fin 4) (c : Fin n → Fin 4) => c (v 0) = 0 ∧ c (v 1) = b ∧
        ∀ x y, G.Adj x y → s(x,y) ≠ s(v 0,v 2) → s(x,y) ≠ s(v 1,v 3) → c x ≠ c y
      let F := fun b i j : Fin 4 =>
        #{c : Fin n → Fin 4 | P b c ∧ c (v 2) = i ∧ c (v 3) = j}
      F 1 0 1 < F 1 0 3 + F 1 2 1 +
        (F 0 1 1 + F 0 1 2 + F 1 1 0 + F 1 1 2 + F 1 2 0 + F 1 2 2)

section
variable {n : ℕ}

theorem swap_ne (x y : Fin 4) (hx : x ≠ y) (a b : Prop) [Decidable a] [Decidable b]
    (h : ((x = 0 ∨ x = 2) ↔ (y = 0 ∨ y = 2)) → (a ↔ b)) :
    (if a then x+2 else x) ≠ (if b then y+2 else y) := by
  have inv : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  have same : ∀ i : Fin 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2) := by decide
  intro e
  by_cases ha : a <;> by_cases hb : b <;> simp only [ha,hb,if_true,if_false] at e
  · exact hx ((inv x).symm.trans ((congrArg (· + 2) e).trans (inv y)))
  · exact hb ((h (by rw [← e, same])).mp ha)
  · exact ha ((h (by rw [e, same])).mpr hb)
  · exact hx e

theorem switchBoundary (x y : Fin 4) (a b : Prop) [Decidable a] [Decidable b]
    (h : (a ∧ ¬b) ∨ (¬a ∧ b))
    (hx : x = 0 ∨ x = 2) (hy : y = 1 ∨ y = 3) :
    let i := if a then x+2 else x
    let j := if b then y+2 else y
    ((x = 0 ∧ y = 3 ∨ x = 2 ∧ y = 1) → (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)) ∧
    ((x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 3) → (i = 0 ∧ j = 3 ∨ i = 2 ∧ j = 1)) := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp only [ha,hb,if_true,if_false] <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- A fixed choice of cut depends only on the two palettes, not on colors within them. -/
theorem switching (h₁ : H1) (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n)
    (hc : HasOneCrossing G v) :
    let P := fun c : Fin n → Fin 4 => c (v 0) = 0 ∧ c (v 1) = 1 ∧
        ∀ a b, G.Adj a b → s(a,b) ≠ s(v 0,v 2) → s(a,b) ≠ s(v 1,v 3) → c a ≠ c b
    let A := fun c : Fin n → Fin 4 => c (v 2) = 0 ∧ c (v 3) = 3 ∨ c (v 2) = 2 ∧ c (v 3) = 1
    let B := fun c : Fin n → Fin 4 => c (v 2) = 0 ∧ c (v 3) = 1 ∨ c (v 2) = 2 ∧ c (v 3) = 3
    #{c | P c ∧ A c} = #{c | P c ∧ B c} := by
  intro P A B
  have pick : ∀ U : Set (Fin n), ∃ S : Set (Fin n),
      v 0 ∈ U → v 1 ∉ U → v 2 ∈ U → v 3 ∉ U →
      v 0 ∉ S ∧ v 1 ∉ S ∧ ((v 2 ∈ S ∧ v 3 ∉ S) ∨ (v 2 ∉ S ∧ v 3 ∈ S)) ∧
      ∀ a b, G.Adj a b → s(a,b) ≠ s(v 0,v 2) → s(a,b) ≠ s(v 1,v 3) →
        (a ∈ U ↔ b ∈ U) → (a ∈ S ↔ b ∈ S) := by
    intro U
    by_cases h : v 0 ∈ U ∧ v 1 ∉ U ∧ v 2 ∈ U ∧ v 3 ∉ U
    · obtain ⟨S,hs⟩ := h₁ n G v hc U h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨S,fun _ _ _ _ => hs⟩
    · exact ⟨∅,fun a b d e => (h ⟨a,b,d,e⟩).elim⟩
  obtain ⟨cut,hcut⟩ := Classical.skolem.mp pick
  let U := fun c : Fin n → Fin 4 => {x | c x = 0 ∨ c x = 2}
  let f := fun (c : Fin n → Fin 4) (x : Fin n) => if x ∈ cut (U c) then c x + 2 else c x
  have same (c) : U (f c) = U c := by
    ext x
    change (f c x = 0 ∨ f c x = 2) ↔ (c x = 0 ∨ c x = 2)
    by_cases h : x ∈ cut (U c)
    · simp only [f, if_pos h]
      exact (show ∀ i : Fin 4, (i+2 = 0 ∨ i+2 = 2) ↔ (i = 0 ∨ i = 2) by decide) (c x)
    · simp only [f,if_neg h]
  have inv (c) : f (f c) = c := by
    funext x
    change (if x ∈ cut (U (f c)) then f c x + 2 else f c x) = c x
    rw [same]
    by_cases h : x ∈ cut (U c)
    · simp only [f,if_pos h]
      exact (show ∀ i : Fin 4, i+2+2 = i by decide) (c x)
    · simp only [f,if_neg h]
  have moves (c) (hp : P c) (hab : A c ∨ B c) :
      P (f c) ∧ (A c → B (f c)) ∧ (B c → A (f c)) := by
    have hx : c (v 2) = 0 ∨ c (v 2) = 2 := by
      rcases hab with (h | h) | (h | h) <;> first | exact Or.inl h.1 | exact Or.inr h.1
    have hy : c (v 3) = 1 ∨ c (v 3) = 3 := by
      rcases hab with (h | h) | (h | h) <;> first | exact Or.inl h.2 | exact Or.inr h.2
    obtain ⟨h0,h1,h23,hs⟩ := hcut (U c) (Or.inl hp.1) (by simp [U,hp.2.1]) hx
      (by rcases hy with h|h <;> simp [U,h])
    refine ⟨⟨by simpa only [f,if_neg h0] using hp.1, by simpa only [f,if_neg h1] using hp.2.1,
      fun a b ha hb hd => swap_ne _ _ (hp.2.2 a b ha hb hd) _ _ (hs a b ha hb hd)⟩, ?_⟩
    exact switchBoundary _ _ _ _ h23 hx hy
  refine card_bij' (fun c _ => f c) (fun c _ => f c) ?_ ?_ (fun c _ => inv c) (fun c _ => inv c)
  · intro c ha
    obtain ⟨hp,ha⟩ := (mem_filter.mp ha).2
    obtain ⟨h,q,_⟩ := moves c hp (Or.inl ha)
    exact mem_filter.mpr ⟨mem_univ _,h,q ha⟩
  · intro c hb
    obtain ⟨hp,hb⟩ := (mem_filter.mp hb).2
    obtain ⟨h,_,q⟩ := moves c hp (Or.inr hb)
    exact mem_filter.mpr ⟨mem_univ _,h,q hb⟩


/-- A fixed-color version of the four-terminal identity. -/
theorem identity4 (h₁ : H1) (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n)
    (hc : HasOneCrossing G v) :
      let P := fun (b : Fin 4) (c : Fin n → Fin 4) => c (v 0) = 0 ∧ c (v 1) = b ∧
        ∀ x y, G.Adj x y → s(x,y) ≠ s(v 0,v 2) → s(x,y) ≠ s(v 1,v 3) → c x ≠ c y
      let F := fun b i j : Fin 4 =>
        #{c : Fin n → Fin 4 | P b c ∧ c (v 2) = i ∧ c (v 3) = j}
      F 1 0 3 + F 1 2 1 = F 1 0 1 + F 1 2 3 := by
  intro P F
  have splitCount (j k : Fin 4) :
      #{c | P 1 c ∧ (c (v 2) = 0 ∧ c (v 3) = j ∨ c (v 2) = 2 ∧ c (v 3) = k)} =
        F 1 0 j + F 1 2 k := by
    unfold F
    rw [← card_union_of_disjoint]
    · congr 1
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_union, and_or_left]
    rw [disjoint_left]
    intro c hx hy
    have h := (mem_filter.mp hx).2.2.1.symm.trans (mem_filter.mp hy).2.2.1
    exact (by decide : (0 : Fin 4) ≠ 2) h
  exact (splitCount 3 1).symm.trans ((switching h₁ G v hc).trans (splitCount 1 3))

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_08327.main := by
  intro h₁ h₂ n G ht v hc hd
  have count := identity4 h₁ G v hc
  have strict := h₂ n G ht v hc hd
  let P := fun (b : Fin 4) (c : Fin n → Fin 4) => c (v 0) = 0 ∧ c (v 1) = b ∧
    ∀ x y, G.Adj x y → s(x,y) ≠ s(v 0,v 2) → s(x,y) ≠ s(v 1,v 3) → c x ≠ c y
  let F := fun b i j : Fin 4 =>
    #{c : Fin n → Fin 4 | P b c ∧ c (v 2) = i ∧ c (v 3) = j}
  change F 1 0 3 + F 1 2 1 = F 1 0 1 + F 1 2 3 at count
  change F 1 0 1 < F 1 0 3 + F 1 2 1 +
        (F 0 1 1 + F 0 1 2 + F 1 1 0 + F 1 1 2 + F 1 2 0 + F 1 2 2) at strict
  by_contra h
  have van (b i j : Fin 4) (hi : (0 : Fin 4) ≠ i) (hj : b ≠ j) : F b i j = 0 := by
    apply card_eq_zero.mpr
    rw [filter_eq_empty_iff]
    rintro c _ ⟨⟨h0,h1,hp⟩,h2,h3⟩
    apply h
    refine ⟨c, ?_⟩
    have h02 : c (v 0) ≠ c (v 2) := by rwa [h0,h2]
    have h13 : c (v 1) ≠ c (v 3) := by rwa [h1,h3]
    intro x y he
    by_cases hxy : s(x,y) = s(v 0,v 2)
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h02
      · exact h02.symm
    by_cases hyx : s(x,y) = s(v 1,v 3)
    · rcases Sym2.eq_iff.mp hyx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h13
      · exact h13.symm
    exact hp x y he hxy hyx
  rw [count, van 1 2 3 (by decide) (by decide), van 0 1 1 (by decide) (by decide),
      van 0 1 2 (by decide) (by decide), van 1 1 0 (by decide) (by decide),
      van 1 1 2 (by decide) (by decide), van 1 2 0 (by decide) (by decide),
      van 1 2 2 (by decide) (by decide)] at strict
  exact (Nat.lt_irrefl _) strict

end OMA.R_arxiv_2504_08327_R1
