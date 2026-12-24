import OMAStatements.S_mo_292217

/-!
# A ternary laminar counterexample to robust splitting

At each level take three disjoint copies of the preceding matroid and truncate
at half the number of representatives, rounded up. An old splitting has an odd
total at every node. Select a child whose majority is opposite to its parent's.
After inserting the spare recursively supplied by this child, both nodes have
even totals and are forced to balance. The other two children must therefore
contribute at least one further red change (`shell`).

Credit: @yuka30240
-/

namespace RobustTree
open Set
variable {α : Type} [Finite α]

/-- Truncate a finite matroid by imposing a single cardinality bound. -/
noncomputable def cap (M : Matroid α) (b : ℕ) : Matroid α :=
  (IndepMatroid.ofFinite (Set.finite_univ : (univ : Set α).Finite)
    (fun S ↦ M.Indep S ∧ S.ncard ≤ b) ⟨M.empty_indep, by simp⟩
    (fun {_ _} h hsub ↦ ⟨h.1.subset hsub, (ncard_le_ncard hsub).trans h.2⟩)
    (by
      intro I J hI hJ h
      obtain ⟨x, hx, hxI⟩ := hI.1.augment hJ.1 (by
        simpa only [← (Set.toFinite I).cast_ncard_eq, ← (Set.toFinite J).cast_ncard_eq,
          Nat.cast_lt] using h)
      exact ⟨x, hx.1, hx.2, hxI, by rw [ncard_insert_of_notMem hx.2]; omega⟩)
    (fun {_} _ ↦ subset_univ _)).matroid

@[simp] lemma cap_indep (M : Matroid α) (b : ℕ) (S : Set α) :
    (cap M b).Indep S ↔ M.Indep S ∧ S.ncard ≤ b := Iff.rfl

abbrev sl (S : Set (Fin 3 × α)) (i : Fin 3) : Set α := Prod.mk i ⁻¹' S

def pack (s : Fin 3 → Set α) : Set (Fin 3 × α) := {p | p.2 ∈ s p.1}
@[simp] lemma sl_pack (s : Fin 3 → Set α) (i : Fin 3) : sl (pack s) i = s i := rfl

lemma card3 (S : Set (Fin 3 × α)) : S.ncard =
    (sl S 0).ncard + (sl S 1).ncard + (sl S 2).ncard := by
  let e : S ≃ Σ i : Fin 3, sl S i :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Nat.card_sigma, Fin.sum_univ_three, Nat.card_coe_set_eq] using Nat.card_congr e

def Split (M : Matroid α) (I R B : Set α) :=
  M.Indep R ∧ M.Indep B ∧ Disjoint R B ∧ R ∪ B = I
lemma Split.total {M : Matroid α} {I R B : Set α} (s : Split M I R B) :
    R.ncard + B.ncard = I.ncard := by rw [← s.2.2.2, ncard_union_eq s.2.2.1]
lemma Split.swap {M : Matroid α} {I R B : Set α} (s : Split M I R B) : Split M I B R :=
  ⟨s.2.1, s.1, s.2.2.1.symm, (union_comm _ _).trans s.2.2.2⟩

noncomputable def triple (M : Matroid α) (b : ℕ) := cap (Matroid.sum' (fun _ : Fin 3 ↦ M)) b
lemma split_triple {M : Matroid α} {b : ℕ} {I R B : Set (Fin 3 × α)} :
    Split (triple M b) I R B ↔
      (∀ i, Split M (sl I i) (sl R i) (sl B i)) ∧ R.ncard ≤ b ∧ B.ncard ≤ b := by
  simp only [Split, triple, cap_indep, Matroid.sum'_indep_iff]
  constructor
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩,d,u⟩
    exact ⟨fun i ↦ ⟨r i,s i,d.preimage _, congrArg (sl · i) u⟩,hr,hs⟩
  · rintro ⟨H,hr,hs⟩
    refine ⟨⟨fun i ↦ (H i).1,hr⟩,⟨fun i ↦ (H i).2.1,hs⟩,disjoint_left.2 ?_,?_⟩
    · rintro ⟨i,x⟩ r s
      exact disjoint_left.1 (H i).2.2.1 r s
    · ext ⟨i,x⟩; exact Set.ext_iff.mp (H i).2.2.2 x

def comb (i : Fin 3) (A B C : Set α) :=
  pack (fun j ↦ if j = i then A else if j = i+1 then B else C)

@[simp] lemma sl_comb (i : Fin 3) (A B C : Set α) : sl (comb i A B C) i = A := by simp [comb]
@[simp] lemma sl_comb_one (i : Fin 3) (A B C : Set α) : sl (comb i A B C) (i+1) = B := by simp [comb]
@[simp] lemma sl_comb_two (i : Fin 3) (A B C : Set α) : sl (comb i A B C) (i+2) = C := by simp [comb]
lemma cardRot (S : Set (Fin 3 × α)) (i : Fin 3) : S.ncard = (sl S i).ncard +
    (sl S (i+1)).ncard + (sl S (i+2)).ncard := by
  rw [card3 S]; fin_cases i <;> first | rfl | (dsimp; omega)
lemma card_comb (i : Fin 3) (A B C : Set α) :
    (comb i A B C).ncard = A.ncard + B.ncard + C.ncard := by simp [cardRot (comb i A B C) i]
lemma casesRot (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide

lemma splitComb {M : Matroid α} {b : ℕ} (i : Fin 3) {I J K R S T U V W : Set α}
    (a : Split M I R U) (d : Split M J S V) (e : Split M K T W)
    (hr : R.ncard + S.ncard + T.ncard ≤ b) (hs : U.ncard + V.ncard + W.ncard ≤ b) :
    Split (triple M b) (comb i I J K) (comb i R S T) (comb i U V W) := by
  apply split_triple.mpr
  refine ⟨?_, by simpa [card_comb] using hr, by simpa [card_comb] using hs⟩
  intro j
  rcases casesRot i j with rfl|rfl|rfl <;> simpa using (by first | exact a | exact d | exact e : Split M _ _ _)

def copies (I : Set α) : Set (Fin 3 × α) := Prod.snd ⁻¹' I
@[simp] lemma sl_copies (I : Set α) (i : Fin 3) : sl (copies I) i = I := rfl
@[simp] lemma comb_same (i : Fin 3) (I : Set α) : comb i I I I = copies I := by
  ext ⟨j,x⟩; simp [comb,pack,copies]
@[simp] lemma comb_insert (i : Fin 3) (x : α) (I : Set α) :
    comb i (insert x I) I I = insert (i,x) (copies I) := by
  ext ⟨j,y⟩; by_cases h : j = i <;> simp [comb, pack, copies, h, Prod.ext_iff]

/-- One additional element, chosen after seeing a splitting, forces `h` red changes. -/
structure Bad (h k : ℕ) (M : Matroid α) (I : Set α) : Prop where
  size : I.ncard = 2*k+1
  bound : ∀ S, M.Indep S → S.ncard ≤ k+1
  possible : ∃ R B, Split M I R B
  force : ∀ R B, Split M I R B → ∃ x ∉ I,
    (∃ T U, Split M (insert x I) T U) ∧
    ∀ T U, Split M (insert x I) T U → h ≤ (symmDiff R T).ncard

lemma baseBad : Bad 0 0 (cap (Matroid.freeOn (univ : Set Bool)) 1) {false} := by
  refine ⟨by simp, fun _ hs ↦ hs.2, ⟨{false}, ∅, ?_⟩, ?_⟩
  · simp [Split]
  · intro _ _ _
    refine ⟨true, by simp, ⟨{true},{false},?_⟩, fun _ _ _ ↦ Nat.zero_le _⟩
    simp [Split, Set.pair_comm]

lemma balanced {M : Matroid α} {I R B : Set α} {k : ℕ}
    (s : Split M I R B) (n : I.ncard = 2*k+1)
    (bound : ∀ S, M.Indep S → S.ncard ≤ k+1) :
    k ≤ R.ncard ∧ R.ncard ≤ k+1 := by
  have := s.total; have := bound R s.1; have := bound B s.2.1; omega

lemma opposite {k : ℕ} {R : Set (Fin 3 × α)}
    (r : 3*k+1 ≤ R.ncard ∧ R.ncard ≤ 3*k+2)
    (hs : ∀ i, k ≤ (sl R i).ncard ∧ (sl R i).ncard ≤ k+1) :
    ∃ i, (sl R i).ncard + R.ncard = 4*k+2 := by
  by_contra! H
  have h0 := H 0; have h1 := H 1; have h2 := H 2
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  have := card3 R
  omega

lemma symm_pos_of_card_ne {A B : Set α} (hne : A.ncard ≠ B.ncard) :
    0 < (symmDiff A B).ncard := by
  by_contra! h
  have h' : symmDiff A B = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have : A = B := symmDiff_eq_bot.mp h'
  exact hne (congrArg Set.ncard this)

lemma shell {R T : Set (Fin 3 × α)} (i : Fin 3) (k h : ℕ)
    (ho : (sl R i).ncard + R.ncard = 4*k+2)
    (hp : T.ncard = 3*k+2) (hc : (sl T i).ncard = k+1)
    (ih : h ≤ (symmDiff (sl R i) (sl T i)).ncard) : h+1 ≤ (symmDiff R T).ncard := by
  have r := cardRot R i; have t := cardRot T i
  have d := cardRot (symmDiff R T) i
  change (symmDiff R T).ncard = (symmDiff (sl R i) (sl T i)).ncard +
      (symmDiff (sl R (i+1)) (sl T (i+1))).ncard +
      (symmDiff (sl R (i+2)) (sl T (i+2))).ncard at d
  by_cases h₁ : (sl R (i+1)).ncard = (sl T (i+1)).ncard
  · have h₂ : (sl R (i+2)).ncard ≠ (sl T (i+2)).ncard := by omega
    have := symm_pos_of_card_ne h₂; omega
  · have := symm_pos_of_card_ne h₁; omega

lemma liftBad {h k : ℕ} {M : Matroid α} {I : Set α} (g : Bad h k M I) :
    Bad (h+1) (3*k+1) (triple M (3*k+2)) (copies I) := by
  have size : (copies I).ncard = 2*(3*k+1)+1 := by rw [card3]; simp only [sl_copies, g.size]; omega
  have bd : ∀ S, (triple M (3*k+2)).Indep S → S.ncard ≤ (3*k+1)+1 := fun _ hs ↦ hs.2
  obtain ⟨A,D,a⟩ := g.possible
  have ad := a.total; have sz := g.size
  have ha := g.bound A a.1; have hd := g.bound D a.2.1
  refine ⟨size,bd,?_,?_⟩
  · have sc := splitComb (b := 3*k+2) 0 a a a.swap (by omega) (by omega)
    exact ⟨_,_,by simpa only [comb_same] using sc⟩
  · intro R B s
    have slices (i : Fin 3) : Split M I (sl R i) (sl B i) := (split_triple.mp s).1 i
    obtain ⟨i,ho⟩ := opposite (balanced s size bd) (fun i ↦ balanced (slices i) sz g.bound)
    obtain ⟨x,hx,⟨T,U,tu⟩,hard⟩ := g.force _ _ (slices i)
    have xnot : (i,x) ∉ copies I := hx
    refine ⟨(i,x),xnot,?_,?_⟩
    · have ht := g.bound T tu.1; have hu := g.bound U tu.2.1
      have sc := splitComb (b := 3*k+2) i tu a a.swap (by omega) (by omega)
      exact ⟨_,_,by simpa only [comb_insert] using sc⟩
    · intro V W vw
      have child := (split_triple.mp vw).1 i
      rw [← comb_insert, sl_comb] at child
      have cv := child.total
      rw [ncard_insert_of_notMem hx, sz] at cv
      have hv := g.bound _ child.1; have hw := g.bound _ child.2.1
      have pv := vw.total
      rw [ncard_insert_of_notMem xnot, size] at pv
      have bv := bd _ vw.1; have bw := bd _ vw.2.1
      exact shell i k h ho (by omega) (by omega) (hard _ _ child)

theorem tree (h : ℕ) : ∃ (α : Type) (_ : Finite α) (k : ℕ) (M : Matroid α) (I : Set α),
    Bad h k M I := by
  induction h with
  | zero => exact ⟨Bool,inferInstance,_,_,_,baseBad⟩
  | succ h ih =>
    obtain ⟨α,inst,k,M,I,g⟩ := ih
    exact ⟨Fin 3 × α,inferInstance,_,_,_,liftBad g⟩

end RobustTree

open RobustTree OMA.S_mo_292217 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292217.main) := by
  rintro ⟨c, hc⟩
  obtain ⟨α, inst, k, M, I, g⟩ := tree (c+1)
  obtain ⟨P, valid, close⟩ := hc α M
  have ok {S : Set α} (p : ∃ R B, Split M S R B) : IsUnionIndep M S := by
    obtain ⟨R,B,s⟩ := p
    exact ⟨R,B,s.1,s.2.1,s.2.2.1,s.2.2.2.symm⟩
  have hi := ok g.possible
  obtain ⟨x,hx,p,force⟩ := g.force _ _ (valid I hi)
  have hj := ok p
  have hforced := force _ _ (valid (insert x I) hj)
  have one : symmDiff I (insert x I) = {x} := by
    rw [symmDiff_of_le (Set.subset_insert x I)]
    ext y
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    grind
  have hclose := (close I (insert x I) hi hj (by simp [one])).1
  omega
