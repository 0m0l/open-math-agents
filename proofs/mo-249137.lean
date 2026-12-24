import OMAStatements.S_mo_249137

open OMA.S_mo_249137
open Matrix

namespace OMA.P_mo_249137

lemma tri1 : ∀ p q r : ZMod 3,
    (p ≠ q ∧ p ≠ r ∧ q ≠ r) ↔ (p + q + r = 0 ∧ ¬(p - q = 0 ∧ p - r = 0)) := by
  decide

lemma tri2 : ∀ p q r : ZMod 3,
    ((p = q ∧ q = r) ∨ (p ≠ q ∧ p ≠ r ∧ q ≠ r)) ↔ q + r - 2 * p = 0 := by
  decide

lemma inj3 {α : Type*} (y : Fin 3 → α) :
    Function.Injective y ↔ (y 0 ≠ y 1 ∧ y 0 ≠ y 2 ∧ y 1 ≠ y 2) := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
  · rintro ⟨h1, h2, h3⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma unit_dot {a : ℕ} (i : Fin a) (x : Coloring a) : unitRow i ⬝ᵥ x = x i := by
  simp [unitRow, dotProduct]

lemma cross_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    crossRow p ⬝ᵥ x = x (p 1) + x (p 2) - 2 * x (p 0) := by
  rw [crossRow, sub_dotProduct, add_dotProduct, smul_dotProduct, unit_dot, unit_dot, unit_dot,
    two_nsmul, two_mul]

lemma vertex_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    vertexRow p ⬝ᵥ x = x (p 0) + x (p 1) + x (p 2) := by
  simp [vertexRow, add_dotProduct, unit_dot]

def mono {a : ℕ} (p : ArcTriple a) (x : Coloring a) : Prop :=
  (unitRow (p 0) - unitRow (p 1)) ⬝ᵥ x = 0 ∧ (unitRow (p 0) - unitRow (p 2)) ⬝ᵥ x = 0

lemma vert_iff {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    Function.Injective (fun j => x (p j)) ↔ vertexRow p ⬝ᵥ x = 0 ∧ ¬ mono p x := by
  rw [inj3, vertex_dot, mono, sub_dotProduct, sub_dotProduct, unit_dot, unit_dot, unit_dot]
  exact tri1 _ _ _

lemma cross_iff {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    ((x (p 0) = x (p 1) ∧ x (p 1) = x (p 2)) ∨ Function.Injective (fun j => x (p j))) ↔
      crossRow p ⬝ᵥ x = 0 := by
  rw [inj3, cross_dot]
  exact tri2 _ _ _

lemma card_ker {n a : ℕ} (M : Matrix (Fin n) (Fin a) (ZMod 3)) :
    Nat.card {x : Fin a → ZMod 3 // M *ᵥ x = 0} = 3 ^ (a - M.rank) := by
  have h1 : Nat.card {x : Fin a → ZMod 3 // M *ᵥ x = 0} =
      Nat.card (LinearMap.ker M.mulVecLin) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp [LinearMap.mem_ker])
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  rw [h1, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  congr 1
  unfold Matrix.rank
  omega

lemma rows_iff {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) (x : Coloring a) :
    (∀ r ∈ constraintRows vertices crossings S, r ⬝ᵥ x = 0) ↔
      ((∀ i, crossRow (crossings i) ⬝ᵥ x = 0) ∧ (∀ i, vertexRow (vertices i) ⬝ᵥ x = 0)) ∧
        ∀ i ∈ S, mono (vertices i) x := by
  simp only [constraintRows, List.mem_append, or_imp, forall_and, List.forall_mem_ofFn_iff,
    List.mem_flatMap, Finset.mem_toList]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2⟩, fun i hi => ⟨h3 _ ⟨i, hi, by simp⟩, h3 _ ⟨i, hi, by simp⟩⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro r ⟨i, hi, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (h3 i hi).1
    · exact (h3 i hi).2

lemma mulVec_iff {a : ℕ} (rows : List (Coloring a)) (x : Coloring a) :
    (fun i : Fin rows.length => rows.get i : Matrix (Fin rows.length) (Fin a) (ZMod 3)) *ᵥ x = 0
      ↔ ∀ r ∈ rows, r ⬝ᵥ x = 0 := by
  rw [funext_iff]
  constructor
  · intro h r hr
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

end OMA.P_mo_249137

open OMA.P_mo_249137

theorem OMA.solution : type_of% @OMA.S_mo_249137.main := by
  intro a v c vertices crossings
  classical
  set K : Coloring a → Prop := fun x =>
    (∀ i, crossRow (crossings i) ⬝ᵥ x = 0) ∧ (∀ i, vertexRow (vertices i) ⬝ᵥ x = 0) with hK
  set T : Coloring a → Finset (Fin v) := fun x =>
    Finset.univ.filter (fun i => mono (vertices i) x) with hT
  have hS : ∀ S : Finset (Fin v), (3 : ℤ) ^ (a - constraintRank vertices crossings S) =
      ∑ x : Coloring a, if K x ∧ S ⊆ T x then (1 : ℤ) else 0 := by
    intro S
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (constraintRows vertices crossings S).length) (Fin a)
        (ZMod 3), M = fun i => (constraintRows vertices crossings S).get i := ⟨_, rfl⟩
    have e : constraintRank vertices crossings S = M.rank := by rw [hM]; rfl
    have hc := card_ker M
    rw [e, show (3 : ℤ) ^ (a - M.rank) = ((3 ^ (a - M.rank) : ℕ) : ℤ) by push_cast; rfl, ← hc,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : M *ᵥ x = 0 ↔ (K x ∧ S ⊆ T x) := by
      rw [hM, mulVec_iff, rows_iff]
      simp [hK, hT, Finset.subset_iff]
    simp only [hiff]
  have hcol : ∀ x, IsColoring vertices crossings x ↔ K x ∧ T x = ∅ := by
    intro x
    simp only [IsColoring, cross_iff]
    simp only [vert_iff, hK, hT, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
      forall_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, h1⟩
  simp_rw [hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hcol x]
  have hsum : (∑ S ∈ (Finset.univ : Finset (Fin v)).powerset,
      (-1 : ℤ) ^ S.card * (if K x ∧ S ⊆ T x then (1 : ℤ) else 0)) =
      if K x then ∑ S ∈ (T x).powerset, (-1 : ℤ) ^ S.card else 0 := by
    by_cases hk : K x
    · simp only [hk, true_and, if_true, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp
    · simp [hk]
  rw [hsum, Finset.sum_powerset_neg_one_pow_card]
  by_cases hk : K x <;> by_cases ht : T x = ∅ <;> simp [hk, ht]
