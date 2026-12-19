import OMAReductions.R_Erdos644_erdos_644_parts_ii_R2

-- Step Erdos644.erdos_644.parts.ii.R2.H1: hypothesis H1 of reduction Erdos644.erdos_644.parts.ii.R2
-- Credit: @tushargupta-hy
-- f(k,3) = 2k for k ≥ 1, so the asymptotic holds with c = 2. The upper bound 2k is
-- Erdos644.erdos_644.variants.elementary_upper_bound. For the lower bound take two
-- disjoint copies of all k-subsets of a (2k-1)-set: sets in one copy pairwise meet, so
-- among any three members two share a point and two points cover them; but a
-- transversal needs at least k points in each copy, hence 2k in total.

open Filter Asymptotics

namespace Erdos644Base

/-- Copy `i` of `Fin m` inside `Bool × Fin m`. -/
def emb (m : ℕ) (i : Bool) : Fin m ↪ Bool × Fin m :=
  ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Two disjoint copies of all `k`-subsets of a `(2k-1)`-set. -/
def fam (k : ℕ) : Set (Finset (Bool × Fin (2 * k - 1))) :=
  {e | ∃ i : Bool, ∃ s : Finset (Fin (2 * k - 1)), s.card = k ∧ e = s.map (emb _ i)}

lemma fam_card {k : ℕ} : ∀ e ∈ fam k, e.card = k := by
  rintro e ⟨i, s, hs, rfl⟩
  simp [hs]

lemma inter_of_same {k : ℕ} (hk : 1 ≤ k) {i : Bool} {s t : Finset (Fin (2 * k - 1))}
    (hs : s.card = k) (ht : t.card = k) : ∃ v, v ∈ s.map (emb _ i) ∧ v ∈ t.map (emb _ i) := by
  have hnd : ¬ Disjoint s t := by
    intro hd
    have h1 := Finset.card_union_of_disjoint hd
    have h2 := Finset.card_le_univ (s ∪ t)
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨j, hjs, hjt⟩ := Finset.not_disjoint_iff.mp hnd
  exact ⟨(i, j), Finset.mem_map_of_mem _ hjs, Finset.mem_map_of_mem _ hjt⟩

lemma nonempty_of_mem {k : ℕ} (hk : 1 ≤ k) {e} (he : e ∈ fam k) : e.Nonempty := by
  apply Finset.card_pos.mp
  rw [fam_card e he]; omega

lemma local_cond {k : ℕ} (hk : 1 ≤ k) :
    ∀ E : Finset (Finset (Bool × Fin (2 * k - 1))), (↑E : Set _) ⊆ fam k → E.card ≤ 3 →
      (E : Set (Finset (Bool × Fin (2 * k - 1)))).HasFiniteTransversal 2 := by
  classical
  intro E hE hcard
  by_cases h2 : E.card ≤ 2
  · -- pick one point from each member
    have hne : ∀ e ∈ E, e.Nonempty := fun e he => nonempty_of_mem hk (hE he)
    have : Nonempty (Bool × Fin (2 * k - 1)) := ⟨(true, ⟨0, by omega⟩)⟩
    choose! pt hpt using hne
    refine ⟨E.image pt, (Finset.card_image_le).trans h2, ?_⟩
    intro e he
    exact ⟨pt e, Finset.mem_image_of_mem _ he, hpt e he⟩
  · have h3 : E.card = 3 := by omega
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp h3
    have hA : A ∈ fam k := hE (by simp)
    have hB : B ∈ fam k := hE (by simp)
    have hC : C ∈ fam k := hE (by simp)
    obtain ⟨iA, sA, hsA, rfl⟩ := hA
    obtain ⟨iB, sB, hsB, rfl⟩ := hB
    obtain ⟨iC, sC, hsC, rfl⟩ := hC
    -- two of the three copies agree
    have key : ∀ (X Y Z : Finset (Bool × Fin (2 * k - 1))), (∃ v, v ∈ X ∧ v ∈ Y) → Z.Nonempty →
        ∃ S : Finset (Bool × Fin (2 * k - 1)), S.card ≤ 2 ∧
          (∃ v ∈ S, v ∈ X) ∧ (∃ v ∈ S, v ∈ Y) ∧ (∃ v ∈ S, v ∈ Z) := by
      rintro X Y Z ⟨v, hvX, hvY⟩ ⟨w, hwZ⟩
      refine ⟨{v, w}, Finset.card_le_two, ⟨v, by simp, hvX⟩, ⟨v, by simp, hvY⟩, ⟨w, by simp, hwZ⟩⟩
    have nz : ∀ (i : Bool) (s : Finset (Fin (2 * k - 1))), s.card = k →
        (s.map (emb _ i)).Nonempty := fun i s hs => by
      apply Finset.card_pos.mp; simp [hs]; omega
    by_cases hab : iA = iB
    · subst hab
      obtain ⟨S, hS, h1, h2, h3⟩ := key _ _ _ (inter_of_same hk hsA hsB) (nz iC sC hsC)
      refine ⟨S, hS, ?_⟩
      intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · by_cases hac : iA = iC
      · subst hac
        obtain ⟨S, hS, h1, h3, h2⟩ := key _ _ _ (inter_of_same hk hsA hsC) (nz iB sB hsB)
        refine ⟨S, hS, ?_⟩
        intro e he
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · have hbc : iB = iC := by
          cases iA <;> cases iB <;> cases iC <;> simp_all
        subst hbc
        obtain ⟨S, hS, h2, h3, h1⟩ := key _ _ _ (inter_of_same hk hsB hsC) (nz iA sA hsA)
        refine ⟨S, hS, ?_⟩
        intro e he
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;> assumption

lemma copy_card_ge {k : ℕ} (S : Finset (Bool × Fin (2 * k - 1)))
    (hS : ∀ e ∈ fam k, ∃ v ∈ S, v ∈ e) (i : Bool) : k ≤ (S.filter (·.1 = i)).card := by
  classical
  by_contra hlt
  push Not at hlt
  set T := (S.filter (·.1 = i)).image Prod.snd
  have hT : T.card < k := (Finset.card_image_le).trans_lt hlt
  have hcompl : k ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq hcompl
  obtain ⟨v, hvS, hve⟩ := hS (s.map (emb _ i)) ⟨i, s, hs, rfl⟩
  obtain ⟨j, hjs, rfl⟩ := Finset.mem_map.mp hve
  have : j ∈ T := Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hvS, rfl⟩, rfl⟩
  exact (Finset.mem_sdiff.mp (hsub hjs)).2 this

lemma transversal_ge {k : ℕ} (hk : 1 ≤ k) (S : Finset (Bool × Fin (2 * k - 1)))
    (hS : ∀ e ∈ fam k, ∃ v ∈ S, v ∈ e) : 2 * k ≤ S.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun v => v.1 = true)
  have h1 := copy_card_ge S hS true
  have h2 := copy_card_ge S hS false
  have : (S.filter (fun v => ¬ v.1 = true)) = S.filter (·.1 = false) := by
    apply Finset.filter_congr; intro v _; simp
  rw [this] at h
  omega

lemma bound_eq {k : ℕ} (hk : 1 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 3 2 = ((2 * k : ℕ) : ℕ∞) := by
  apply le_antisymm (Erdos644.erdos_644.variants.elementary_upper_bound k 3 le_rfl)
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf fun b => le_iInf fun hb => ?_
  obtain ⟨S, hSb, hS⟩ := hb (Bool × Fin (2 * k - 1)) (fam k) fam_card (local_cond hk)
  exact_mod_cast (transversal_ge hk S hS).trans hSb

theorem base : ∃ c : ℝ, 0 < c ∧
    (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 3 2).toNat : ℝ)) ~[atTop]
      (fun k ↦ c * k) := by
  refine ⟨2, by norm_num, ?_⟩
  refine (IsEquivalent.refl (u := fun k : ℕ => (2 : ℝ) * k)).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [bound_eq hk, ENat.toNat_coe]
  push_cast
  ring

end Erdos644Base

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R2.H1 :=
  Erdos644Base.base
