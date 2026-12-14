import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R5.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R5
-- Credit: @longvvy

/-!
# Local median orders of finite tournaments (Havet–Thomassé, property (M2))

Every finite nonempty tournament `G` on `n` vertices admits a vertex ordering
`σ 0, σ 1, …, σ (n - 1)` such that for every `0 ≤ i < j < n`:
1. `σ i` beats at least half of `{σ (i + 1), …, σ j}`, and
2. `σ j` is beaten by at least half of `{σ i, …, σ (j - 1)}`.

Proof: choose a bijection `e : Fin n ≃ V` maximizing the number of forward arcs
`#{(a, b) | a < b ∧ G.Adj (e a) (e b)}`. Moving `e i` to position `j` (shifting
`i+1..j` left by 1) only reverses the relative order between `e i` and `e k` for
`k ∈ (i, j]`, so maximality yields the first inequality; moving `e j` to position `i`
(shifting `i..j-1` right by 1) only reverses the relative order between `e k` and `e j`
for `k ∈ [i, j)`, yielding the second inequality.
-/

namespace OMA.SumnerR5H1

open Finset

/-- Number of forward arcs of `G` under an ordering `e : Fin n ≃ V`. -/
private def forwardScore {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ G.Adj (e u) (e v) then 1 else 0

/-- Cyclic left-shift on the interval `[i, j]` inside `Fin n`:
maps `i..j-1` up by `1`, maps `j` to `i`, and fixes everything outside `[i, j]`. -/
private def shiftLeft {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) : Fin n ≃ Fin n where
  toFun x :=
    if h1 : i ≤ x.1 ∧ x.1 < j then ⟨x.1 + 1, by omega⟩
    else if x.1 = j then ⟨i, by omega⟩
    else x
  invFun y :=
    if y.1 = i then ⟨j, hj⟩
    else if h2 : i < y.1 ∧ y.1 ≤ j then ⟨y.1 - 1, by omega⟩
    else y
  left_inv x := by
    ext
    dsimp only
    by_cases h1 : i ≤ x.1 ∧ x.1 < j
    · simp only [dif_pos h1]
      have hne : x.1 + 1 ≠ i := by omega
      have h2 : i < x.1 + 1 ∧ x.1 + 1 ≤ j := by omega
      simp only [if_neg hne, dif_pos h2]
      omega
    · simp only [dif_neg h1]
      by_cases h2 : x.1 = j
      · simp [h2]
      · simp only [if_neg h2]
        have h3 : x.1 ≠ i := by omega
        have h4 : ¬ (i < x.1 ∧ x.1 ≤ j) := by omega
        simp only [if_neg h3, dif_neg h4]
  right_inv y := by
    ext
    dsimp only
    by_cases h1 : y.1 = i
    · simp [h1]
    · simp only [if_neg h1]
      by_cases h2 : i < y.1 ∧ y.1 ≤ j
      · simp only [dif_pos h2]
        have h3 : i ≤ y.1 - 1 ∧ y.1 - 1 < j := by omega
        simp only [dif_pos h3]
        omega
      · simp only [dif_neg h2]
        have h3 : ¬ (i ≤ y.1 ∧ y.1 < j) := by omega
        have h4 : y.1 ≠ j := by omega
        simp only [dif_neg h3, if_neg h4]

private lemma shiftLeft_val {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (x : Fin n) :
    ((shiftLeft i j hij hj) x).1 =
      if i ≤ x.1 ∧ x.1 < j then x.1 + 1 else if x.1 = j then i else x.1 := by
  simp only [shiftLeft, Equiv.coe_fn_mk]
  by_cases h1 : i ≤ x.1 ∧ x.1 < j
  · simp [h1]
  · by_cases h2 : x.1 = j <;> simp [h1, h2]

private lemma shiftLeft_symm_val {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (y : Fin n) :
    ((shiftLeft i j hij hj).symm y).1 =
      if y.1 = i then j else if i < y.1 ∧ y.1 ≤ j then y.1 - 1 else y.1 := by
  simp only [shiftLeft, Equiv.coe_fn_symm_mk]
  by_cases h1 : y.1 = i
  · simp [h1]
  · by_cases h2 : i < y.1 ∧ y.1 ≤ j <;> simp [h1, h2]

private lemma forwardScore_comp {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) (π : Fin n ≃ Fin n) :
    forwardScore G (π.trans e) =
      ∑ u : Fin n, ∑ v : Fin n, if π.symm u < π.symm v ∧ G.Adj (e u) (e v) then 1 else 0 := by
  unfold forwardScore
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- General score comparison identity for a reindexing `φ : Fin n ≃ Fin n`. -/
private lemma score_diff_eq {V : Type} {n : ℕ} (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin n ≃ V) (φ : Fin n ≃ Fin n) :
    (∑ u : Fin n, ∑ v : Fin n, if φ u < φ v ∧ G.Adj (e u) (e v) then 1 else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if u < v ∧ ¬ (φ u < φ v) ∧ G.Adj (e u) (e v) then 1 else 0) =
    forwardScore G e +
      (∑ u : Fin n, ∑ v : Fin n, if ¬ (u < v) ∧ φ u < φ v ∧ G.Adj (e u) (e v) then 1 else 0) := by
  unfold forwardScore
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : u < v <;> by_cases h2 : φ u < φ v <;> by_cases h3 : G.Adj (e u) (e v) <;>
    simp [h1, h2, h3]

private lemma shiftLeft_symm_drop {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (u < v ∧ ¬ ((shiftLeft i j hij hj).symm u < (shiftLeft i j hij hj).symm v)) ↔
      (u.1 = i ∧ i < v.1 ∧ v.1 ≤ j) := by
  simp only [Fin.lt_def, shiftLeft_symm_val]
  split_ifs <;> omega

private lemma shiftLeft_symm_gain {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (¬ (u < v) ∧ (shiftLeft i j hij hj).symm u < (shiftLeft i j hij hj).symm v) ↔
      (v.1 = i ∧ i < u.1 ∧ u.1 ≤ j) := by
  simp only [Fin.lt_def, shiftLeft_symm_val]
  split_ifs <;> omega

private lemma shiftLeft_drop {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (u < v ∧ ¬ ((shiftLeft i j hij hj) u < (shiftLeft i j hij hj) v)) ↔
      (v.1 = j ∧ i ≤ u.1 ∧ u.1 < j) := by
  simp only [Fin.lt_def, shiftLeft_val]
  split_ifs <;> omega

private lemma shiftLeft_gain {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) (u v : Fin n) :
    (¬ (u < v) ∧ (shiftLeft i j hij hj) u < (shiftLeft i j hij hj) v) ↔
      (u.1 = j ∧ i ≤ v.1 ∧ v.1 < j) := by
  simp only [Fin.lt_def, shiftLeft_val]
  split_ifs <;> omega

private lemma sum_fin_Ioc_eq {n : ℕ} (i j : ℕ) (hj : j < n) (P : ℕ → Prop) [DecidablePred P] :
    (∑ v : Fin n, if i < v.1 ∧ v.1 ≤ j ∧ P v.1 then 1 else 0) =
      #((Finset.Ioc i j).filter P) := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioc] at hv ⊢
    exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk.1.1, hk.1.2, hk.2⟩

private lemma sum_fin_Ico_eq {n : ℕ} (i j : ℕ) (hj : j < n) (P : ℕ → Prop) [DecidablePred P] :
    (∑ v : Fin n, if i ≤ v.1 ∧ v.1 < j ∧ P v.1 then 1 else 0) =
      #((Finset.Ico i j).filter P) := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hv ⊢
    exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    refine ⟨⟨k, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk.1.1, hk.1.2, hk.2⟩

private lemma card_filter_add_compl {α : Type*} [DecidableEq α] (s : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ s, Q x ↔ ¬ P x) :
    #(s.filter P) + #(s.filter Q) = #s := by
  have hdisj : Disjoint (s.filter P) (s.filter Q) := by
    rw [Finset.disjoint_left]
    intro x hP hQ
    exact (hPQ x (Finset.mem_filter.mp hP).1).mp (Finset.mem_filter.mp hQ).2
      (Finset.mem_filter.mp hP).2
  have hunion : s.filter P ∪ s.filter Q = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hp : P x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, (hPQ x hx).mpr hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem main : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 := by
  intro V _ _ G _ hcard hG
  set n := Fintype.card V
  have hne : (Finset.univ : Finset (Fin n ≃ V)).Nonempty :=
    ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
  obtain ⟨e, _, hmax⟩ := Finset.exists_max_image Finset.univ (forwardScore G) hne
  let σ : ℕ → V := fun k => if hk : k < n then e ⟨k, hk⟩ else e ⟨0, hcard⟩
  have hσ_val : ∀ (k : ℕ) (hk : k < n), σ k = e ⟨k, hk⟩ := fun k hk => dif_pos hk
  refine ⟨σ, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < n := ha
    have hb' : b < n := hb
    rw [hσ_val a ha', hσ_val b hb'] at hab
    exact congrArg Fin.val (e.injective hab)
  · intro i j hij hj
    have hi : i < n := lt_trans hij hj
    let π := shiftLeft i j hij hj
    constructor
    · -- First inequality: move `e i` right to position `j` using `π = shiftLeft i j`
      have hle : forwardScore G (π.trans e) ≤ forwardScore G e := hmax (π.trans e) (Finset.mem_univ _)
      have hdiff := score_diff_eq G e π.symm
      rw [← forwardScore_comp G e π] at hdiff
      have hdrop :
          (∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ ¬ (π.symm u < π.symm v) ∧ G.Adj (e u) (e v) then 1 else 0) =
          #((Finset.Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · rw [← sum_fin_Ioc_eq i j hj (fun k => G.Adj (σ i) (σ k))]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hiff : (⟨i, hi⟩ < v ∧ ¬ (π.symm ⟨i, hi⟩ < π.symm v) ∧ G.Adj (e ⟨i, hi⟩) (e v)) ↔
              (i < v.1 ∧ v.1 ≤ j ∧ G.Adj (σ i) (σ v.1)) := by
            rw [← and_assoc, shiftLeft_symm_drop i j hij hj ⟨i, hi⟩ v]
            simp [hσ_val i hi, hσ_val v.1 v.2, and_assoc]
          simp only [hiff]
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg]
          intro h
          have := (shiftLeft_symm_drop i j hij hj u v).mp ⟨h.1, h.2.1⟩
          exact hu (Fin.ext this.1)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgain :
          (∑ u : Fin n, ∑ v : Fin n,
            if ¬ (u < v) ∧ π.symm u < π.symm v ∧ G.Adj (e u) (e v) then 1 else 0) =
          #((Finset.Ioc i j).filter (fun k => G.Adj (σ k) (σ i))) := by
        rw [Finset.sum_comm, Finset.sum_eq_single ⟨i, hi⟩]
        · rw [← sum_fin_Ioc_eq i j hj (fun k => G.Adj (σ k) (σ i))]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hiff : (¬ (u < ⟨i, hi⟩) ∧ π.symm u < π.symm ⟨i, hi⟩ ∧ G.Adj (e u) (e ⟨i, hi⟩)) ↔
              (i < u.1 ∧ u.1 ≤ j ∧ G.Adj (σ u.1) (σ i)) := by
            rw [← and_assoc, shiftLeft_symm_gain i j hij hj u ⟨i, hi⟩]
            simp [hσ_val i hi, hσ_val u.1 u.2, and_assoc]
          simp only [hiff]
        · intro v _ hv
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [if_neg]
          intro h
          have := (shiftLeft_symm_gain i j hij hj u v).mp ⟨h.1, h.2.1⟩
          exact hv (Fin.ext this.1)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdrop, hgain] at hdiff
      have hsum :
          #((Finset.Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) +
            #((Finset.Ioc i j).filter (fun k => G.Adj (σ k) (σ i))) = j - i := by
        have hc := card_filter_add_compl (Finset.Ioc i j)
          (fun k => G.Adj (σ i) (σ k)) (fun k => G.Adj (σ k) (σ i)) (fun k hk => by
            rw [Finset.mem_Ioc] at hk
            have hk_lt : k < n := by omega
            have hne_ik : σ k ≠ σ i := by
              rw [hσ_val k hk_lt, hσ_val i hi]
              intro heq
              have := congrArg Fin.val (e.injective heq)
              dsimp at this
              omega
            exact hG.2 (σ k) (σ i) hne_ik)
        simpa [Nat.card_Ioc] using hc
      omega
    · -- Second inequality: move `e j` left to position `i` using `π.symm`
      have hle : forwardScore G (π.symm.trans e) ≤ forwardScore G e :=
        hmax (π.symm.trans e) (Finset.mem_univ _)
      have hdiff := score_diff_eq G e π
      have hcomp : forwardScore G (π.symm.trans e) =
          ∑ u : Fin n, ∑ v : Fin n, if π u < π v ∧ G.Adj (e u) (e v) then 1 else 0 := by
        simpa using forwardScore_comp G e π.symm
      rw [← hcomp] at hdiff
      have hdrop :
          (∑ u : Fin n, ∑ v : Fin n,
            if u < v ∧ ¬ (π u < π v) ∧ G.Adj (e u) (e v) then 1 else 0) =
          #((Finset.Ico i j).filter (fun k => G.Adj (σ k) (σ j))) := by
        rw [Finset.sum_comm, Finset.sum_eq_single ⟨j, hj⟩]
        · rw [← sum_fin_Ico_eq i j hj (fun k => G.Adj (σ k) (σ j))]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hiff : (u < ⟨j, hj⟩ ∧ ¬ (π u < π ⟨j, hj⟩) ∧ G.Adj (e u) (e ⟨j, hj⟩)) ↔
              (i ≤ u.1 ∧ u.1 < j ∧ G.Adj (σ u.1) (σ j)) := by
            rw [← and_assoc, shiftLeft_drop i j hij hj u ⟨j, hj⟩]
            simp [hσ_val j hj, hσ_val u.1 u.2, and_assoc]
          simp only [hiff]
        · intro v _ hv
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [if_neg]
          intro h
          have := (shiftLeft_drop i j hij hj u v).mp ⟨h.1, h.2.1⟩
          exact hv (Fin.ext this.1)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgain :
          (∑ u : Fin n, ∑ v : Fin n,
            if ¬ (u < v) ∧ π u < π v ∧ G.Adj (e u) (e v) then 1 else 0) =
          #((Finset.Ico i j).filter (fun k => G.Adj (σ j) (σ k))) := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · rw [← sum_fin_Ico_eq i j hj (fun k => G.Adj (σ j) (σ k))]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hiff : (¬ (⟨j, hj⟩ < v) ∧ π ⟨j, hj⟩ < π v ∧ G.Adj (e ⟨j, hj⟩) (e v)) ↔
              (i ≤ v.1 ∧ v.1 < j ∧ G.Adj (σ j) (σ v.1)) := by
            rw [← and_assoc, shiftLeft_gain i j hij hj ⟨j, hj⟩ v]
            simp [hσ_val j hj, hσ_val v.1 v.2, and_assoc]
          simp only [hiff]
        · intro u _ hu
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg]
          intro h
          have := (shiftLeft_gain i j hij hj u v).mp ⟨h.1, h.2.1⟩
          exact hu (Fin.ext this.1)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdrop, hgain] at hdiff
      have hsum :
          #((Finset.Ico i j).filter (fun k => G.Adj (σ k) (σ j))) +
            #((Finset.Ico i j).filter (fun k => G.Adj (σ j) (σ k))) = j - i := by
        have hc := card_filter_add_compl (Finset.Ico i j)
          (fun k => G.Adj (σ k) (σ j)) (fun k => G.Adj (σ j) (σ k)) (fun k hk => by
            rw [Finset.mem_Ico] at hk
            have hk_lt : k < n := by omega
            have hne_jk : σ j ≠ σ k := by
              rw [hσ_val j hj, hσ_val k hk_lt]
              intro heq
              have := congrArg Fin.val (e.injective heq)
              dsimp at this
              omega
            exact hG.2 (σ j) (σ k) hne_jk)
        simpa [Nat.card_Ico] using hc
      omega

end OMA.SumnerR5H1

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 :=
  OMA.SumnerR5H1.main
