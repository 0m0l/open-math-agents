import OMAStatements.S_mo_295423
import Mathlib

/-!
A complete grid certifies a correction by identifying its disagreements with
the given clues. Restricting where those disagreements can occur lets a
decision oracle recover an optimum set one cell at a time. Without a budget,
the restricted queries are simply completion queries on the remaining clues.
The construction below also supplies a valid grid of each positive box size.
-/

open OMA.S_mo_295423

private theorem all_cells {n : ℕ} (x : Cell n) : x ∈ cells n := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [cells, List.mem_finRange]

private theorem product_size {α β : Type} (xs : List α) (ys : List β) :
    (xs.product ys).length = xs.length * ys.length := List.length_product xs ys

private theorem cell_length (n : ℕ) : (cells n).length = (n+1)^4 := by
  simp [cells, product_size]
  ring

private theorem universe_size (n : ℕ) :
    (Finset.univ : Finset (Cell n)).card = (cells n).length := by
  rw [cell_length]
  simp [Cell, Line]
  ring

private def baseGrid (n : ℕ) : Grid n :=
  fun x => (x.1.2 + x.2.1, x.1.1 + x.2.2)

private theorem base_valid (n : ℕ) : Valid (baseGrid n) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨i,j⟩⟩ hp hv
  simp [peer] at hp
  change (b+c, a+d) = (f+i, e+j) at hv
  simp only [Prod.mk.injEq] at hv ⊢
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

private theorem retained {n : ℕ} (P : Puzzle n) (D : Finset (Cell n)) (g : Grid n) :
    (∀ x a, remove P D x = some a → g x = a) ↔ wrong P g ⊆ D := by
  constructor
  · intro ok x hx
    by_contra hn
    obtain ⟨_,hbad⟩ := Finset.mem_filter.mp hx
    cases hpx : P x with
    | none => simp [hpx] at hbad
    | some a =>
      have eq := ok x a (by simp [remove, hn, hpx])
      exact hbad.2 (by simp [eq,hpx])
  · intro sub x a hx
    by_cases hin : x ∈ D
    · simp [remove,hin] at hx
    · have he : P x = some a := by simpa [remove,hin] using hx
      by_contra hn
      exact hin (sub (by simp [wrong,he,Ne.symm hn]))

private theorem solvable_remove {n : ℕ} (P : Puzzle n) (D : Finset (Cell n)) :
    Solvable (remove P D) ↔ ∃ g, Valid g ∧ wrong P g ⊆ D := by
  unfold Solvable
  exact exists_congr fun g => and_congr_right fun _ => retained P D g

private theorem cert_iff {n : ℕ} (P : Puzzle n) (k : ℕ) (D : Finset (Cell n)) (g : Grid n) :
    certify P k D g = true ↔ Valid g ∧ wrong P g ⊆ D ∧ (wrong P g).card ≤ k := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_left
  intro _
  constructor
  · intro h x y
    exact h (x,y) (List.mem_product.mpr ⟨all_cells x,all_cells y⟩)
  · intro h xy _
    exact h xy.1 xy.2

private theorem decision_iff {n : ℕ} (P : Puzzle n) (k : ℕ) (D : Finset (Cell n)) :
    (∃ g, certify P k D g = true) ↔ ∃ E ⊆ D, E.card ≤ k ∧ Solvable (remove P E) := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨hv,hs,hc⟩ := (cert_iff P k D g).mp hg
    exact ⟨wrong P g,hs,hc,(solvable_remove P _).mpr ⟨g,hv,Finset.Subset.rfl⟩⟩
  · rintro ⟨E,hED,hcard,he⟩
    obtain ⟨g,hv,hg⟩ := (solvable_remove P E).mp he
    exact ⟨g,(cert_iff P k D g).mpr ⟨hv,hg.trans hED,(Finset.card_le_card hg).trans hcard⟩⟩

private theorem remove_empty {n : ℕ} (P : Puzzle n) : remove P ∅ = P := by
  funext x
  simp [remove]

private theorem zero_iff {n : ℕ} (P : Puzzle n) :
    Solvable P ↔ ∃ g, certify P 0 Finset.univ g = true := by
  rw [decision_iff]
  constructor
  · intro h
    exact ⟨∅,Finset.empty_subset _,by simp,by simpa [remove_empty] using h⟩
  · rintro ⟨E,_,hc,he⟩
    have hE : E = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hE,remove_empty] using he

private theorem prune_spec {α : Type} [DecidableEq α] {F : Finset α → Prop}
    (ask : Finset α → Bool) (dec : ∀ D, ask D = true ↔ F D)
    (mono : ∀ {S T : Finset α}, S ⊆ T → F S → F T)
    (xs : List α) (D : Finset α) (hd : F D) :
    F (prune ask xs D) ∧ prune ask xs D ⊆ D ∧
      ∀ x ∈ xs, x ∈ prune ask xs D → ¬ F ((prune ask xs D).erase x) := by
  induction xs generalizing D with
  | nil => simp [prune,hd]
  | cons a xs ih =>
    by_cases ha : ask (D.erase a) = true
    · simp only [prune,ha,if_true]
      obtain ⟨hf,hs,hm⟩ := ih (D.erase a) ((dec _).mp ha)
      refine ⟨hf,hs.trans (Finset.erase_subset _ _),?_⟩
      intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | h
      · exact False.elim ((Finset.notMem_erase _ _) (hs hx'))
      · exact hm x h hx'
    · simp only [prune,ha]
      obtain ⟨hf,hs,hm⟩ := ih D hd
      refine ⟨hf,hs,?_⟩
      intro x hx hx'
      rcases List.mem_cons.mp hx with rfl | h
      · intro rem
        exact ha ((dec _).mpr (mono (Finset.erase_subset_erase _ hs) rem))
      · exact hm x h hx'

private theorem budget_spec (a : ℕ → Bool) (C : ℕ) (hc : a C = true) :
    a (leastBudget a C) = true ∧ ∀ t, a t = true → leastBudget a C ≤ t := by
  have hmem : leastBudget a C ∈ budgets a C := Finset.min'_mem _ _
  have hC : C ∈ budgets a C := Finset.mem_insert_self _ _
  have hbound : leastBudget a C ≤ C := Finset.min'_le _ _ hC
  constructor
  · rcases Finset.mem_insert.mp hmem with he | hm
    · simpa [he] using hc
    · exact (Finset.mem_filter.mp hm).2
  · intro t ht
    by_cases h : t ≤ C
    · apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht⟩
    · omega

private theorem opt_correct {n : ℕ} (P : Puzzle n) (ask : ℕ → Finset (Cell n) → Bool)
    (dec : ∀ k D, ask k D = true ↔ ∃ g, certify P k D g = true) :
    Solvable (remove P (minimum ask)) ∧
      ∀ T, Solvable (remove P T) → (minimum ask).card ≤ T.card := by
  let C := (cells n).length
  let k := leastBudget (fun t => ask t Finset.univ) C
  let M := minimum ask
  have yes : ask C Finset.univ = true := by
    apply (dec _ _).mpr
    refine ⟨baseGrid n,(cert_iff _ _ _ _).mpr ⟨base_valid _,Finset.subset_univ _,?_⟩⟩
    change (wrong P (baseGrid n)).card ≤ (cells n).length
    rw [← universe_size]
    exact Finset.card_le_card (Finset.subset_univ _)
  obtain ⟨hk,hbest⟩ := budget_spec (fun t => ask t Finset.univ) C yes
  let F : Finset (Cell n) → Prop := fun D => ∃ g, certify P k D g = true
  have mono : ∀ {S T}, S ⊆ T → F S → F T := by
    intro S T hST hex
    obtain ⟨E,hES,he,hr⟩ := (decision_iff P k S).mp hex
    exact (decision_iff P k T).mpr ⟨E,hES.trans hST,he,hr⟩
  obtain ⟨hf,_,hm⟩ := prune_spec (F := F) (ask k) (dec k) mono (cells n) Finset.univ ((dec _ _).mp hk)
  obtain ⟨g,hg⟩ := hf
  obtain ⟨hv,hs,hc⟩ := (cert_iff P k M g).mp hg
  have eq : M = wrong P g := by
    apply Finset.Subset.antisymm _ hs
    intro x hx
    by_contra hn
    apply hm x (all_cells x) hx
    exact ⟨g,(cert_iff _ _ _ _).mpr ⟨hv,Finset.subset_erase.mpr ⟨hs,hn⟩,hc⟩⟩
  refine ⟨(solvable_remove P M).mpr ⟨g,hv,hs⟩,?_⟩
  intro T hT
  change M.card ≤ T.card
  rw [eq]
  apply hc.trans
  apply hbest
  apply (dec _ _).mpr
  exact (decision_iff _ _ _).mpr ⟨T,Finset.subset_univ _,le_rfl,hT⟩

private theorem minimal_correct {n : ℕ} (P : Puzzle n) (ask : Finset (Cell n) → Bool)
    (dec : ∀ D, ask D = true ↔ Solvable (remove P D)) :
    let M := prune ask (cells n) Finset.univ
    Solvable (remove P M) ∧ (∀ x ∈ M, ¬ Solvable (remove P (M.erase x))) ∧
      (M = ∅ ↔ Solvable P) := by
  let M := prune ask (cells n) Finset.univ
  let F : Finset (Cell n) → Prop := fun D => Solvable (remove P D)
  have mono : ∀ {S T}, S ⊆ T → F S → F T := by
    intro S T hs h
    obtain ⟨g,hv,hg⟩ := (solvable_remove P S).mp h
    exact (solvable_remove P T).mpr ⟨g,hv,hg.trans hs⟩
  have hd : F Finset.univ := (solvable_remove P _).mpr ⟨baseGrid n,base_valid _,Finset.subset_univ _⟩
  obtain ⟨hf,_,hm⟩ := prune_spec (F := F) ask dec mono (cells n) Finset.univ hd
  have necessary : ∀ x ∈ M, ¬ F (M.erase x) := fun x hx => hm x (all_cells x) hx
  refine ⟨hf,necessary,?_,?_⟩
  · intro hM
    change M = ∅ at hM
    change Solvable (remove P M) at hf
    simpa [hM,remove_empty] using hf
  · intro hP
    change M = ∅
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply necessary x hx
    exact mono (Finset.empty_subset _) (by simpa [F,remove_empty] using hP)

private theorem wrong_some {n : ℕ} {P : Puzzle n} {x : Cell n} {a : Line n}
    (g : Grid n) (h : P x = some a) : x ∈ wrong P g ↔ g x ≠ a := by
  simp [wrong,h,ne_comm]

private theorem duplicate_test {n : ℕ} (P : Puzzle n) (x y : Cell n)
    (hne : x ≠ y) (hr : x.1 = y.1) (hx : P x = none) (hy : P y = none) :
    (∀ a, ¬ Solvable (duplicate P x y a)) ∧
    (Solvable P ↔ ∃ a g, certify (duplicate P x y a) 1 Finset.univ g = true) := by
  have hp : peer x y = true := by simp [peer,hr]
  constructor
  · rintro a ⟨g,hv,he⟩
    have gx := he x a (by simp [duplicate])
    have gy := he y a (by simp [duplicate])
    exact hne (hv x y hp (gx.trans gy.symm))
  constructor
  · rintro ⟨g,hv,he⟩
    let Q := duplicate P x y (g x)
    have hbad : wrong Q g ⊆ {y} := by
      intro z hz
      by_cases ey : z = y
      · simp [ey]
      by_cases ex : z = x
      · subst z
        exact False.elim (((wrong_some g (show Q x = some (g x) by simp [Q,duplicate])).mp hz) rfl)
      have same : Q z = P z := by simp [Q,duplicate,ex,ey]
      cases h : P z with
      | none =>
        have : Q z = none := same.trans h
        simp [wrong,this] at hz
      | some a =>
        exact False.elim (((wrong_some g (same.trans h)).mp hz) (he z a h))
    refine ⟨g x,g,(cert_iff Q 1 _ g).mpr ⟨hv,Finset.subset_univ _,?_⟩⟩
    simpa using Finset.card_le_card hbad
  · rintro ⟨a,g,hg⟩
    let Q := duplicate P x y a
    obtain ⟨hv,_,hcard⟩ := (cert_iff Q 1 _ g).mp hg
    have bad : x ∈ wrong Q g ∨ y ∈ wrong Q g := by
      by_cases ex : g x = a
      · right
        apply (wrong_some g (show Q y = some a by simp [Q,duplicate])).mpr
        intro ey
        exact hne (hv x y hp (ex.trans ey.symm))
      · exact Or.inl ((wrong_some g (show Q x = some a by simp [Q,duplicate])).mpr ex)
    refine ⟨g,hv,?_⟩
    intro z b h
    have zx : z ≠ x := by rintro rfl; simp [hx] at h
    have zy : z ≠ y := by rintro rfl; simp [hy] at h
    have zclue : Q z = some b := by simpa [Q,duplicate,zx,zy] using h
    by_contra ne
    have bz := (wrong_some g zclue).mpr ne
    rcases bad with bx | by'
    · exact zx ((Finset.card_le_one_iff.mp hcard) bz bx)
    · exact zy ((Finset.card_le_one_iff.mp hcard) bz by')

private theorem forced_test {n : ℕ} (P : Puzzle n)
    (hs : ∀ r i j, P (r,i) = none → P (r,j) = none → i = j) :
    Solvable P ↔ Valid (forcedRows P) := by
  constructor
  · rintro ⟨g,hv,he⟩
    have eq : forcedRows P = g := by
      funext x
      obtain ⟨r,c⟩ := x
      cases h : P (r,c) with
      | some a => simp [forcedRows,h,he _ _ h]
      | none =>
        have inj : Function.Injective (fun j : Line n => g (r,j)) := by
          intro i j hij
          exact congrArg Prod.snd (hv (r,i) (r,j) (by simp [peer]) hij)
        have hsum : (∑ j : Line n, g (r,j)) = ∑ a : Line n, a :=
          Fintype.sum_bijective (fun j => g (r,j)) (Finite.injective_iff_bijective.mp inj)
            (fun j => g (r,j)) id (fun _ => rfl)
        have hd : (∑ j : Line n, (g (r,j) - (P (r,j)).getD 0)) = g (r,c) := by
          rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
          · simp [h]
          · intro j _ hj
            cases ep : P (r,j) with
            | none => exact False.elim (hj (hs r j c ep h))
            | some a => simp [he _ _ ep]
        simpa [forcedRows,h,← hsum,← Finset.sum_sub_distrib] using hd
    simpa [eq] using hv
  · intro hv
    refine ⟨forcedRows P,hv,?_⟩
    intro x a h
    simp [forcedRows,h]

theorem OMA.solution : type_of% @OMA.S_mo_295423.main := by
  intro n P
  exact ⟨cell_length n, by rw [product_size,cell_length],
    decision_iff P, zero_iff P, opt_correct P, minimal_correct P, duplicate_test P, forced_test P⟩
