import OMAReductions.R_oeis_a324965_R1

-- Step oeis-a324965.R1.H2: hypothesis H2 of reduction oeis-a324965.R1
-- Credit: @chenyangsu
-- H2 := ∀ n : ℕ, 13 ≤ n → n < 32 → a n ≤ A324918 n

namespace OMA.H2Proof

open OMA.S_oeis_a324965 OMA.R_oeis_a324965_R1 Classical

/-! ### Module 1: Basic properties of stackSort -/

private lemma stackSortAux_nil (fuel : ℕ) : stackSortAux fuel [] = [] := by
  cases fuel <;> rfl

private lemma stackSort_nil : stackSort [] = [] := rfl

private lemma max?_spec {L : List ℕ} (hne : L ≠ []) :
    ∃ m, L.max? = some m ∧ m ∈ L ∧ ∀ x ∈ L, x ≤ m := by
  have hnone : L.max? ≠ none := fun h => hne (List.max?_eq_none_iff.mp h)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hnone
  refine ⟨m, hm, List.max?_mem hm, ?_⟩
  exact (List.max?_le_iff hm).mp le_rfl

private lemma max?_eq_some_of_mem_le {L : List ℕ} {m : ℕ}
    (hm : m ∈ L) (hle : ∀ x ∈ L, x ≤ m) : L.max? = some m := by
  obtain ⟨k, hk, hk_mem, hk_le⟩ := max?_spec (List.ne_nil_of_mem hm)
  have heq : k = m := le_antisymm (hle k hk_mem) (hk_le m hm)
  rw [hk, heq]

private lemma max?_eq_some_split {A B : List ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, x < m) (hB : ∀ x ∈ B, x < m) : (A ++ m :: B).max? = some m := by
  apply max?_eq_some_of_mem_le (by simp)
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with h | rfl | h
  · exact le_of_lt (hA x h)
  · exact le_rfl
  · exact le_of_lt (hB x h)

private lemma takeWhile_ne_split {A B : List ℕ} {m : ℕ} (hA : ∀ x ∈ A, x < m) :
    (A ++ m :: B).takeWhile (fun x => x != m) = A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hne : (a != m) = true := by
      have hlt := hA a (by simp)
      simp [Nat.ne_of_lt hlt]
    simp [hne, ih (fun x hx => hA x (by simp [hx]))]

private lemma dropWhile_ne_split {A B : List ℕ} {m : ℕ} (hA : ∀ x ∈ A, x < m) :
    ((A ++ m :: B).dropWhile (fun x => x != m)).drop 1 = B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have hne : (a != m) = true := by
      have hlt := hA a (by simp)
      simp [Nat.ne_of_lt hlt]
    simp [hne, ih (fun x hx => hA x (by simp [hx]))]

private lemma length_takeWhile_lt_of_mem {L : List ℕ} {m : ℕ} (hm : m ∈ L) :
    (L.takeWhile (fun x => x != m)).length < L.length := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    by_cases h : a = m
    · subst h; simp
    · have hne : (a != m) = true := by simp [h]
      simp only [List.takeWhile, hne, List.length_cons]
      have hm' : m ∈ L := by
        simp only [List.mem_cons] at hm
        exact hm.resolve_left (Ne.symm h)
      exact Nat.succ_lt_succ (ih hm')

private lemma dropWhile_ne_nil_of_mem {L : List ℕ} {m : ℕ} (hm : m ∈ L) :
    L.dropWhile (fun x => x != m) ≠ [] := by
  induction L with
  | nil => simp at hm
  | cons a L ih =>
    by_cases h : a = m
    · subst h; simp
    · have hne : (a != m) = true := by simp [h]
      simp only [List.dropWhile, hne]
      have hm' : m ∈ L := by
        simp only [List.mem_cons] at hm
        exact hm.resolve_left (Ne.symm h)
      exact ih hm'

private lemma length_drop_dropWhile_lt_of_mem {L : List ℕ} {m : ℕ} (hm : m ∈ L) :
    ((L.dropWhile (fun x => x != m)).drop 1).length < L.length := by
  have hne := dropWhile_ne_nil_of_mem hm
  have hcat := List.takeWhile_append_dropWhile (p := fun x => x != m) (l := L)
  have hlen : (L.takeWhile (fun x => x != m)).length + (L.dropWhile (fun x => x != m)).length = L.length := by
    rw [← List.length_append, hcat]
  have hpos : 0 < (L.dropWhile (fun x => x != m)).length := List.length_pos_of_ne_nil hne
  simp only [List.length_drop]
  omega

private lemma stackSortAux_eq_of_le :
    ∀ n : ℕ, ∀ L : List ℕ, L.length ≤ n → ∀ fuel : ℕ, L.length ≤ fuel →
      stackSortAux fuel L = stackSort L := by
  intro n
  induction n with
  | zero =>
    intro L hL fuel _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [stackSortAux_nil, stackSort_nil]
  | succ n ih =>
    intro L hL fuel hfuel
    cases hLnil : L with
    | nil => rw [stackSortAux_nil, stackSort_nil]
    | cons a L' =>
      rw [← hLnil]
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rw [hLnil] at hfuel; simp at hfuel; omega⟩
      have hlen_pos : 1 ≤ L.length := by rw [hLnil]; simp
      have hne : L ≠ [] := by rw [hLnil]; simp
      obtain ⟨m, hm, hm_mem, _⟩ := max?_spec hne
      have hlt1 := length_takeWhile_lt_of_mem hm_mem
      have hlt2 := length_drop_dropWhile_lt_of_mem hm_mem
      have hstep : stackSortAux (f + 1) L =
          stackSortAux f (L.takeWhile (fun x => x != m)) ++
            stackSortAux f ((L.dropWhile (fun x => x != m)).drop 1) ++ [m] := by
        simp only [stackSortAux, hm]
      have hstep' : stackSort L =
          stackSortAux (L.length - 1) (L.takeWhile (fun x => x != m)) ++
            stackSortAux (L.length - 1) ((L.dropWhile (fun x => x != m)).drop 1) ++ [m] := by
        unfold stackSort
        obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
        rw [hk]
        simp only [stackSortAux, hm, Nat.add_sub_cancel]
      rw [hstep, hstep']
      rw [ih _ (by omega) f (by omega), ih _ (by omega) (L.length - 1) (by omega),
          ih _ (by omega) f (by omega), ih _ (by omega) (L.length - 1) (by omega)]

private lemma stackSort_split {A B : List ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, x < m) (hB : ∀ x ∈ B, x < m) :
    stackSort (A ++ m :: B) = stackSort A ++ stackSort B ++ [m] := by
  have hmax := max?_eq_some_split hA hB
  have hlen : (A ++ m :: B).length = (A.length + B.length) + 1 := by simp; omega
  conv_lhs => unfold stackSort; rw [hlen]
  simp only [stackSortAux, hmax, takeWhile_ne_split hA, dropWhile_ne_split hA]
  rw [stackSortAux_eq_of_le A.length A le_rfl (A.length + B.length) (by omega),
      stackSortAux_eq_of_le B.length B le_rfl (A.length + B.length) (by omega)]

private lemma exists_max_split_of_nodup {L : List ℕ} (hnd : L.Nodup) (hne : L ≠ []) :
    ∃ A B m, L = A ++ m :: B ∧ (∀ x ∈ A, x < m) ∧ (∀ x ∈ B, x < m) := by
  obtain ⟨m, _, hm_mem, hle⟩ := max?_spec hne
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm_mem
  have hnd' := List.nodup_append.mp hnd
  have hmA : m ∉ A := fun h => hnd'.2.2 m h m (by simp) rfl
  have hmB : m ∉ B := (List.nodup_cons.mp hnd'.2.1).1
  refine ⟨A, B, m, rfl, ?_, ?_⟩
  · intro x hx
    exact lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hmA (h ▸ hx))
  · intro x hx
    exact lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hmB (h ▸ hx))

private lemma stackSort_perm_of_nodup :
    ∀ n : ℕ, ∀ L : List ℕ, L.length ≤ n → L.Nodup → (stackSort L).Perm L := by
  intro n
  induction n with
  | zero =>
    intro L hL _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [stackSort_nil]
  | succ n ih =>
    intro L hL hnd
    by_cases hne : L = []
    · subst hne; simp [stackSort_nil]
    · obtain ⟨A, B, m, rfl, hA, hB⟩ := exists_max_split_of_nodup hnd hne
      rw [stackSort_split hA hB]
      have hndA : A.Nodup := (List.nodup_append.mp hnd).1
      have hndB : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hlenA : A.length ≤ n := by simp at hL; omega
      have hlenB : B.length ≤ n := by simp at hL; omega
      have hpA := ih A hlenA hndA
      have hpB := ih B hlenB hndB
      have h1 : (stackSort A ++ stackSort B ++ [m]).Perm (A ++ B ++ [m]) :=
        (hpA.append hpB).append_right [m]
      have h2 : (A ++ B ++ [m]).Perm (A ++ m :: B) := by
        rw [List.append_assoc]
        exact List.Perm.append_left A (List.perm_append_singleton m B)
      exact h1.trans h2

private lemma stackSort_perm {L : List ℕ} (hnd : L.Nodup) : (stackSort L).Perm L :=
  stackSort_perm_of_nodup L.length L le_rfl hnd

private lemma stackSort_map_strictMono :
    ∀ n : ℕ, ∀ (L : List ℕ) (f : ℕ → ℕ), L.length ≤ n → L.Nodup → StrictMono f →
      stackSort (L.map f) = (stackSort L).map f := by
  intro n
  induction n with
  | zero =>
    intro L f hL _ _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [stackSort_nil]
  | succ n ih =>
    intro L f hL hnd hf
    by_cases hne : L = []
    · subst hne; simp [stackSort_nil]
    · obtain ⟨A, B, m, rfl, hA, hB⟩ := exists_max_split_of_nodup hnd hne
      have hfA : ∀ x ∈ A.map f, x < f m := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hf (hA y hy)
      have hfB : ∀ x ∈ B.map f, x < f m := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hf (hB y hy)
      have hndA : A.Nodup := (List.nodup_append.mp hnd).1
      have hndB : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hlenA : A.length ≤ n := by simp at hL; omega
      have hlenB : B.length ≤ n := by simp at hL; omega
      rw [List.map_append, List.map_cons, stackSort_split hfA hfB, stackSort_split hA hB]
      rw [ih A f hlenA hndA hf, ih B f hlenB hndB hf]
      simp

private lemma stackSort_append_max {P : List ℕ} {m : ℕ} (hP : ∀ x ∈ P, x < m) :
    stackSort (P ++ [m]) = stackSort P ++ [m] := by
  have h := stackSort_split (A := P) (B := []) (m := m) hP (by simp)
  simpa [stackSort_nil] using h

private lemma stackSort_cons_max {M : List ℕ} {m : ℕ} (hM : ∀ x ∈ M, x < m) :
    stackSort (m :: M) = stackSort M ++ [m] := by
  have h := stackSort_split (A := []) (B := M) (m := m) (by simp) hM
  simpa [stackSort_nil] using h

private lemma stackSort_ends_with_max {L : List ℕ} {m : ℕ}
    (hnd : L.Nodup) (hm : m ∈ L) (hle : ∀ x ∈ L, x ≤ m) :
    ∃ Q : List ℕ, stackSort L = Q ++ [m] := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
  have hnd' := List.nodup_append.mp hnd
  have hmA : m ∉ A := fun h => hnd'.2.2 m h m (by simp) rfl
  have hmB : m ∉ B := (List.nodup_cons.mp hnd'.2.1).1
  have hA : ∀ x ∈ A, x < m := fun x hx => lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hmA (h ▸ hx))
  have hB : ∀ x ∈ B, x < m := fun x hx => lt_of_le_of_ne (hle x (by simp [hx])) (fun h => hmB (h ▸ hx))
  exact ⟨stackSort A ++ stackSort B, stackSort_split hA hB⟩

private lemma exists_concat_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ P : List α, ∃ x : α, L = P ++ [x] :=
  ⟨L.dropLast, L.getLast h, (List.dropLast_append_getLast h).symm⟩

/-! ### Module 2: Fertility, Top-Element Splitting, Catalan, and Decomposition Lemma -/

noncomputable def fert (π : List ℕ) : ℕ :=
  (π.permutations.toFinset.filter (fun σ => stackSort σ = π)).card

private lemma fert_nil : fert [] = 1 := by
  unfold fert
  have h : ([].permutations.toFinset.filter (fun σ => stackSort σ = [])) = {[]} := by
    ext σ
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations, List.perm_nil,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, stackSort_nil⟩
  rw [h, Finset.card_singleton]

private lemma perm_map_exists {τ π : List ℕ} {f : ℕ → ℕ} (h : τ.Perm (π.map f)) :
    ∃ σ : List ℕ, σ.Perm π ∧ σ.map f = τ := by
  induction τ generalizing π with
  | nil =>
    have hnil : π.map f = [] := (List.Perm.nil_eq h).symm
    have hπ : π = [] := List.map_eq_nil_iff.mp hnil
    exact ⟨[], by simp [hπ], rfl⟩
  | cons a τ ih =>
    have ha : a ∈ π.map f := h.subset (by simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
    have hperm' : (f x :: τ).Perm (f x :: (P ++ Q).map f) := by
      refine h.trans ?_
      rw [List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    have hτ : τ.Perm ((P ++ Q).map f) := (List.perm_cons (f x)).mp hperm'
    obtain ⟨σ', hσ'_perm, hσ'_map⟩ := ih hτ
    refine ⟨x :: σ', ?_, by simp [hσ'_map]⟩
    exact (hσ'_perm.cons x).trans List.perm_middle.symm

private lemma fert_map_strictMono {π : List ℕ} {f : ℕ → ℕ}
    (hnd : π.Nodup) (hf : StrictMono f) : fert (π.map f) = fert π := by
  unfold fert
  symm
  refine Finset.card_bij (fun σ _ => σ.map f) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hσ ⊢
    refine ⟨hσ.1.map f, ?_⟩
    have hndσ : σ.Nodup := hσ.1.nodup_iff.mpr hnd
    rw [stackSort_map_strictMono σ.length σ f le_rfl hndσ hf, hσ.2]
  · intro σ₁ _ σ₂ _ heq
    exact List.map_injective_iff.mpr hf.injective heq
  · intro τ hτ
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hτ
    obtain ⟨σ, hσ_perm, rfl⟩ := perm_map_exists hτ.1
    refine ⟨σ, ?_, rfl⟩
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    refine ⟨hσ_perm, ?_⟩
    have hndσ : σ.Nodup := hσ_perm.nodup_iff.mpr hnd
    have hEq : (stackSort σ).map f = π.map f := by
      rw [← stackSort_map_strictMono σ.length σ f le_rfl hndσ hf]
      exact hτ.2
    exact List.map_injective_iff.mpr hf.injective hEq

private lemma fert_eq_zero_of_last_lt {P : List ℕ} {x y : ℕ}
    (hnd : (P ++ [x]).Nodup) (hy : y ∈ P ++ [x]) (hxy : x < y) : fert (P ++ [x]) = 0 := by
  unfold fert
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ hσ hsort
  have hperm : σ.Perm (P ++ [x]) := List.mem_permutations.mp (List.mem_toFinset.mp hσ)
  have hndσ : σ.Nodup := hperm.nodup_iff.mpr hnd
  have hne : σ ≠ [] := by
    intro h
    have := hperm.length_eq
    simp [h] at this
  obtain ⟨m, _, hm_mem, hm_le⟩ := max?_spec hne
  obtain ⟨Q, hQ⟩ := stackSort_ends_with_max hndσ hm_mem hm_le
  rw [hsort] at hQ
  have hmx : x = m := by
    have := List.append_inj_right' hQ rfl
    simpa using this
  have hyσ : y ∈ σ := hperm.mem_iff.mpr hy
  have hym : y ≤ m := hm_le y hyσ
  omega

private lemma append_eq_split_of_not_mem {A₁ B₁ A₂ B₂ : List ℕ} {m : ℕ}
    (hm₁ : m ∉ A₁) (hm₂ : m ∉ A₂) (h : A₁ ++ m :: B₁ = A₂ ++ m :: B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  induction A₁ generalizing A₂ with
  | nil =>
    cases A₂ with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons a A₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hm₂ (by simp [h.1]))
  | cons a A₁ ih =>
    cases A₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hm₁ (by simp [h.1]))
    | cons b A₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      have h1 : m ∉ A₁ := fun hm => hm₁ (by simp [hm])
      have h2 : m ∉ A₂ := fun hm => hm₂ (by simp [hm])
      obtain ⟨hA, hB⟩ := ih h1 h2 h.2
      exact ⟨by rw [h.1, hA], hB⟩

private lemma fert_append_max {P : List ℕ} {m : ℕ}
    (hnd : P.Nodup) (hP : ∀ x ∈ P, x < m) :
    fert (P ++ [m]) = ∑ k ∈ Finset.range (P.length + 1), fert (P.take k) * fert (P.drop k) := by
  have hmP : m ∉ P := fun hm => lt_irrefl m (hP m hm)
  have hndPm : (P ++ [m]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton m, fun x hx y hy hxy => hmP (by simpa [hxy, List.mem_singleton.mp hy] using hx)⟩
  let S := (P ++ [m]).permutations.toFinset.filter (fun σ => stackSort σ = P ++ [m])
  let F : ℕ → Finset (List ℕ × List ℕ) := fun k =>
    ((P.take k).permutations.toFinset.filter (fun A => stackSort A = P.take k)) ×ˢ
    ((P.drop k).permutations.toFinset.filter (fun B => stackSort B = P.drop k))
  let T := (Finset.range (P.length + 1)).sigma F
  have hcardT : T.card = ∑ k ∈ Finset.range (P.length + 1), fert (P.take k) * fert (P.drop k) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.card_product]
    rfl
  rw [← hcardT]
  change S.card = T.card
  symm
  refine Finset.card_bij (fun p _ => p.2.1 ++ m :: p.2.2) ?_ ?_ ?_
  · intro ⟨k, A, B⟩ hp
    simp only [T, F, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      List.mem_toFinset, List.mem_permutations] at hp
    obtain ⟨hk, ⟨hA_perm, hA_sort⟩, ⟨hB_perm, hB_sort⟩⟩ := hp
    simp only [S, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    have hAB_perm : (A ++ B).Perm P := by
      have h1 := hA_perm.append hB_perm
      rw [List.take_append_drop] at h1
      exact h1
    have hperm : (A ++ m :: B).Perm (P ++ [m]) := by
      have h1 : (A ++ m :: B).Perm (A ++ B ++ [m]) := by
        rw [List.append_assoc]
        exact List.Perm.append_left A (List.perm_append_singleton m B).symm
      exact h1.trans (hAB_perm.append_right [m])
    have hAlt : ∀ x ∈ A, x < m := fun x hx => hP x (List.mem_of_mem_take (hA_perm.subset hx))
    have hBlt : ∀ x ∈ B, x < m := fun x hx => hP x (List.mem_of_mem_drop (hB_perm.subset hx))
    refine ⟨hperm, ?_⟩
    rw [stackSort_split hAlt hBlt, hA_sort, hB_sort, List.take_append_drop]
  · intro ⟨k₁, A₁, B₁⟩ hp₁ ⟨k₂, A₂, B₂⟩ hp₂ heq
    simp only [T, F, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      List.mem_toFinset, List.mem_permutations] at hp₁ hp₂
    have hm₁ : m ∉ A₁ := fun hm => hmP (List.mem_of_mem_take (hp₁.2.1.1.subset hm))
    have hm₂ : m ∉ A₂ := fun hm => hmP (List.mem_of_mem_take (hp₂.2.1.1.subset hm))
    obtain ⟨hA, hB⟩ := append_eq_split_of_not_mem hm₁ hm₂ heq
    have hk₁ : k₁ = A₁.length := by
      have h1 := hp₁.2.1.1.length_eq
      rw [List.length_take, Nat.min_eq_left (by omega)] at h1
      exact h1.symm
    have hk₂ : k₂ = A₂.length := by
      have h2 := hp₂.2.1.1.length_eq
      rw [List.length_take, Nat.min_eq_left (by omega)] at h2
      exact h2.symm
    have hk : k₁ = k₂ := by rw [hk₁, hk₂, hA]
    subst hk; subst hA; subst hB; rfl
  · intro σ hσ
    simp only [S, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hσ
    obtain ⟨hperm, hsort⟩ := hσ
    have hndσ : σ.Nodup := hperm.nodup_iff.mpr hndPm
    have hmσ : m ∈ σ := hperm.mem_iff.mpr (by simp)
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hmσ
    have hnd' := List.nodup_append.mp hndσ
    have hmA : m ∉ A := fun h => hnd'.2.2 m h m (by simp) rfl
    have hmB : m ∉ B := (List.nodup_cons.mp hnd'.2.1).1
    have hAlt : ∀ x ∈ A, x < m := by
      intro x hx
      have hxPm : x ∈ P ++ [m] := hperm.subset (by simp [hx])
      simp only [List.mem_append, List.mem_singleton] at hxPm
      rcases hxPm with hxP | rfl
      · exact hP x hxP
      · exact False.elim (hmA hx)
    have hBlt : ∀ x ∈ B, x < m := by
      intro x hx
      have hxPm : x ∈ P ++ [m] := hperm.subset (by simp [hx])
      simp only [List.mem_append, List.mem_singleton] at hxPm
      rcases hxPm with hxP | rfl
      · exact hP x hxP
      · exact False.elim (hmB hx)
    rw [stackSort_split hAlt hBlt] at hsort
    have hPeq : stackSort A ++ stackSort B = P := List.append_inj_left' hsort rfl
    have hndA : A.Nodup := hnd'.1
    have hndB : B.Nodup := (List.nodup_cons.mp hnd'.2.1).2
    have hA_perm' : (stackSort A).Perm A := stackSort_perm hndA
    have hB_perm' : (stackSort B).Perm B := stackSort_perm hndB
    let k := A.length
    have hk_eq : (stackSort A).length = k := hA_perm'.length_eq
    have hk_le : k ≤ P.length := by
      have := congrArg List.length hPeq
      rw [List.length_append, hk_eq] at this
      omega
    have htake : P.take k = stackSort A := by
      rw [← hPeq, List.take_left' hk_eq]
    have hdrop : P.drop k = stackSort B := by
      rw [← hPeq, List.drop_left' hk_eq]
    refine ⟨⟨k, A, B⟩, ?_, rfl⟩
    simp only [T, F, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      List.mem_toFinset, List.mem_permutations]
    refine ⟨by omega, ⟨?_, htake.symm⟩, ⟨?_, hdrop.symm⟩⟩
    · rw [htake]; exact hA_perm'.symm
    · rw [hdrop]; exact hB_perm'.symm

/-- Catalan numbers defined by the standard convolution recurrence. -/
def cat : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), cat k.val * cat (n - k.val)
termination_by n => n
decreasing_by
  · exact k.isLt
  · omega

private lemma cat_succ (n : ℕ) :
    cat (n + 1) = ∑ k ∈ Finset.range (n + 1), cat k * cat (n - k) := by
  rw [cat]
  exact Fin.sum_univ_eq_sum_range (fun k => cat k * cat (n - k)) (n + 1)

private lemma fert_range : ∀ n : ℕ, fert (List.range n) = cat n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [cat] using fert_nil
    | succ n =>
      rw [List.range_succ, fert_append_max List.nodup_range (fun x hx => List.mem_range.mp hx)]
      rw [List.length_range, cat_succ]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have htake : (List.range n).take k = List.range k := by
        rw [List.take_range, Nat.min_eq_left hkn]
      have hdrop : (List.range n).drop k = (List.range (n - k)).map (· + k) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_drop, List.getElem_range, List.getElem_map]
          omega
      rw [htake, hdrop, fert_map_strictMono List.nodup_range (fun a b hab => by omega)]
      rw [ih k (by omega), ih (n - k) (by omega)]

private lemma sum_triangular_swap {d : ℕ} (f : ℕ → ℕ → ℕ) :
    ∑ s ∈ Finset.range d, ∑ j ∈ Finset.range (s + 1), f j (s - j) =
      ∑ j ∈ Finset.range d, ∑ u ∈ Finset.range (d - j), f j u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsub : d + 1 - d = 1 := by omega
    rw [hsub, Finset.sum_range_one]
    conv_lhs => arg 2; rw [Finset.sum_range_succ]
    have h0 : d - d = 0 := by omega
    rw [h0]
    have hsplit : ∑ j ∈ Finset.range d, ∑ u ∈ Finset.range (d + 1 - j), f j u =
        (∑ j ∈ Finset.range d, ∑ u ∈ Finset.range (d - j), f j u) +
        ∑ j ∈ Finset.range d, f j (d - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d := Finset.mem_range.mp hj
      have h1 : d + 1 - j = (d - j) + 1 := by omega
      rw [h1, Finset.sum_range_succ]
    rw [hsplit]
    ring

private lemma take_drop_eq {α : Type*} (L : List α) (a b : ℕ) :
    (L.take a).drop b = (L.drop b).take (a - b) := by
  rw [List.drop_take]

private lemma fert_decomp :
    ∀ k : ℕ, ∀ (L M T : List ℕ) (n : ℕ),
      T.length ≤ k →
      (L ++ n :: M ++ T).Nodup →
      M ≠ [] →
      (∀ x ∈ L, x < n) →
      (∀ x ∈ M, x < n) →
      (∀ t ∈ T, n < t) →
      T.Pairwise (· < ·) →
      fert (L ++ n :: M ++ T) =
        ∑ j ∈ Finset.range T.length,
          fert (L ++ n :: T.drop (j + 1)) * fert (M ++ T.take j) := by
  intro k
  induction k with
  | zero =>
    intro L M T n hT hnd hMne hL hM _ _
    have hTnil : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hTnil
    simp only [List.append_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
    obtain ⟨M', x, rfl⟩ := exists_concat_of_ne_nil hMne
    have hAssoc : L ++ n :: (M' ++ [x]) ++ [] = (L ++ n :: M') ++ [x] := by simp
    rw [hAssoc] at hnd
    have hAssoc' : L ++ n :: (M' ++ [x]) = (L ++ n :: M') ++ [x] := by simp
    rw [hAssoc']
    exact fert_eq_zero_of_last_lt hnd (by simp) (hM x (by simp))
  | succ k ih =>
    intro L M T n hT hnd hMne hL hM hTn hTpw
    by_cases hTnil : T = []
    · subst hTnil
      simp only [List.append_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
      obtain ⟨M', x, rfl⟩ := exists_concat_of_ne_nil hMne
      have hAssoc : L ++ n :: (M' ++ [x]) ++ [] = (L ++ n :: M') ++ [x] := by simp
      rw [hAssoc] at hnd
      have hAssoc' : L ++ n :: (M' ++ [x]) = (L ++ n :: M') ++ [x] := by simp
      rw [hAssoc']
      exact fert_eq_zero_of_last_lt hnd (by simp) (hM x (by simp))
    · obtain ⟨T', t, rfl⟩ := exists_concat_of_ne_nil hTnil
      have hT'pw : T'.Pairwise (· < ·) := (List.pairwise_append.mp hTpw).1
      have hT'lt : ∀ y ∈ T', y < t := fun y hy => (List.pairwise_append.mp hTpw).2.2 y hy t (by simp)
      have hnt : n < t := hTn t (by simp)
      have hT'n : ∀ y ∈ T', n < y := fun y hy => hTn y (by simp [hy])
      let P := L ++ n :: M ++ T'
      have hEqP : L ++ n :: M ++ (T' ++ [t]) = P ++ [t] := by simp [P]
      have hndP : P.Nodup := by
        rw [hEqP] at hnd
        exact (List.nodup_append.mp hnd).1
      have hPlt : ∀ x ∈ P, x < t := by
        intro x hx
        simp only [P, List.mem_append, List.mem_cons] at hx
        rcases hx with ((hxL | rfl | hxM) | hxT')
        · exact lt_trans (hL x hxL) hnt
        · exact hnt
        · exact lt_trans (hM x hxM) hnt
        · exact hT'lt x hxT'
      rw [hEqP, fert_append_max hndP hPlt]
      set l := L.length
      set m := M.length
      set d := T'.length
      have hPlen : P.length = l + 1 + m + d := by simp [P, l, m, d]; omega
      have hTlen : (T' ++ [t]).length = d + 1 := by simp [d]
      rw [hPlen, hTlen]
      have hsplit1 : l + 1 + m + d + 1 = (l + 1) + 1 + m + d := by omega
      rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
      have hzero3 : ∑ r ∈ Finset.range m,
          fert (P.take ((l + 1) + 1 + r)) * fert (P.drop ((l + 1) + 1 + r)) = 0 := by
        refine Finset.sum_eq_zero (fun r hr => ?_)
        have hrm : r < m := Finset.mem_range.mp hr
        have htake3 : P.take ((l + 1) + 1 + r) = L ++ n :: M.take (r + 1) := by
          have hP1 : P = (L ++ n :: M) ++ T' := rfl
          rw [hP1, List.take_append_of_le_length (by simp [l]; omega)]
          rw [List.take_append]
          have h1 : (l + 1) + 1 + r - l = (r + 1) + 1 := by omega
          rw [List.take_of_length_le (by omega : L.length ≤ (l + 1) + 1 + r), h1, List.take_succ_cons]
        have hMtake_ne : M.take (r + 1) ≠ [] := by
          intro h
          have hlen_z := congrArg List.length h
          simp only [List.length_take, List.length_nil] at hlen_z
          have hmpos : 1 ≤ M.length := List.length_pos_of_ne_nil hMne
          omega
        obtain ⟨M'', x, hMx⟩ := exists_concat_of_ne_nil hMtake_ne
        have hxM : x ∈ M := List.mem_of_mem_take (by rw [hMx]; simp)
        have hnd_take : (P.take ((l + 1) + 1 + r)).Nodup := hndP.take
        rw [htake3, hMx] at hnd_take ⊢
        have hA : L ++ n :: (M'' ++ [x]) = (L ++ n :: M'') ++ [x] := by simp
        rw [hA] at hnd_take ⊢
        rw [fert_eq_zero_of_last_lt hnd_take (by simp) (hM x hxM), zero_mul]
      rw [hzero3, add_zero]
      have hpiece2 : ∑ r ∈ Finset.range 1,
          fert (P.take ((l + 1) + r)) * fert (P.drop ((l + 1) + r)) =
          fert (L ++ n :: (T' ++ [t]).drop (d + 1)) * fert (M ++ (T' ++ [t]).take d) := by
        rw [Finset.sum_range_one, add_zero]
        have ht2 : P.take (l + 1) = L ++ [n] := by
          have hP1 : P = L ++ (n :: M ++ T') := by simp [P]
          rw [hP1, List.take_append]
          have h1 : l + 1 - L.length = 1 := by omega
          rw [List.take_of_length_le (by omega : L.length ≤ l + 1), h1]
          simp
        have hd2 : P.drop (l + 1) = M ++ T' := by
          have hP1 : P = L ++ (n :: M ++ T') := by simp [P]
          rw [hP1, List.drop_append]
          have h1 : l + 1 - L.length = 1 := by omega
          rw [List.drop_of_length_le (by omega : L.length ≤ l + 1), List.nil_append, h1]
          simp
        have hTdrop : (T' ++ [t]).drop (d + 1) = [] := by
          rw [List.drop_eq_nil_iff]; simp [d]
        have hTtake : (T' ++ [t]).take d = T' := by
          rw [List.take_left' (by simp [d])]
        rw [ht2, hd2, hTdrop, hTtake]
      have hpiece1 : ∑ r ∈ Finset.range (l + 1), fert (P.take r) * fert (P.drop r) =
          ∑ j ∈ Finset.range d,
            (∑ r ∈ Finset.range (l + 1),
              fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) *
            fert (M ++ T'.take j) := by
        have h1 : ∀ r ∈ Finset.range (l + 1),
            fert (P.take r) * fert (P.drop r) =
            ∑ j ∈ Finset.range d,
              (fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) *
              fert (M ++ T'.take j) := by
          intro r hr
          have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have htr : P.take r = L.take r := by
            have hP1 : P = L ++ (n :: M ++ T') := by simp [P]
            rw [hP1, List.take_append_of_le_length (by omega : r ≤ L.length)]
          have hdr : P.drop r = L.drop r ++ n :: M ++ T' := by
            have hP1 : P = L ++ (n :: M ++ T') := by simp [P]
            rw [hP1, List.drop_append_of_le_length (by omega : r ≤ L.length)]
            simp
          rw [htr, hdr]
          have hnd_dr : (L.drop r ++ n :: M ++ T').Nodup := by
            rw [← hdr]; exact hndP.drop
          have hLdr : ∀ x ∈ L.drop r, x < n := fun x hx => hL x (List.mem_of_mem_drop hx)
          rw [ih (L.drop r) M T' n (by simp at hT; omega) hnd_dr hMne hLdr hM hT'n hT'pw]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_mul]
      have hpiece4 : ∑ s ∈ Finset.range d,
          fert (P.take ((l + 1) + 1 + m + s)) * fert (P.drop ((l + 1) + 1 + m + s)) =
          ∑ j ∈ Finset.range d,
            (∑ u ∈ Finset.range (d - j),
              fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u)) *
            fert (M ++ T'.take j) := by
        have h4 : ∀ s ∈ Finset.range d,
            fert (P.take ((l + 1) + 1 + m + s)) * fert (P.drop ((l + 1) + 1 + m + s)) =
            ∑ j ∈ Finset.range (s + 1),
              (fert (L ++ n :: (T'.drop (j + 1)).take (s - j)) * fert ((T'.drop (j + 1)).drop (s - j))) *
              fert (M ++ T'.take j) := by
          intro s hs
          have hsd : s < d := Finset.mem_range.mp hs
          have hidx : (l + 1) + 1 + m + s = (L ++ n :: M).length + (s + 1) := by
            simp [l, m]; omega
          have hts : P.take ((l + 1) + 1 + m + s) = L ++ n :: M ++ T'.take (s + 1) := by
            rw [hidx]; simp only [P]; rw [List.take_append]
            have h1 : (L ++ n :: M).length + (s + 1) - (L ++ n :: M).length = s + 1 := by omega
            rw [List.take_of_length_le (by omega), h1]
          have hds : P.drop ((l + 1) + 1 + m + s) = T'.drop (s + 1) := by
            rw [hidx]; simp only [P]; rw [List.drop_append]
            have h1 : (L ++ n :: M).length + (s + 1) - (L ++ n :: M).length = s + 1 := by omega
            rw [List.drop_of_length_le (by omega), List.nil_append, h1]
          rw [hts, hds]
          have hnd_ts : (L ++ n :: M ++ T'.take (s + 1)).Nodup := by
            rw [← hts]; exact hndP.take
          have hlen_ts : (T'.take (s + 1)).length = s + 1 := by
            rw [List.length_take, Nat.min_eq_left (by omega)]
          have hTts_n : ∀ y ∈ T'.take (s + 1), n < y := fun y hy => hT'n y (List.mem_of_mem_take hy)
          have hTts_pw : (T'.take (s + 1)).Pairwise (· < ·) := hT'pw.take
          rw [ih L M (T'.take (s + 1)) n (by rw [hlen_ts]; simp at hT; omega)
              hnd_ts hMne hL hM hTts_n hTts_pw, hlen_ts, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjs : j < s + 1 := Finset.mem_range.mp hj
          have h1 : (T'.take (s + 1)).drop (j + 1) = (T'.drop (j + 1)).take (s - j) := by
            rw [take_drop_eq]; congr 1; omega
          have h2 : (T'.take (s + 1)).take j = T'.take j := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have h3 : (T'.drop (j + 1)).drop (s - j) = T'.drop (s + 1) := by
            rw [List.drop_drop]; congr 1; omega
          rw [h1, h2, h3]; ring
        rw [Finset.sum_congr rfl h4]
        rw [sum_triangular_swap (fun j u =>
          (fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u)) *
            fert (M ++ T'.take j))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finset.sum_mul]
      rw [hpiece1, hpiece2, hpiece4]
      rw [Finset.sum_range_succ]
      have hrearr :
          (∑ j ∈ Finset.range d,
            (∑ r ∈ Finset.range (l + 1),
              fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) *
            fert (M ++ T'.take j)) +
          fert (L ++ n :: (T' ++ [t]).drop (d + 1)) * fert (M ++ (T' ++ [t]).take d) +
          (∑ j ∈ Finset.range d,
            (∑ u ∈ Finset.range (d - j),
              fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u)) *
            fert (M ++ T'.take j)) =
          (∑ j ∈ Finset.range d,
            ((∑ r ∈ Finset.range (l + 1),
                fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) +
             (∑ u ∈ Finset.range (d - j),
                fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u))) *
            fert (M ++ T'.take j)) +
          fert (L ++ n :: (T' ++ [t]).drop (d + 1)) * fert (M ++ (T' ++ [t]).take d) := by
        have hadd := Finset.sum_add_distrib (s := Finset.range d)
          (f := fun j => (∑ r ∈ Finset.range (l + 1),
              fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) * fert (M ++ T'.take j))
          (g := fun j => (∑ u ∈ Finset.range (d - j),
              fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u)) * fert (M ++ T'.take j))
        have hadd' : ∀ j ∈ Finset.range d,
            (∑ r ∈ Finset.range (l + 1),
              fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) * fert (M ++ T'.take j) +
            (∑ u ∈ Finset.range (d - j),
              fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u)) * fert (M ++ T'.take j) =
            ((∑ r ∈ Finset.range (l + 1),
                fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1))) +
             (∑ u ∈ Finset.range (d - j),
                fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u))) *
            fert (M ++ T'.take j) := fun j _ => by ring
        rw [add_right_comm, ← hadd, Finset.sum_congr rfl hadd']
      rw [hrearr]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjd : j < d := Finset.mem_range.mp hj
      let Q := L ++ n :: T'.drop (j + 1)
      have hQlen : Q.length + 1 = (l + 1) + (d - j) := by
        simp [Q, l, d]; omega
      have hndQ : Q.Nodup := by
        have hsub : Q.Sublist P := by
          have hP1 : P = L ++ n :: (M ++ T') := by simp [P]
          rw [hP1]
          have h1 : (T'.drop (j + 1)).Sublist (M ++ T') :=
            List.sublist_append_of_sublist_right (List.drop_sublist (j + 1) T')
          exact List.Sublist.append_left (List.Sublist.cons_cons n h1) L
        exact hndP.sublist hsub
      have hQlt : ∀ x ∈ Q, x < t := by
        intro x hx
        simp only [Q, List.mem_append, List.mem_cons] at hx
        rcases hx with hxL | rfl | hxT'
        · exact lt_trans (hL x hxL) hnt
        · exact hnt
        · exact hT'lt x (List.mem_of_mem_drop hxT')
      have hQfert := fert_append_max hndQ hQlt
      rw [hQlen, Finset.sum_range_add] at hQfert
      have hQ1 : ∑ r ∈ Finset.range (l + 1), fert (Q.take r) * fert (Q.drop r) =
          ∑ r ∈ Finset.range (l + 1),
            fert (L.take r) * fert (L.drop r ++ n :: T'.drop (j + 1)) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [Q]
        rw [List.take_append_of_le_length (by omega : r ≤ L.length),
            List.drop_append_of_le_length (by omega : r ≤ L.length)]
      have hQ2 : ∑ u ∈ Finset.range (d - j), fert (Q.take ((l + 1) + u)) * fert (Q.drop ((l + 1) + u)) =
          ∑ u ∈ Finset.range (d - j),
            fert (L ++ n :: (T'.drop (j + 1)).take u) * fert ((T'.drop (j + 1)).drop u) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hQt : Q.take ((l + 1) + u) = L ++ n :: (T'.drop (j + 1)).take u := by
          simp only [Q]
          rw [List.take_append]
          have h1 : (l + 1) + u - L.length = u + 1 := by omega
          rw [List.take_of_length_le (by omega : L.length ≤ (l + 1) + u), h1, List.take_succ_cons]
        have hQd : Q.drop ((l + 1) + u) = (T'.drop (j + 1)).drop u := by
          simp only [Q]
          rw [List.drop_append]
          have h1 : (l + 1) + u - L.length = u + 1 := by omega
          rw [List.drop_of_length_le (by omega : L.length ≤ (l + 1) + u), List.nil_append, h1, List.drop_succ_cons]
        rw [hQt, hQd]
      rw [hQ1, hQ2] at hQfert
      have hQapp : Q ++ [t] = L ++ n :: (T' ++ [t]).drop (j + 1) := by
        simp only [Q, List.append_assoc, List.cons_append]
        congr 2
        rw [List.drop_append_of_le_length (by omega : j + 1 ≤ T'.length)]
      have hTtakej : (T' ++ [t]).take j = T'.take j := by
        rw [List.take_append_of_le_length (by omega : j ≤ T'.length)]
      rw [← hQfert, hQapp, hTtakej]

/-! ### Module 3: Before relation, Knuth and West characterizations -/

def Before (L : List ℕ) (x y : ℕ) : Prop :=
  ∃ i j, ∃ (hi : i < L.length) (hj : j < L.length), i < j ∧ L[i] = x ∧ L[j] = y

private lemma Before_mem_left {L : List ℕ} {x y : ℕ} (h : Before L x y) : x ∈ L := by
  obtain ⟨i, _, hi, _, _, rfl, _⟩ := h
  exact List.getElem_mem hi

private lemma Before_mem_right {L : List ℕ} {x y : ℕ} (h : Before L x y) : y ∈ L := by
  obtain ⟨_, j, _, hj, _, _, rfl⟩ := h
  exact List.getElem_mem hj

private lemma Before_irrefl {L : List ℕ} (hnd : L.Nodup) {x : ℕ} : ¬ Before L x x := by
  rintro ⟨i, j, hi, hj, hij, hxi, hxj⟩
  exact List.nodup_iff_getElem?_ne_getElem?.mp hnd i j hij hj
    (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hxi, hxj])

private lemma Before_asymm {L : List ℕ} (hnd : L.Nodup) {x y : ℕ}
    (h1 : Before L x y) (h2 : Before L y x) : False := by
  obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := h1
  obtain ⟨i', j', hi', hj', hi'j', hyi', hxj'⟩ := h2
  have hii' : i = j' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd i j' hlt hj'
        (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj', hxi, hxj'])
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd j' i hgt hi
        (by rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi, hxj', hxi])
  have hjj' : j = i' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd j i' hlt hi'
        (by rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi', hyj, hyi'])
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd i' j hgt hj
        (by rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj, hyi', hyj])
  omega

private lemma Before_trans {L : List ℕ} (hnd : L.Nodup) {x y z : ℕ}
    (h1 : Before L x y) (h2 : Before L y z) : Before L x z := by
  obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := h1
  obtain ⟨j', k, hj', hk, hj'k, hyj', hzk⟩ := h2
  have hjj' : j = j' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd j j' hlt hj'
        (by rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', hyj, hyj'])
    · exact List.nodup_iff_getElem?_ne_getElem?.mp hnd j' j hgt hj
        (by rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, hyj', hyj])
  exact ⟨i, k, hi, hk, by omega, hxi, hzk⟩

private lemma Before_total {L : List ℕ} {x y : ℕ}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : Before L x y ∨ Before L y x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl ⟨i, j, hi, hj, h, rfl, rfl⟩
  · exact False.elim (hne rfl)
  · exact Or.inr ⟨j, i, hj, hi, h, rfl, rfl⟩

private lemma Before_append {A B : List ℕ} {x y : ℕ} :
    Before (A ++ B) x y ↔ Before A x y ∨ Before B x y ∨ (x ∈ A ∧ y ∈ B) := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, hxi, hyj⟩
    simp only [List.length_append] at hi hj
    by_cases h1 : i < A.length
    · by_cases h2 : j < A.length
      · left
        refine ⟨i, j, h1, h2, hij, ?_, ?_⟩
        · rwa [List.getElem_append_left h1] at hxi
        · rwa [List.getElem_append_left h2] at hyj
      · right; right
        constructor
        · rw [List.getElem_append_left h1] at hxi
          rw [← hxi]; exact List.getElem_mem h1
        · rw [List.getElem_append_right (by omega)] at hyj
          rw [← hyj]; exact List.getElem_mem (by omega)
    · right; left
      have h2 : ¬ j < A.length := by omega
      refine ⟨i - A.length, j - A.length, by omega, by omega, by omega, ?_, ?_⟩
      · rwa [List.getElem_append_right (by omega)] at hxi
      · rwa [List.getElem_append_right (by omega)] at hyj
  · rintro (⟨i, j, hi, hj, hij, hxi, hyj⟩ | ⟨i, j, hi, hj, hij, hxi, hyj⟩ | ⟨hxA, hyB⟩)
    · refine ⟨i, j, by simp; omega, by simp; omega, hij, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact hxi
      · rw [List.getElem_append_left hj]; exact hyj
    · refine ⟨A.length + i, A.length + j, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simpa using hxi
      · rw [List.getElem_append_right (by omega)]; simpa using hyj
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyB
      refine ⟨i, A.length + j, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
      · rw [List.getElem_append_left hi]
      · rw [List.getElem_append_right (by omega)]; simp

private lemma Before_cons {a : ℕ} {B : List ℕ} {x y : ℕ} :
    Before (a :: B) x y ↔ (x = a ∧ y ∈ B) ∨ Before B x y := by
  have h : a :: B = [a] ++ B := rfl
  rw [h, Before_append]
  have hnil : ¬ Before [a] x y := by
    rintro ⟨i, j, hi, hj, hij, _, _⟩; simp at hi hj; omega
  simp [hnil]
  tauto

private lemma Before_map_iff {L : List ℕ} {f : ℕ → ℕ} (hf : Function.Injective f) {x y : ℕ} :
    Before (L.map f) (f x) (f y) ↔ Before L x y := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, hxi, hyj⟩
    simp only [List.length_map] at hi hj
    rw [List.getElem_map] at hxi hyj
    exact ⟨i, j, hi, hj, hij, hf hxi, hf hyj⟩
  · rintro ⟨i, j, hi, hj, hij, hxi, hyj⟩
    refine ⟨i, j, by simp [hi], by simp [hj], hij, ?_, ?_⟩
    · rw [List.getElem_map, hxi]
    · rw [List.getElem_map, hyj]

private lemma pairwise_lt_iff_Before {L : List ℕ} :
    L.Pairwise (· < ·) ↔ ∀ x y, Before L x y → x < y := by
  rw [List.pairwise_iff_getElem]
  constructor
  · rintro h x y ⟨i, j, hi, hj, hij, rfl, rfl⟩
    exact h i j hi hj hij
  · intro h i j hi hj hij
    exact h L[i] L[j] ⟨i, j, hi, hj, hij, rfl, rfl⟩

private lemma Before_stackSort_lt :
    ∀ n : ℕ, ∀ (L : List ℕ), L.length ≤ n → L.Nodup →
      ∀ x y, Before L x y → x < y → Before (stackSort L) x y := by
  intro n
  induction n with
  | zero =>
    intro L hL _ x y hxy _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    obtain ⟨i, _, hi, _, _, _, _⟩ := hxy
    simp at hi
  | succ n ih =>
    intro L hL hnd x y hxy hlt
    have hne : L ≠ [] := List.ne_nil_of_mem (Before_mem_left hxy)
    obtain ⟨A, B, m, rfl, hA, hB⟩ := exists_max_split_of_nodup hnd hne
    have hndA : A.Nodup := (List.nodup_append.mp hnd).1
    have hndB : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have hlenA : A.length ≤ n := by simp at hL; omega
    have hlenB : B.length ≤ n := by simp at hL; omega
    rw [stackSort_split hA hB]
    rw [Before_append, Before_cons] at hxy
    rw [Before_append, Before_append]
    have hpA := stackSort_perm hndA
    have hpB := stackSort_perm hndB
    rcases hxy with hAB | (⟨rfl, hyB⟩ | hBB) | ⟨hxA, hy⟩
    · left; left; exact ih A hlenA hndA x y hAB hlt
    · exfalso; have := hB y hyB; omega
    · left; right; left; exact ih B hlenB hndB x y hBB hlt
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hyB
      · right; right; exact ⟨by simp [hpA.mem_iff.mpr hxA], by simp⟩
      · left; right; right; exact ⟨hpA.mem_iff.mpr hxA, hpB.mem_iff.mpr hyB⟩

private lemma Before_stackSort_gt :
    ∀ n : ℕ, ∀ (L : List ℕ), L.length ≤ n → L.Nodup →
      ∀ x y, Before L x y → y < x →
        (Before (stackSort L) x y ↔ ∃ z, Before L x z ∧ Before L z y ∧ x < z) := by
  intro n
  induction n with
  | zero =>
    intro L hL _ x y hxy _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    obtain ⟨i, _, hi, _, _, _, _⟩ := hxy
    simp at hi
  | succ n ih =>
    intro L hL hnd x y hxy hlt
    have hne : L ≠ [] := List.ne_nil_of_mem (Before_mem_left hxy)
    obtain ⟨A, B, m, rfl, hA, hB⟩ := exists_max_split_of_nodup hnd hne
    have hndA : A.Nodup := (List.nodup_append.mp hnd).1
    have hndB : B.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have hlenA : A.length ≤ n := by simp at hL; omega
    have hlenB : B.length ≤ n := by simp at hL; omega
    have hpA := stackSort_perm hndA
    have hpB := stackSort_perm hndB
    have hndS : (stackSort A ++ stackSort B ++ [m]).Nodup := by
      rw [← stackSort_split hA hB]
      exact (stackSort_perm hnd).nodup_iff.mpr hnd
    have hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
      intro a ha b hb
      exact (List.nodup_append.mp hnd).2.2 a ha b (by simp [hb])
    have hmA : m ∉ A := fun h => lt_irrefl m (hA m h)
    have hmB : m ∉ B := fun h => lt_irrefl m (hB m h)
    rw [stackSort_split hA hB]
    have hxy' := hxy
    rw [Before_append, Before_cons] at hxy'
    rcases hxy' with hAA | (⟨rfl, hyB⟩ | hBB) | ⟨hxA, hy⟩
    · -- both x, y in A
      have hxA : x ∈ A := Before_mem_left hAA
      have hyA : y ∈ A := Before_mem_right hAA
      have hLHS : Before (stackSort A ++ stackSort B ++ [m]) x y ↔ Before (stackSort A) x y := by
        rw [Before_append, Before_append]
        constructor
        · rintro ((h | h | ⟨_, hy'⟩) | h | ⟨_, hy'⟩)
          · exact h
          · exact False.elim (hdisj x hxA x (hpB.mem_iff.mp (Before_mem_left h)) rfl)
          · exact False.elim (hdisj y hyA y (hpB.mem_iff.mp hy') rfl)
          · obtain ⟨i, j, hi, hj, hij, _, _⟩ := h; simp at hi hj; omega
          · simp at hy'; subst hy'; exact False.elim (hmA hyA)
        · exact fun h => Or.inl (Or.inl h)
      rw [hLHS, ih A hlenA hndA x y hAA hlt]
      constructor
      · rintro ⟨z, hxz, hzy, hltz⟩
        exact ⟨z, Before_append.mpr (Or.inl hxz), Before_append.mpr (Or.inl hzy), hltz⟩
      · rintro ⟨z, hxz, hzy, hltz⟩
        rw [Before_append, Before_cons] at hxz hzy
        rcases hzy with hzyA | (⟨rfl, hyB⟩ | hzyB) | ⟨_, hyMB⟩
        · rcases hxz with hxzA | (⟨rfl, _⟩ | hxzB) | ⟨_, hzMB⟩
          · exact ⟨z, hxzA, hzyA, hltz⟩
          · exact False.elim (hmA hxA)
          · exact False.elim (hdisj x hxA x (Before_mem_left hxzB) rfl)
          · have hzA : z ∈ A := Before_mem_left hzyA
            simp only [List.mem_cons] at hzMB
            rcases hzMB with rfl | hzB
            · exact False.elim (hmA hzA)
            · exact False.elim (hdisj z hzA z hzB rfl)
        · exact False.elim (hdisj y hyA y hyB rfl)
        · exact False.elim (hdisj y hyA y (Before_mem_right hzyB) rfl)
        · simp only [List.mem_cons] at hyMB
          rcases hyMB with rfl | hyB
          · exact False.elim (hmA hyA)
          · exact False.elim (hdisj y hyA y hyB rfl)
    · -- x = m, y in B: m is at the very end of stackSort, so never before y; and no z > m!
      constructor
      · intro h
        have hy_before_m : Before (stackSort A ++ stackSort B ++ [x]) y x :=
          Before_append.mpr (Or.inr (Or.inr ⟨by simp [hpB.mem_iff.mpr hyB], by simp⟩))
        exact False.elim (Before_asymm hndS h hy_before_m)
      · rintro ⟨z, hmz, _, hltz⟩
        have hzmem : z ∈ A ++ x :: B := Before_mem_right hmz
        simp only [List.mem_append, List.mem_cons] at hzmem
        rcases hzmem with hzA | rfl | hzB
        · have := hA z hzA; omega
        · omega
        · have := hB z hzB; omega
    · -- both x, y in B
      have hxB : x ∈ B := Before_mem_left hBB
      have hyB : y ∈ B := Before_mem_right hBB
      have hLHS : Before (stackSort A ++ stackSort B ++ [m]) x y ↔ Before (stackSort B) x y := by
        rw [Before_append, Before_append]
        constructor
        · rintro ((h | h | ⟨hx', _⟩) | h | ⟨_, hy'⟩)
          · exact False.elim (hdisj x (hpA.mem_iff.mp (Before_mem_left h)) x hxB rfl)
          · exact h
          · exact False.elim (hdisj x (hpA.mem_iff.mp hx') x hxB rfl)
          · obtain ⟨i, j, hi, hj, hij, _, _⟩ := h; simp at hi hj; omega
          · simp at hy'; subst hy'; exact False.elim (hmB hyB)
        · exact fun h => Or.inl (Or.inr (Or.inl h))
      rw [hLHS, ih B hlenB hndB x y hBB hlt]
      constructor
      · rintro ⟨z, hxz, hzy, hltz⟩
        exact ⟨z, Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hxz)))),
                  Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hzy)))), hltz⟩
      · rintro ⟨z, hxz, hzy, hltz⟩
        rw [Before_append, Before_cons] at hxz hzy
        rcases hxz with hxzA | (⟨rfl, _⟩ | hxzB) | ⟨hxA, _⟩
        · exact False.elim (hdisj x (Before_mem_left hxzA) x hxB rfl)
        · exact False.elim (hmB hxB)
        · rcases hzy with hzyA | (⟨rfl, _⟩ | hzyB) | ⟨hzA, _⟩
          · exact False.elim (hdisj y (Before_mem_right hzyA) y hyB rfl)
          · exact False.elim (hmB (Before_mem_right hxzB))
          · exact ⟨z, hxzB, hzyB, hltz⟩
          · exact False.elim (hdisj z hzA z (Before_mem_right hxzB) rfl)
        · exact False.elim (hdisj x hxA x hxB rfl)
    · -- x in A, y in m :: B
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hyB
      · have := hA x hxA; omega
      · constructor
        · intro _
          exact ⟨m, Before_append.mpr (Or.inr (Or.inr ⟨hxA, by simp⟩)),
                    Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inl ⟨rfl, hyB⟩)))),
                    hA x hxA⟩
        · intro _
          exact Before_append.mpr (Or.inl (Before_append.mpr (Or.inr (Or.inr ⟨hpA.mem_iff.mpr hxA, hpB.mem_iff.mpr hyB⟩))))

/-- Knuth's theorem: stackSort L is strictly increasing iff L avoids 231. -/
private lemma stackSort_pairwise_iff {L : List ℕ} (hnd : L.Nodup) :
    (stackSort L).Pairwise (· < ·) ↔
      ¬ ∃ b c a, Before L b c ∧ Before L c a ∧ a < b ∧ b < c := by
  rw [pairwise_lt_iff_Before]
  have hp := stackSort_perm hnd
  have hndS : (stackSort L).Nodup := hp.nodup_iff.mpr hnd
  constructor
  · rintro h ⟨b, c, a, hbc, hca, hab, hbc_lt⟩
    have hba : Before L b a := Before_trans hnd hbc hca
    have hbaS : Before (stackSort L) b a :=
      (Before_stackSort_gt L.length L le_rfl hnd b a hba hab).mpr ⟨c, hbc, hca, hbc_lt⟩
    have := h b a hbaS
    omega
  · intro havoid x y hxyS
    have hxL : x ∈ L := hp.mem_iff.mp (Before_mem_left hxyS)
    have hyL : y ∈ L := hp.mem_iff.mp (Before_mem_right hxyS)
    have hne : x ≠ y := fun h => Before_irrefl hndS (h ▸ hxyS)
    by_contra hge
    have hyx_lt : y < x := by omega
    rcases Before_total hxL hyL hne with hxyL | hyxL
    · obtain ⟨z, hxz, hzy, hltz⟩ := (Before_stackSort_gt L.length L le_rfl hnd x y hxyL hyx_lt).mp hxyS
      exact havoid ⟨x, z, y, hxz, hzy, hyx_lt, hltz⟩
    · have hyxS : Before (stackSort L) y x := Before_stackSort_lt L.length L le_rfl hnd y x hyxL hyx_lt
      exact Before_asymm hndS hxyS hyxS

/-- 2-stack-sortable predicate on Nodup lists. -/
def IsW2 (L : List ℕ) : Prop := (stackSort (stackSort L)).Pairwise (· < ·)

/-- West's characterization of 2-stack-sortable permutations. -/
private lemma isW2_iff {L : List ℕ} (hnd : L.Nodup) :
    IsW2 L ↔
      (∀ b c d a, Before L b c → Before L c d → Before L d a → ¬ (a < b ∧ b < c ∧ c < d)) ∧
      (∀ c b d a, Before L c b → Before L b d → Before L d a →
        a < b → b < c → c < d → ∃ e, Before L c e ∧ Before L e b ∧ d < e) := by
  unfold IsW2
  have hp := stackSort_perm hnd
  have hndS : (stackSort L).Nodup := hp.nodup_iff.mpr hnd
  rw [stackSort_pairwise_iff hndS]
  constructor
  · intro havoid
    have h2341 : ∀ b c d a, Before L b c → Before L c d → Before L d a → ¬ (a < b ∧ b < c ∧ c < d) := by
      rintro b c d a hbc hcd hda ⟨hab, hbc_lt, hcd_lt⟩
      have hbcS : Before (stackSort L) b c := Before_stackSort_lt L.length L le_rfl hnd b c hbc hbc_lt
      have hcaL : Before L c a := Before_trans hnd hcd hda
      have hcaS : Before (stackSort L) c a :=
        (Before_stackSort_gt L.length L le_rfl hnd c a hcaL (by omega)).mpr ⟨d, hcd, hda, hcd_lt⟩
      exact havoid ⟨b, c, a, hbcS, hcaS, hab, hbc_lt⟩
    refine ⟨h2341, ?_⟩
    intro c b d a hcb hbd hda hab hbc_lt hcd_lt
    have hcaL : Before L c a := Before_trans hnd (Before_trans hnd hcb hbd) hda
    have hcdL : Before L c d := Before_trans hnd hcb hbd
    have hcaS : Before (stackSort L) c a :=
      (Before_stackSort_gt L.length L le_rfl hnd c a hcaL (by omega)).mpr ⟨d, hcdL, hda, hcd_lt⟩
    have hcS : c ∈ stackSort L := hp.mem_iff.mpr (Before_mem_left hcb)
    have hbS : b ∈ stackSort L := hp.mem_iff.mpr (Before_mem_right hcb)
    have hcbS : Before (stackSort L) c b := by
      rcases Before_total hcS hbS (by omega) with h | h
      · exact h
      · exact False.elim (havoid ⟨b, c, a, h, hcaS, hab, hbc_lt⟩)
    obtain ⟨e, hce, heb, hce_lt⟩ := (Before_stackSort_gt L.length L le_rfl hnd c b hcb hbc_lt).mp hcbS
    have hed_ne : e ≠ d := fun h => Before_irrefl hnd (Before_trans hnd (h ▸ heb) hbd)
    rcases lt_or_gt_of_ne hed_ne with hed | hde
    · have hedL : Before L e d := Before_trans hnd heb hbd
      exact False.elim (h2341 c e d a hce hedL hda ⟨by omega, hce_lt, hed⟩)
    · exact ⟨e, hce, heb, hde⟩
  · rintro ⟨h2341, h3241⟩ ⟨b, c, a, hbcS, hcaS, hab, hbc_lt⟩
    have haL : a ∈ L := hp.mem_iff.mp (Before_mem_right hcaS)
    have hbL : b ∈ L := hp.mem_iff.mp (Before_mem_left hbcS)
    have hcL : c ∈ L := hp.mem_iff.mp (Before_mem_right hbcS)
    have hcaL : Before L c a := by
      rcases Before_total hcL haL (by omega) with h | h
      · exact h
      · exact False.elim (Before_asymm hndS hcaS (Before_stackSort_lt L.length L le_rfl hnd a c h (by omega)))
    obtain ⟨d, hcdL, hdaL, hcd_lt⟩ := (Before_stackSort_gt L.length L le_rfl hnd c a hcaL (by omega)).mp hcaS
    rcases Before_total hbL hcL (by omega) with hbcL | hcbL
    · exact h2341 b c d a hbcL hcdL hdaL ⟨hab, hbc_lt, hcd_lt⟩
    · have hnot_cbS : ¬ Before (stackSort L) c b := fun h => Before_asymm hndS hbcS h
      have hno_gt : ¬ ∃ z, Before L c z ∧ Before L z b ∧ c < z := fun hex =>
        hnot_cbS ((Before_stackSort_gt L.length L le_rfl hnd c b hcbL hbc_lt).mpr hex)
      have hdL : d ∈ L := Before_mem_right hcdL
      have hbdL : Before L b d := by
        rcases Before_total hbL hdL (by omega) with h | h
        · exact h
        · exact False.elim (hno_gt ⟨d, hcdL, h, hcd_lt⟩)
      obtain ⟨e, hce, heb, hde⟩ := h3241 c b d a hcbL hbdL hdaL hab hbc_lt hcd_lt
      exact hno_gt ⟨e, hce, heb, by omega⟩

private lemma isW2_map_strictMono {L : List ℕ} {f : ℕ → ℕ}
    (hnd : L.Nodup) (hf : StrictMono f) : IsW2 (L.map f) ↔ IsW2 L := by
  unfold IsW2
  have hndS : (stackSort L).Nodup := (stackSort_perm hnd).nodup_iff.mpr hnd
  rw [stackSort_map_strictMono L.length L f le_rfl hnd hf,
      stackSort_map_strictMono (stackSort L).length (stackSort L) f le_rfl hndS hf]
  rw [pairwise_lt_iff_Before, pairwise_lt_iff_Before]
  constructor
  · intro h x y hxy
    have hlt := h (f x) (f y) ((Before_map_iff hf.injective).mpr hxy)
    exact hf.lt_iff_lt.mp hlt
  · intro h x y hxy
    obtain ⟨x', _, rfl⟩ := List.mem_map.mp (Before_mem_left hxy)
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp (Before_mem_right hxy)
    exact hf (h x' y' ((Before_map_iff hf.injective).mp hxy))

private lemma perm_range_eq_of_pairwise {L : List ℕ} {n : ℕ}
    (hperm : L.Perm (List.range n)) (hpw : L.Pairwise (· < ·)) : L = List.range n := by
  have hpw_r : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  exact List.Perm.eq_of_pairwise (fun a _ b _ h1 h2 => False.elim (lt_asymm h1 h2)) hpw hpw_r hperm

private lemma isW2_iff_eq_range {L : List ℕ} {n : ℕ} (hperm : L.Perm (List.range n)) :
    IsW2 L ↔ stackSort (stackSort L) = List.range n := by
  have hnd : L.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hndS : (stackSort L).Nodup := (stackSort_perm hnd).nodup_iff.mpr hnd
  have hperm2 : (stackSort (stackSort L)).Perm (List.range n) :=
    (stackSort_perm hndS).trans ((stackSort_perm hnd).trans hperm)
  constructor
  · intro h; exact perm_range_eq_of_pairwise hperm2 h
  · intro h; unfold IsW2; rw [h]; exact List.pairwise_lt_range

/-! ### Module 4: W2, Legal Spaces, and Exact Decomposition of W2 (n + 1) -/

open Classical in
noncomputable def W2 (n : ℕ) : Finset (List ℕ) :=
  (List.range n).permutations.toFinset.filter (fun π => stackSort (stackSort π) = List.range n)

private lemma mem_W2_iff {n : ℕ} {π : List ℕ} :
    π ∈ W2 n ↔ π.Perm (List.range n) ∧ IsW2 π := by
  simp only [W2, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hperm, hsort⟩
    exact ⟨hperm, (isW2_iff_eq_range hperm).mpr hsort⟩
  · rintro ⟨hperm, hw2⟩
    exact ⟨hperm, (isW2_iff_eq_range hperm).mp hw2⟩

private lemma A134664_eq_sum_fert (n : ℕ) : A134664 n = ∑ π ∈ W2 n, fert π := by
  unfold A134664
  rw [Finset.card_eq_sum_card_fiberwise (f := stackSort) (t := W2 n)]
  · refine Finset.sum_congr rfl (fun π hπ => ?_)
    have hpermπ : π.Perm (List.range n) := (mem_W2_iff.mp hπ).1
    have hsortπ : stackSort (stackSort π) = List.range n :=
      (isW2_iff_eq_range hpermπ).mp (mem_W2_iff.mp hπ).2
    unfold fert
    congr 1
    ext σ
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    constructor
    · rintro ⟨⟨hpermσ, _⟩, hsortσ⟩
      exact ⟨hpermσ.trans hpermπ.symm, hsortσ⟩
    · rintro ⟨hpermσ, hsortσ⟩
      exact ⟨⟨hpermσ.trans hpermπ, by rw [hsortσ, hsortπ]⟩, hsortσ⟩
  · intro σ hσ
    have hσ' := Finset.mem_filter.mp hσ
    have hpermσ : σ.Perm (List.range n) := List.mem_permutations.mp (List.mem_toFinset.mp hσ'.1)
    have hndσ : σ.Nodup := hpermσ.nodup_iff.mpr List.nodup_range
    have hpermS : (stackSort σ).Perm (List.range n) := (stackSort_perm hndσ).trans hpermσ
    exact Finset.mem_coe.mpr (mem_W2_iff.mpr ⟨hpermS, (isW2_iff_eq_range hpermS).mpr hσ'.2⟩)

/-- Legal space predicate (0-indexed): a in {0, ..., |pi|} is legal iff no x before y before z has z < a <= x < y. -/
def isLegal (π : List ℕ) (a : ℕ) : Prop :=
  ¬ ∃ x y z, Before π x y ∧ Before π y z ∧ z < a ∧ a ≤ x ∧ x < y

open Classical in
noncomputable def legalSet (π : List ℕ) : Finset ℕ :=
  (Finset.range (π.length + 1)).filter (isLegal π)

noncomputable def leg (π : List ℕ) : ℕ := (legalSet π).card

private lemma isLegal_zero (π : List ℕ) : isLegal π 0 := by
  rintro ⟨_, _, z, _, _, hz, _, _⟩
  omega

private lemma isLegal_ge_of_all_lt {π : List ℕ} {a : ℕ} (h : ∀ x ∈ π, x < a) : isLegal π a := by
  rintro ⟨x, _, _, hxy, _, _, hax, _⟩
  have := h x (Before_mem_left hxy)
  omega

private lemma leg_bounds {n : ℕ} {π : List ℕ} (hperm : π.Perm (List.range n)) (hn : 1 ≤ n) :
    2 ≤ leg π ∧ leg π ≤ n + 1 := by
  have hlen : π.length = n := by simpa using hperm.length_eq
  have hall : ∀ x ∈ π, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  constructor
  · have hsub : ({0, n} : Finset ℕ) ⊆ legalSet π := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [legalSet, Finset.mem_filter, Finset.mem_range, hlen]
      rcases ha with rfl | rfl
      · exact ⟨by omega, isLegal_zero π⟩
      · exact ⟨by omega, isLegal_ge_of_all_lt hall⟩
    have hcard : ({0, n} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    unfold leg
    rw [← hcard]
    exact Finset.card_le_card hsub
  · unfold leg legalSet
    calc ((Finset.range (π.length + 1)).filter (isLegal π)).card
        ≤ (Finset.range (π.length + 1)).card := Finset.card_filter_le _ _
      _ = n + 1 := by rw [Finset.card_range, hlen]

private lemma card_filter_aboveCount (S : Finset ℕ) (b g : ℕ) :
    (S.filter (fun x => b + (S.filter (fun y => x ≤ y)).card = g)).card =
      if b + 1 ≤ g ∧ g ≤ b + S.card then 1 else 0 := by
  let φ : ℕ → ℕ := fun x => (S.filter (fun y => x ≤ y)).card
  have hφ_range : ∀ x ∈ S, φ x ∈ Finset.Icc 1 S.card := by
    intro x hx
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩
    · exact Finset.card_filter_le _ _
  have hφ_inj : Set.InjOn φ S := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hss : S.filter (fun y => x₂ ≤ y) ⊂ S.filter (fun y => x₁ ≤ y) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, le_rfl⟩, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hy'.1, by omega⟩
      have hcard := Finset.card_lt_card hss
      change φ x₂ < φ x₁ at hcard
      omega
    · have hss : S.filter (fun y => x₁ ≤ y) ⊂ S.filter (fun y => x₂ ≤ y) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x₂, Finset.mem_filter.mpr ⟨hx₂, le_rfl⟩, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
        · intro y hy
          have hy' := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨hy'.1, by omega⟩
      have hcard := Finset.card_lt_card hss
      change φ x₁ < φ x₂ at hcard
      omega
  have himg_eq : S.image φ = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact hφ_range x hx
    · rw [Finset.card_image_of_injOn hφ_inj, Nat.card_Icc]
      omega
  split_ifs with hcond
  · have hmem : g - b ∈ S.image φ := by
      rw [himg_eq, Finset.mem_Icc]; omega
    obtain ⟨x₀, hx₀, hφx₀⟩ := Finset.mem_image.mp hmem
    have hfilt : S.filter (fun x => b + φ x = g) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hEq⟩
        exact hφ_inj hx hx₀ (by omega)
      · rintro rfl
        exact ⟨hx₀, by omega⟩
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hEq
    have hr := Finset.mem_Icc.mp (hφ_range x hx)
    dsimp only [φ] at hr
    omega

/-- Tail extension of a permutation of length n by ℓ elements [n, ..., n + ℓ - 1]. -/
def tailExt (π : List ℕ) (ℓ : ℕ) : List ℕ :=
  π ++ (List.range ℓ).map (· + π.length)

private lemma tailExt_zero (π : List ℕ) : tailExt π 0 = π := by
  simp [tailExt]

private lemma tailExt_append_max {n : ℕ} {π : List ℕ} (hlen : π.length = n) (ℓ : ℕ) :
    tailExt (π ++ [n]) ℓ = tailExt π (ℓ + 1) := by
  unfold tailExt
  simp only [List.length_append, List.length_singleton, hlen, List.append_assoc]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    cases k with
    | zero => simp
    | succ k => simp; omega

/-- Case I (ends with n): W2_end bijects with W2 n. -/
private lemma isW2_append_max_iff {n : ℕ} {π : List ℕ} (hperm : π.Perm (List.range n)) :
    IsW2 (π ++ [n]) ↔ IsW2 π := by
  have hall : ∀ x ∈ π, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  have hnd : π.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hallS : ∀ x ∈ stackSort π, x < n := fun x hx => hall x ((stackSort_perm hnd).subset hx)
  have hndS : (stackSort π).Nodup := (stackSort_perm hnd).nodup_iff.mpr hnd
  have hallSS : ∀ x ∈ stackSort (stackSort π), x < n :=
    fun x hx => hallS x ((stackSort_perm hndS).subset hx)
  unfold IsW2
  rw [stackSort_append_max hall, stackSort_append_max hallS, List.pairwise_append]
  simp only [List.pairwise_singleton, true_and, List.mem_singleton, forall_eq, and_iff_left_iff_imp]
  intro _ x hx
  exact hallSS x hx

private lemma leg_append_max {n : ℕ} {π : List ℕ} (hperm : π.Perm (List.range n)) :
    leg (π ++ [n]) = leg π + 1 := by
  have hlen : π.length = n := by simpa using hperm.length_eq
  have hall : ∀ x ∈ π, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  have hset : legalSet (π ++ [n]) = insert (n + 1) (legalSet π) := by
    ext a
    simp only [legalSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      List.length_append, List.length_singleton, hlen]
    by_cases ha : a = n + 1
    · subst ha
      simp only [true_or, iff_true, show n + 1 < n + 1 + 1 by omega, true_and]
      apply isLegal_ge_of_all_lt
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · have := hall x h; omega
      · omega
    · simp only [ha, false_or]
      have hlt_iff : a < n + 1 + 1 ↔ a < n + 1 := by omega
      rw [hlt_iff]
      apply and_congr_right
      intro hal
      constructor
      · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
        exact h ⟨x, y, z, Before_append.mpr (Or.inl hxy), Before_append.mpr (Or.inl hyz), hza, hax, hxy_lt⟩
      · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
        rw [Before_append] at hxy hyz
        have hnil : ∀ u v, ¬ Before [n] u v := by
          rintro u v ⟨i, j, hi, hj, hij, _, _⟩; simp at hi hj; omega
        rcases hyz with hyzπ | hyz1 | ⟨hyπ, hz1⟩
        · have hyπ : y ∈ π := Before_mem_left hyzπ
          rcases hxy with hxyπ | hxy1 | ⟨hxπ, hy1⟩
          · exact h ⟨x, y, z, hxyπ, hyzπ, hza, hax, hxy_lt⟩
          · exact hnil x y hxy1
          · simp only [List.mem_singleton] at hy1
            have := hall y hyπ; omega
        · exact hnil y z hyz1
        · simp only [List.mem_singleton] at hz1; omega
  unfold leg
  rw [hset, Finset.card_insert_of_notMem]
  simp only [legalSet, Finset.mem_filter, Finset.mem_range, hlen]
  omega

/-- Case IIa (starts with n): W2_start bijects with W2 n. -/
private lemma isW2_cons_max_iff {n : ℕ} {M : List ℕ} (hperm : M.Perm (List.range n)) :
    IsW2 (n :: M) ↔ IsW2 M := by
  have hall : ∀ x ∈ M, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  have hnd : M.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hallS : ∀ x ∈ stackSort M, x < n := fun x hx => hall x ((stackSort_perm hnd).subset hx)
  have hndS : (stackSort M).Nodup := (stackSort_perm hnd).nodup_iff.mpr hnd
  have hallSS : ∀ x ∈ stackSort (stackSort M), x < n :=
    fun x hx => hallS x ((stackSort_perm hndS).subset hx)
  unfold IsW2
  rw [stackSort_cons_max hall, stackSort_append_max hallS, List.pairwise_append]
  simp only [List.pairwise_singleton, true_and, List.mem_singleton, forall_eq, and_iff_left_iff_imp]
  intro _ x hx
  exact hallSS x hx

private lemma leg_cons_max {n : ℕ} {M : List ℕ} (hperm : M.Perm (List.range n)) :
    leg (n :: M) = leg M + 1 := by
  have hlen : M.length = n := by simpa using hperm.length_eq
  have hall : ∀ x ∈ M, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  have hset : legalSet (n :: M) = insert (n + 1) (legalSet M) := by
    ext a
    simp only [legalSet, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      List.length_cons, hlen]
    by_cases ha : a = n + 1
    · subst ha
      simp only [true_or, iff_true, show n + 1 < n + 1 + 1 by omega, true_and]
      apply isLegal_ge_of_all_lt
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | h
      · omega
      · have := hall x h; omega
    · simp only [ha, false_or]
      have hlt_iff : a < n + 1 + 1 ↔ a < n + 1 := by omega
      rw [hlt_iff]
      apply and_congr_right
      intro hal
      constructor
      · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
        exact h ⟨x, y, z, Before_cons.mpr (Or.inr hxy), Before_cons.mpr (Or.inr hyz), hza, hax, hxy_lt⟩
      · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
        rw [Before_cons] at hxy hyz
        rcases hxy with ⟨hxn, hyM⟩ | hxyM
        · have := hall y hyM; omega
        · rcases hyz with ⟨hyn, _⟩ | hyzM
          · have := hall y (Before_mem_right hxyM); omega
          · exact h ⟨x, y, z, hxyM, hyzM, hza, hax, hxy_lt⟩
  unfold leg
  rw [hset, Finset.card_insert_of_notMem]
  simp only [legalSet, Finset.mem_filter, Finset.mem_range, hlen]
  omega

private lemma fert_tailExt_cons_max {n : ℕ} {M : List ℕ}
    (hn : 1 ≤ n) (hperm : M.Perm (List.range n)) (ℓ : ℕ) :
    fert (tailExt (n :: M) ℓ) =
      ∑ j ∈ Finset.range ℓ, fert (tailExt M j) * cat (ℓ - j) := by
  have hlen : M.length = n := by simpa using hperm.length_eq
  have hMne : M ≠ [] := by intro h; simp [h] at hlen; omega
  have hall : ∀ x ∈ M, x < n := fun x hx => List.mem_range.mp (hperm.subset hx)
  have hndM : M.Nodup := hperm.nodup_iff.mpr List.nodup_range
  let T := (List.range ℓ).map (· + (n + 1))
  have hEq : tailExt (n :: M) ℓ = [] ++ n :: M ++ T := by
    simp [tailExt, T, hlen]
  have hTlen : T.length = ℓ := by simp [T]
  have hTn : ∀ t ∈ T, n < t := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
    omega
  have hTpw : T.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
  have hndAll : ([] ++ n :: M ++ T).Nodup := by
    simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
    refine ⟨?_, hndM, hTpw.imp (fun h => Nat.ne_of_lt h), ?_⟩
    · rintro (h | h)
      · have := hall n h; omega
      · have := hTn n h; omega
    · intro x hx y hy hxy
      have := hall x hx; have := hTn y hy; omega
  rw [hEq, fert_decomp T.length [] M T n le_rfl hndAll hMne (by simp) hall hTn hTpw, hTlen]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjℓ : j < ℓ := Finset.mem_range.mp hj
  rw [mul_comm]
  congr 1
  · -- fert (M ++ T.take j) = fert (tailExt M j)
    let fS : ℕ → ℕ := fun x => if x < n then x else x + 1
    have hfS : StrictMono fS := by
      intro a b hab
      dsimp only [fS]
      split_ifs <;> omega
    have hndTail : (tailExt M j).Nodup := by
      unfold tailExt
      rw [List.nodup_append]
      refine ⟨hndM, List.nodup_range.map (fun a b h => by omega), ?_⟩
      intro x hx y hy hxy
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      have := hall x hx; omega
    have hmap : (tailExt M j).map fS = M ++ T.take j := by
      unfold tailExt
      rw [List.map_append]
      congr 1
      · conv_rhs => rw [← List.map_id M]
        apply List.map_congr_left
        intro x hx
        simp [fS, hall x hx]
      · apply List.ext_getElem
        · simp [T, hlen]; omega
        · intro k h1 h2
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, T, hlen, fS]
          have hge : ¬ (k + n < n) := by omega
          simp [hge]; omega
    rw [← hmap, fert_map_strictMono hndTail hfS]
  · -- fert (n :: T.drop (j + 1)) = cat (ℓ - j)
    let fU : ℕ → ℕ := fun x => if x = 0 then n else x + (n + j + 1)
    have hfU : StrictMono fU := by
      intro a b hab
      dsimp only [fU]
      split_ifs <;> omega
    have hmap : (List.range (ℓ - j)).map fU = [] ++ n :: T.drop (j + 1) := by
      apply List.ext_getElem
      · simp [T]; omega
      · intro k h1 h2
        cases k with
        | zero => simp [fU]
        | succ k =>
          simp only [List.nil_append, List.getElem_map, List.getElem_range, List.getElem_cons_succ,
            List.getElem_drop, T, fU, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          omega
    rw [← hmap, fert_map_strictMono List.nodup_range hfU, fert_range]

/-- Case IIb (middle: L != [] and M != []): combine map and its exact properties. -/
def fL (n i r_idx : ℕ) (x : ℕ) : ℕ :=
  if x = n - i - 1 then (n - i - 1) + r_idx else x

def fM (n i r_idx : ℕ) (y : ℕ) : ℕ :=
  if y < r_idx then y + (n - i - 1) else y + (n - i)

def combine (n i r_idx : ℕ) (M₀ L₀ : List ℕ) : List ℕ :=
  L₀.map (fL n i r_idx) ++ n :: M₀.map (fM n i r_idx)

private lemma fM_strictMono (n i r_idx : ℕ) (hi : i < n) : StrictMono (fM n i r_idx) := by
  intro a b hab
  dsimp only [fM]
  split_ifs <;> omega

private lemma fL_strictMonoOn (n i r_idx : ℕ) :
    ∀ a b, a < n - i → b < n - i → a < b → fL n i r_idx a < fL n i r_idx b := by
  intro a b ha hb hab
  dsimp only [fL]
  split_ifs <;> omega

private lemma combine_perm {n i r_idx : ℕ} {M₀ L₀ : List ℕ}
    (_hi1 : 1 ≤ i) (hin : i < n) (hr : r_idx ≤ i)
    (hM : M₀.Perm (List.range i)) (hL : L₀.Perm (List.range (n - i))) :
    (combine n i r_idx M₀ L₀).Perm (List.range (n + 1)) := by
  unfold combine
  set k := n - i - 1
  have hk_add : k + 1 = n - i := by omega
  have h1 : (L₀.map (fL n i r_idx)).Perm ((List.range (n - i)).map (fL n i r_idx)) := hL.map _
  have h2 : (M₀.map (fM n i r_idx)).Perm ((List.range i).map (fM n i r_idx)) := hM.map _
  have h3 : (L₀.map (fL n i r_idx) ++ n :: M₀.map (fM n i r_idx)).Perm
      ((List.range (n - i)).map (fL n i r_idx) ++ n :: (List.range i).map (fM n i r_idx)) :=
    h1.append (h2.cons n)
  refine h3.trans ?_
  -- Both sides are Nodup lists with exact same elements {0, ..., n}!
  have hLmap : (List.range (n - i)).map (fL n i r_idx) = List.range k ++ [k + r_idx] := by
    rw [← hk_add, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · conv_rhs => rw [← List.map_id (List.range k)]
      apply List.map_congr_left
      intro x hx
      have hxk : x < k := List.mem_range.mp hx
      simp [fL, k, show x ≠ k by omega]
    · simp [fL, k]
  have hMmap : (List.range i).map (fM n i r_idx) =
      (List.range r_idx).map (· + k) ++ (List.range (i - r_idx)).map (· + (k + r_idx + 1)) := by
    apply List.ext_getElem
    · simp; omega
    · intro t h1 h2
      by_cases ht : t < r_idx
      · rw [List.getElem_append_left (by simp; omega)]
        simp [fM, k, ht]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, fM, ht, ↓reduceIte]
        omega
  rw [hLmap, hMmap]
  -- Now compare elements & Nodup!
  have hRangeSplit : List.range (n + 1) =
      List.range k ++ (List.range r_idx).map (· + k) ++ [k + r_idx] ++
      (List.range (i - r_idx)).map (· + (k + r_idx + 1)) ++ [n] := by
    apply List.ext_getElem
    · simp [k]; omega
    · intro t h1 h2
      rw [List.getElem_range]
      by_cases c1 : t < k
      · simp only [List.append_assoc]
        rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases c2 : t < k + r_idx
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp; omega)]
          rw [List.getElem_append_left (by simp; omega)]
          simp only [List.length_range, List.getElem_map, List.getElem_range]
          omega
        · by_cases c3 : t = k + r_idx
          · subst c3
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp)]
            rw [List.getElem_append_right (by simp)]
            rw [List.getElem_append_left (by simp)]
            simp
          · by_cases c4 : t < n
            · simp only [List.append_assoc]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_left (by simp [k]; omega)]
              simp only [List.length_range, List.length_map, List.length_singleton, List.getElem_map, List.getElem_range]
              omega
            · simp only [List.append_assoc]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp; omega)]
              rw [List.getElem_append_right (by simp [k]; omega)]
              simp only [List.length_range, List.length_map, List.length_singleton, List.getElem_singleton]
              simp only [List.length_range] at h1
              omega
  rw [hRangeSplit]
  -- Just permute the 5 blocks!
  set A := List.range k
  set B := (List.range r_idx).map (· + k)
  set C := [k + r_idx]
  set D := (List.range (i - r_idx)).map (· + (k + r_idx + 1))
  have p1 : (A ++ C ++ n :: (B ++ D)).Perm (A ++ (C ++ [n] ++ B ++ D)) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]; exact List.Perm.refl _
  have p2 : (A ++ B ++ C ++ D ++ [n]).Perm (A ++ (B ++ C ++ D ++ [n])) := by
    simp only [List.append_assoc]; exact List.Perm.refl _
  refine p1.trans (List.Perm.append_left A ?_ |>.trans p2.symm)
  have q1 : (C ++ [n] ++ B ++ D).Perm (B ++ C ++ D ++ [n]) := by
    have ha : (C ++ [n] ++ B ++ D).Perm (C ++ B ++ D ++ [n]) := by
      have hnb : ([n] ++ B).Perm (B ++ [n]) := List.perm_append_comm
      have h1' : (C ++ ([n] ++ B) ++ D).Perm (C ++ (B ++ [n]) ++ D) :=
        ((List.Perm.append_left C hnb).append_right D)
      have hnd : ([n] ++ D).Perm (D ++ [n]) := List.perm_append_comm
      have h2' : ((C ++ B) ++ ([n] ++ D)).Perm ((C ++ B) ++ (D ++ [n])) :=
        List.Perm.append_left (C ++ B) hnd
      simpa only [List.append_assoc] using h1'.trans (by simpa only [List.append_assoc] using h2')
    have hcb : (C ++ B).Perm (B ++ C) := List.perm_append_comm
    exact ha.trans (((hcb.append_right D).append_right [n]))
  exact q1

private lemma combine_isW2 {n i r_idx : ℕ} {M₀ L₀ : List ℕ}
    (hi1 : 1 ≤ i) (hin : i < n) (hr : r_idx ≤ i)
    (hM_perm : M₀.Perm (List.range i)) (hL_perm : L₀.Perm (List.range (n - i)))
    (hM_w2 : IsW2 M₀) (hL_w2 : IsW2 L₀) (hleg : isLegal M₀ r_idx) :
    IsW2 (combine n i r_idx M₀ L₀) := by
  set k := n - i - 1
  set r := k + r_idx
  set L := L₀.map (fL n i r_idx)
  set M := M₀.map (fM n i r_idx)
  have hperm := combine_perm hi1 hin hr hM_perm hL_perm
  have hnd : (L ++ n :: M).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hndL0 : L₀.Nodup := hL_perm.nodup_iff.mpr List.nodup_range
  have hndM0 : M₀.Nodup := hM_perm.nodup_iff.mpr List.nodup_range
  have hallL0 : ∀ x ∈ L₀, x < n - i := fun x hx => List.mem_range.mp (hL_perm.subset hx)
  have hallM0 : ∀ y ∈ M₀, y < i := fun y hy => List.mem_range.mp (hM_perm.subset hy)
  -- Order-isomorphism on L and M
  let fL' : ℕ → ℕ := fun x => if x < k then x else x + r_idx
  have hfL' : StrictMono fL' := by intro a b hab; dsimp only [fL']; split_ifs <;> omega
  have hL_eq : L = L₀.map fL' := by
    apply List.map_congr_left
    intro x hx
    have hlt := hallL0 x hx
    simp only [fL, fL', k]; split_ifs <;> omega
  have hL_w2' : IsW2 L := by rw [hL_eq]; exact (isW2_map_strictMono hndL0 hfL').mpr hL_w2
  have hM_w2' : IsW2 M := (isW2_map_strictMono hndM0 (fM_strictMono n i r_idx hin)).mpr hM_w2
  have hndL : L.Nodup := (List.nodup_append.mp hnd).1
  have hndM : M.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
  have hdisjLM : ∀ x ∈ L, ∀ y ∈ M, x ≠ y := fun x hx y hy =>
    (List.nodup_append.mp hnd).2.2 x hx y (by simp [hy])
  have hL_le_r : ∀ x ∈ L, x ≤ r := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    have := hallL0 x₀ hx₀
    simp only [fL, r, k]; split_ifs <;> omega
  have hL_lt_n : ∀ x ∈ L, x < n := fun x hx => by have := hL_le_r x hx; omega
  have hM_ge_k : ∀ y ∈ M, k ≤ y := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    simp only [fM, k]; split_ifs <;> omega
  have hM_lt_n : ∀ y ∈ M, y < n := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    have := hallM0 y₀ hy₀
    simp only [fM]; split_ifs <;> omega
  have hL_ne_r_lt_k : ∀ x ∈ L, x ≠ r → x < k := by
    intro x hx hne
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    have := hallL0 x₀ hx₀
    simp only [fL, r, k] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  have hM_ne_r : ∀ y ∈ M, y ≠ r := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    simp only [fM, r, k]; split_ifs <;> omega
  have hL_west := (isW2_iff hndL).mp hL_w2'
  have hM_west := (isW2_iff hndM).mp hM_w2'
  -- Helper: if u in L ++ n :: M and Before (L ++ n :: M) u v and v in L, then u in L and Before L u v
  have hBefore_in_L : ∀ u v, Before (L ++ n :: M) u v → v ∈ L → u ∈ L ∧ Before L u v := by
    intro u v huv hvL
    rw [Before_append, Before_cons] at huv
    rcases huv with h | (⟨rfl, hvM⟩ | h) | ⟨_, hvNM⟩
    · exact ⟨Before_mem_left h, h⟩
    · exact False.elim (hdisjLM v hvL v hvM rfl)
    · exact False.elim (hdisjLM v hvL v (Before_mem_right h) rfl)
    · simp only [List.mem_cons] at hvNM
      rcases hvNM with hvn | hvM
      · have := hL_lt_n v hvL; omega
      · exact False.elim (hdisjLM v hvL v hvM rfl)
  have hBefore_in_M : ∀ u v, Before (L ++ n :: M) u v → u ∈ M → v ∈ M ∧ Before M u v := by
    intro u v huv huM
    rw [Before_append, Before_cons] at huv
    rcases huv with h | (⟨hun, _⟩ | h) | ⟨huL, _⟩
    · exact False.elim (hdisjLM u (Before_mem_left h) u huM rfl)
    · have := hM_lt_n u huM; omega
    · exact ⟨Before_mem_right h, h⟩
    · exact False.elim (hdisjLM u huL u huM rfl)
  -- Helper: legal space in M translates to r
  have hM_leg_r : ¬ ∃ x y z, Before M x y ∧ Before M y z ∧ z < r ∧ r < x ∧ x < y := by
    rintro ⟨x, y, z, hxy, hyz, hzr, hrx, hxy_lt⟩
    obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp (Before_mem_left hxy)
    obtain ⟨y₀, _, rfl⟩ := List.mem_map.mp (Before_mem_right hxy)
    obtain ⟨z₀, _, rfl⟩ := List.mem_map.mp (Before_mem_right hyz)
    have hxy0 := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mp hxy
    have hyz0 := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mp hyz
    have hlt0 : x₀ < y₀ := (fM_strictMono n i r_idx hin).lt_iff_lt.mp hxy_lt
    have hz0 : z₀ < r_idx := by
      simp only [fM, r, k] at hzr; split_ifs at hzr <;> omega
    have hx0 : r_idx ≤ x₀ := by
      simp only [fM, r, k] at hrx; split_ifs at hrx <;> omega
    exact hleg ⟨x₀, y₀, z₀, hxy0, hyz0, hz0, hx0, hlt0⟩
  -- Prove West's conditions for L ++ n :: M!
  rw [show combine n i r_idx M₀ L₀ = L ++ n :: M from rfl, isW2_iff hnd]
  constructor
  · -- Condition 1: avoid 2341
    rintro b c d a hbc hcd hda ⟨hab, hbc_lt, hcd_lt⟩
    have ha_mem : a ∈ L ++ n :: M := Before_mem_right hda
    simp only [List.mem_append, List.mem_cons] at ha_mem
    rcases ha_mem with haL | han | haM
    · obtain ⟨hdL, hdaL⟩ := hBefore_in_L d a hda haL
      obtain ⟨hcL, hcdL⟩ := hBefore_in_L c d hcd hdL
      obtain ⟨hbL, hbcL⟩ := hBefore_in_L b c hbc hcL
      exact hL_west.1 b c d a hbcL hcdL hdaL ⟨hab, hbc_lt, hcd_lt⟩
    · have hd_mem : d ∈ L ++ n :: M := Before_mem_left hda
      simp only [List.mem_append, List.mem_cons] at hd_mem
      rcases hd_mem with hdL | hdn | hdM
      · have := hL_lt_n d hdL; omega
      · omega
      · have := hM_lt_n d hdM; omega
    · have hb_mem : b ∈ L ++ n :: M := Before_mem_left hbc
      simp only [List.mem_append, List.mem_cons] at hb_mem
      rcases hb_mem with hbL | hbn | hbM
      · have hbr : b = r := by
          by_contra hne
          have hbk := hL_ne_r_lt_k b hbL hne
          have hak := hM_ge_k a haM
          omega
        subst hbr
        have hc_mem : c ∈ L ++ n :: M := Before_mem_right hbc
        simp only [List.mem_append, List.mem_cons] at hc_mem
        rcases hc_mem with hcL | hcn | hcM
        · have := hL_le_r c hcL; omega
        · have hd_mem : d ∈ L ++ n :: M := Before_mem_right hcd
          simp only [List.mem_append, List.mem_cons] at hd_mem
          rcases hd_mem with hdL | hdn | hdM
          · have := hL_lt_n d hdL; omega
          · omega
          · have := hM_lt_n d hdM; omega
        · obtain ⟨hdM, hcdM⟩ := hBefore_in_M c d hcd hcM
          obtain ⟨_, hdaM⟩ := hBefore_in_M d a hda hdM
          exact hM_leg_r ⟨c, d, a, hcdM, hdaM, hab, hbc_lt, hcd_lt⟩
      · have hc_mem : c ∈ L ++ n :: M := Before_mem_right hbc
        simp only [List.mem_append, List.mem_cons] at hc_mem
        rcases hc_mem with hcL | hcn | hcM
        · have := hL_lt_n c hcL; omega
        · omega
        · have := hM_lt_n c hcM; omega
      · obtain ⟨hcM, hbcM⟩ := hBefore_in_M b c hbc hbM
        obtain ⟨hdM, hcdM⟩ := hBefore_in_M c d hcd hcM
        obtain ⟨_, hdaM⟩ := hBefore_in_M d a hda hdM
        exact hM_west.1 b c d a hbcM hcdM hdaM ⟨hab, hbc_lt, hcd_lt⟩
  · -- Condition 2: every 3241 is part of 35241
    intro c b d a hcb hbd hda hab hbc_lt hcd_lt
    have ha_mem : a ∈ L ++ n :: M := Before_mem_right hda
    simp only [List.mem_append, List.mem_cons] at ha_mem
    rcases ha_mem with haL | han | haM
    · obtain ⟨hdL, hdaL⟩ := hBefore_in_L d a hda haL
      obtain ⟨hbL, hbdL⟩ := hBefore_in_L b d hbd hdL
      obtain ⟨hcL, hcbL⟩ := hBefore_in_L c b hcb hbL
      obtain ⟨e, hce, heb, hde⟩ := hL_west.2 c b d a hcbL hbdL hdaL hab hbc_lt hcd_lt
      exact ⟨e, Before_append.mpr (Or.inl hce), Before_append.mpr (Or.inl heb), hde⟩
    · have hd_mem : d ∈ L ++ n :: M := Before_mem_left hda
      simp only [List.mem_append, List.mem_cons] at hd_mem
      rcases hd_mem with hdL | hdn | hdM
      · have := hL_lt_n d hdL; omega
      · omega
      · have := hM_lt_n d hdM; omega
    · have hc_mem : c ∈ L ++ n :: M := Before_mem_left hcb
      simp only [List.mem_append, List.mem_cons] at hc_mem
      rcases hc_mem with hcL | hcn | hcM
      · have hcr : c = r := by
          by_contra hne
          have hck := hL_ne_r_lt_k c hcL hne
          have hak := hM_ge_k a haM
          omega
        subst hcr
        have hb_mem : b ∈ L ++ n :: M := Before_mem_right hcb
        simp only [List.mem_append, List.mem_cons] at hb_mem
        rcases hb_mem with hbL | hbn | hbM
        · have hbk := hL_ne_r_lt_k b hbL (by omega)
          have hak := hM_ge_k a haM
          omega
        · have := hL_lt_n r hcL; omega
        · -- b in M, so d in M (hence d < n), and n sits strictly between r in L and b in M!
          obtain ⟨hdM, _⟩ := hBefore_in_M b d hbd hbM
          exact ⟨n, Before_append.mpr (Or.inr (Or.inr ⟨hcL, by simp⟩)),
                    Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inl ⟨rfl, hbM⟩)))),
                    hM_lt_n d hdM⟩
      · have hd_mem : d ∈ L ++ n :: M := Before_mem_right hbd
        simp only [List.mem_append, List.mem_cons] at hd_mem
        rcases hd_mem with hdL | hdn | hdM
        · have := hL_lt_n d hdL; omega
        · omega
        · have := hM_lt_n d hdM; omega
      · obtain ⟨hbM, hcbM⟩ := hBefore_in_M c b hcb hcM
        obtain ⟨hdM, hbdM⟩ := hBefore_in_M b d hbd hbM
        obtain ⟨_, hdaM⟩ := hBefore_in_M d a hda hdM
        obtain ⟨e, hce, heb, hde⟩ := hM_west.2 c b d a hcbM hbdM hdaM hab hbc_lt hcd_lt
        exact ⟨e, Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hce)))),
                  Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr heb)))), hde⟩

private lemma combine_leg {n i r_idx : ℕ} {M₀ L₀ : List ℕ}
    (hi1 : 1 ≤ i) (hin : i < n) (hr : r_idx ≤ i)
    (hM_perm : M₀.Perm (List.range i)) (hL_perm : L₀.Perm (List.range (n - i))) :
    leg (combine n i r_idx M₀ L₀) =
      leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card := by
  set k := n - i - 1
  set r := k + r_idx
  set L := L₀.map (fL n i r_idx)
  set M := M₀.map (fM n i r_idx)
  have hperm := combine_perm hi1 hin hr hM_perm hL_perm
  have hlen : (combine n i r_idx M₀ L₀).length = n + 1 := by simpa using hperm.length_eq
  have hlenL0 : L₀.length = n - i := by simpa using hL_perm.length_eq
  have hlenM0 : M₀.length = i := by simpa using hM_perm.length_eq
  have hallL0 : ∀ x ∈ L₀, x < n - i := fun x hx => List.mem_range.mp (hL_perm.subset hx)
  have hallM0 : ∀ y ∈ M₀, y < i := fun y hy => List.mem_range.mp (hM_perm.subset hy)
  let fL' : ℕ → ℕ := fun x => if x < k then x else x + r_idx
  have hfL' : StrictMono fL' := by intro a b hab; dsimp only [fL']; split_ifs <;> omega
  have hL_eq : L = L₀.map fL' := by
    apply List.map_congr_left
    intro x hx
    have := hallL0 x hx
    simp only [fL, fL', k]; split_ifs <;> omega
  have hnd : (L ++ n :: M).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hdisjLM : ∀ x ∈ L, ∀ y ∈ M, x ≠ y := fun x hx y hy =>
    (List.nodup_append.mp hnd).2.2 x hx y (by simp [hy])
  have hL_le_r : ∀ x ∈ L, x ≤ r := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    have := hallL0 x₀ hx₀
    simp only [fL, r, k]; split_ifs <;> omega
  have hL_lt_n : ∀ x ∈ L, x < n := fun x hx => by have := hL_le_r x hx; omega
  have hM_ge_k : ∀ y ∈ M, k ≤ y := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    simp only [fM, k]; split_ifs <;> omega
  have hM_lt_n : ∀ y ∈ M, y < n := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    have := hallM0 y₀ hy₀
    simp only [fM]; split_ifs <;> omega
  have hr_mem_L : r ∈ L := by
    rw [List.mem_map]
    refine ⟨k, hL_perm.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
    simp [fL, r, k]
  -- Range 1: a <= k -> isLegal pi a <-> isLegal L0 a
  have hR1 : ∀ a, a ≤ k → (isLegal (L ++ n :: M) a ↔ isLegal L₀ a) := by
    intro a ha
    constructor
    · intro h ⟨x₀, y₀, z₀, hxy, hyz, hza, hax, hxy_lt⟩
      have hx0lt := hallL0 x₀ (Before_mem_left hxy)
      have hz0lt := hallL0 z₀ (Before_mem_right hyz)
      have hxyL : Before L (fL' x₀) (fL' y₀) := by rw [hL_eq]; exact (Before_map_iff hfL'.injective).mpr hxy
      have hyzL : Before L (fL' y₀) (fL' z₀) := by rw [hL_eq]; exact (Before_map_iff hfL'.injective).mpr hyz
      refine h ⟨fL' x₀, fL' y₀, fL' z₀, Before_append.mpr (Or.inl hxyL), Before_append.mpr (Or.inl hyzL), ?_, ?_, hfL' hxy_lt⟩
      · dsimp only [fL']; split_ifs <;> omega
      · dsimp only [fL']; split_ifs <;> omega
    · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
      have hzL : z ∈ L := by
        have hzmem : z ∈ L ++ n :: M := Before_mem_right hyz
        simp only [List.mem_append, List.mem_cons] at hzmem
        rcases hzmem with hz | rfl | hzM
        · exact hz
        · omega
        · have := hM_ge_k z hzM; omega
      have hBefore_L : ∀ u v, Before (L ++ n :: M) u v → v ∈ L → u ∈ L ∧ Before L u v := by
        intro u v huv hvL
        rw [Before_append, Before_cons] at huv
        rcases huv with h1 | (⟨rfl, hvM⟩ | h1) | ⟨_, hvNM⟩
        · exact ⟨Before_mem_left h1, h1⟩
        · exact False.elim (hdisjLM v hvL v hvM rfl)
        · exact False.elim (hdisjLM v hvL v (Before_mem_right h1) rfl)
        · simp only [List.mem_cons] at hvNM
          rcases hvNM with hvn | hvM
          · have := hL_lt_n v hvL; omega
          · exact False.elim (hdisjLM v hvL v hvM rfl)
      obtain ⟨hyL, hyzL⟩ := hBefore_L y z hyz hzL
      obtain ⟨hxL, hxyL⟩ := hBefore_L x y hxy hyL
      rw [hL_eq] at hxyL hyzL
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp (Before_mem_left hxyL)
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp (Before_mem_right hxyL)
      obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp (Before_mem_right hyzL)
      have hxy0 := (Before_map_iff hfL'.injective).mp hxyL
      have hyz0 := (Before_map_iff hfL'.injective).mp hyzL
      refine h ⟨x₀, y₀, z₀, hxy0, hyz0, ?_, ?_, hfL'.lt_iff_lt.mp hxy_lt⟩
      · dsimp only [fL'] at hza; split_ifs at hza <;> omega
      · dsimp only [fL'] at hax; split_ifs at hax <;> omega
  -- Range 2: k + 1 <= a <= r -> NOT isLegal pi a
  have hR2 : ∀ a, k + 1 ≤ a → a ≤ r → ¬ isLegal (L ++ n :: M) a := by
    intro a ha1 ha2 h
    have hr_pos : 0 < r_idx := by omega
    have hk_mem_M : k ∈ M := by
      rw [List.mem_map]
      refine ⟨0, hM_perm.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
      simp [fM, k, hr_pos]
    exact h ⟨r, n, k,
      Before_append.mpr (Or.inr (Or.inr ⟨hr_mem_L, by simp⟩)),
      Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inl ⟨rfl, hk_mem_M⟩)))),
      by omega, ha2, by omega⟩
  -- Range 3: r + 1 <= a <= n - 1 -> isLegal pi a <-> isLegal M0 (a - (k + 1))
  have hR3 : ∀ a, r + 1 ≤ a → a ≤ n - 1 → (isLegal (L ++ n :: M) a ↔ isLegal M₀ (a - (k + 1))) := by
    intro a ha1 ha2
    constructor
    · intro h ⟨x₀, y₀, z₀, hxy, hyz, hza, hax, hxy_lt⟩
      have hxyM := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mpr hxy
      have hyzM := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mpr hyz
      refine h ⟨fM n i r_idx x₀, fM n i r_idx y₀, fM n i r_idx z₀,
        Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hxyM)))),
        Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hyzM)))), ?_, ?_,
        fM_strictMono n i r_idx hin hxy_lt⟩
      · simp only [fM]; split_ifs <;> omega
      · simp only [fM]; split_ifs <;> omega
    · intro h ⟨x, y, z, hxy, hyz, hza, hax, hxy_lt⟩
      have hxM : x ∈ M := by
        have hxmem : x ∈ L ++ n :: M := Before_mem_left hxy
        simp only [List.mem_append, List.mem_cons] at hxmem
        rcases hxmem with hxL | hxn | hxM
        · have := hL_le_r x hxL; omega
        · have hymem : y ∈ L ++ n :: M := Before_mem_right hxy
          simp only [List.mem_append, List.mem_cons] at hymem
          rcases hymem with hyL | hyn | hyM
          · have := hL_lt_n y hyL; omega
          · omega
          · have := hM_lt_n y hyM; omega
        · exact hxM
      have hBefore_M : ∀ u v, Before (L ++ n :: M) u v → u ∈ M → v ∈ M ∧ Before M u v := by
        intro u v huv huM
        rw [Before_append, Before_cons] at huv
        rcases huv with h1 | (⟨hun, _⟩ | h1) | ⟨huL, _⟩
        · exact False.elim (hdisjLM u (Before_mem_left h1) u huM rfl)
        · have := hM_lt_n u huM; omega
        · exact ⟨Before_mem_right h1, h1⟩
        · exact False.elim (hdisjLM u huL u huM rfl)
      obtain ⟨hyM, hxyM⟩ := hBefore_M x y hxy hxM
      obtain ⟨_, hyzM⟩ := hBefore_M y z hyz hyM
      obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp (Before_mem_left hxyM)
      obtain ⟨y₀, _, rfl⟩ := List.mem_map.mp (Before_mem_right hxyM)
      obtain ⟨z₀, _, rfl⟩ := List.mem_map.mp (Before_mem_right hyzM)
      have hxy0 := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mp hxyM
      have hyz0 := (Before_map_iff (fM_strictMono n i r_idx hin).injective).mp hyzM
      refine h ⟨x₀, y₀, z₀, hxy0, hyz0, ?_, ?_, (fM_strictMono n i r_idx hin).lt_iff_lt.mp hxy_lt⟩
      · simp only [fM] at hza; split_ifs at hza <;> omega
      · simp only [fM] at hax; split_ifs at hax <;> omega
  -- Range 4: a = n and a = n + 1 are both legal!
  have hRn : isLegal (L ++ n :: M) n := by
    rintro ⟨x, y, _, hxy, _, _, hnx, hxy_lt⟩
    have hymem : y ∈ L ++ n :: M := Before_mem_right hxy
    simp only [List.mem_append, List.mem_cons] at hymem
    rcases hymem with hyL | rfl | hyM
    · have := hL_lt_n y hyL; omega
    · omega
    · have := hM_lt_n y hyM; omega
  have hRn1 : isLegal (L ++ n :: M) (n + 1) := by
    apply isLegal_ge_of_all_lt
    intro x hx
    exact List.mem_range.mp (hperm.subset hx)
  -- Partition legalSet (L ++ n :: M) into S1 (<= k), S3 (r+1 .. n-1), and {n, n+1}!
  let S := legalSet (combine n i r_idx M₀ L₀)
  let S1 := S.filter (fun a => a ≤ k)
  let S3 := S.filter (fun a => r + 1 ≤ a ∧ a ≤ n - 1)
  let S4 : Finset ℕ := {n, n + 1}
  have hpart : S = S1 ∪ S3 ∪ S4 := by
    ext a
    simp only [S, S1, S3, S4, legalSet, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton, hlen]
    constructor
    · rintro ⟨ha, hleg_a⟩
      by_cases c1 : a ≤ k
      · left; left; exact ⟨⟨ha, hleg_a⟩, c1⟩
      · by_cases c2 : a ≤ r
        · exact False.elim (hR2 a (by omega) c2 hleg_a)
        · by_cases c3 : a ≤ n - 1
          · left; right; exact ⟨⟨ha, hleg_a⟩, by omega, c3⟩
          · right; omega
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (rfl | rfl))
      · exact h
      · exact h
      · exact ⟨by omega, hRn⟩
      · exact ⟨by omega, hRn1⟩
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro a h1 h3
    simp only [S1, S3, Finset.mem_filter] at h1 h3; omega
  have hdisj13_4 : Disjoint (S1 ∪ S3) S4 := by
    rw [Finset.disjoint_left]; intro a h13 h4
    simp only [S1, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h13 h4
    rcases h13 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rcases h4 with rfl | rfl <;> omega
  have hcardS : S.card = S1.card + S3.card + 2 := by
    rw [hpart, Finset.card_union_of_disjoint hdisj13_4, Finset.card_union_of_disjoint hdisj13,
      Finset.card_pair (by omega)]
  -- S1.card + 1 = leg L0
  have hS1_eq : insert (n - i) S1 = legalSet L₀ := by
    ext a
    simp only [S1, S, legalSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hlen, hlenL0]
    by_cases ha : a = n - i
    · rw [ha]
      simp only [true_or, true_iff]
      exact ⟨by omega, isLegal_ge_of_all_lt hallL0⟩
    · simp only [ha, false_or]
      constructor
      · rintro ⟨⟨_, hleg_a⟩, hak⟩
        exact ⟨by omega, (hR1 a hak).mp hleg_a⟩
      · rintro ⟨ha_lt, hleg_a⟩
        have hak : a ≤ k := by omega
        exact ⟨⟨by omega, (hR1 a hak).mpr hleg_a⟩, hak⟩
  have hS1_card : leg L₀ = S1.card + 1 := by
    unfold leg
    rw [← hS1_eq, Finset.card_insert_of_notMem]
    simp only [S1, Finset.mem_filter]; omega
  -- S3.card + 1 = ((legalSet M0).filter (r_idx <= .)).card
  have hS3_card : ((legalSet M₀).filter (fun y => r_idx ≤ y)).card = S3.card + 1 := by
    let T3 := (legalSet M₀).filter (fun y => r_idx ≤ y ∧ y < i)
    have hTeq : insert i T3 = (legalSet M₀).filter (fun y => r_idx ≤ y) := by
      ext y
      simp only [T3, legalSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hlenM0]
      by_cases hy : y = i
      · rw [hy]
        simp only [true_or, true_iff]
        exact ⟨⟨by omega, isLegal_ge_of_all_lt hallM0⟩, hr⟩
      · simp only [hy, false_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, _⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
    have hTcard : T3.card = S3.card := by
      symm
      refine Finset.card_bij (fun a _ => a - (k + 1)) ?_ ?_ ?_
      · intro a ha
        simp only [S3, S, T3, legalSet, Finset.mem_filter, Finset.mem_range, hlen, hlenM0] at ha ⊢
        obtain ⟨⟨_, hleg_a⟩, ha1, ha2⟩ := ha
        exact ⟨⟨by omega, (hR3 a ha1 ha2).mp hleg_a⟩, by omega, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [S3, Finset.mem_filter] at ha₁ ha₂
        omega
      · intro y hy
        simp only [T3, legalSet, Finset.mem_filter, Finset.mem_range, hlenM0] at hy
        refine ⟨y + (k + 1), ?_, by omega⟩
        simp only [S3, S, legalSet, Finset.mem_filter, Finset.mem_range, hlen]
        have ha1 : r + 1 ≤ y + (k + 1) := by omega
        have ha2 : y + (k + 1) ≤ n - 1 := by omega
        refine ⟨⟨by omega, (hR3 (y + (k + 1)) ha1 ha2).mpr ?_⟩, ha1, ha2⟩
        simpa [show y + (k + 1) - (k + 1) = y by omega] using hy.1.2
    rw [← hTeq, Finset.card_insert_of_notMem, hTcard]
    simp only [T3, Finset.mem_filter]; omega
  change S.card = leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card
  omega

private lemma fert_tailExt_combine {n i r_idx : ℕ} {M₀ L₀ : List ℕ}
    (hi1 : 1 ≤ i) (hin : i < n) (hr : r_idx ≤ i)
    (hM_perm : M₀.Perm (List.range i)) (hL_perm : L₀.Perm (List.range (n - i))) (ℓ : ℕ) :
    fert (tailExt (combine n i r_idx M₀ L₀) ℓ) =
      ∑ j ∈ Finset.range ℓ, fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j)) := by
  set k := n - i - 1
  set r := k + r_idx
  set L := L₀.map (fL n i r_idx)
  set M := M₀.map (fM n i r_idx)
  have hperm := combine_perm hi1 hin hr hM_perm hL_perm
  have hlen : (combine n i r_idx M₀ L₀).length = n + 1 := by simpa using hperm.length_eq
  have hlenL0 : L₀.length = n - i := by simpa using hL_perm.length_eq
  have hlenM0 : M₀.length = i := by simpa using hM_perm.length_eq
  have hndL0 : L₀.Nodup := hL_perm.nodup_iff.mpr List.nodup_range
  have hndM0 : M₀.Nodup := hM_perm.nodup_iff.mpr List.nodup_range
  have hallL0 : ∀ x ∈ L₀, x < n - i := fun x hx => List.mem_range.mp (hL_perm.subset hx)
  have hallM0 : ∀ y ∈ M₀, y < i := fun y hy => List.mem_range.mp (hM_perm.subset hy)
  have hMne : M ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [M, hlenM0] at this; omega
  have hLlt : ∀ x ∈ L, x < n := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    have := hallL0 x₀ hx₀; simp only [fL]; split_ifs <;> omega
  have hMlt : ∀ y ∈ M, y < n := by
    intro y hy
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    have := hallM0 y₀ hy₀; simp only [fM]; split_ifs <;> omega
  let T := (List.range ℓ).map (· + (n + 1))
  have hEq : tailExt (combine n i r_idx M₀ L₀) ℓ = L ++ n :: M ++ T := by
    unfold tailExt
    rw [hlen]
    simp [combine, L, M, T, List.append_assoc]
  have hTlen : T.length = ℓ := by simp [T]
  have hTn : ∀ t ∈ T, n < t := by
    intro t ht; obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht; omega
  have hTpw : T.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
  have hndAll : (L ++ n :: M ++ T).Nodup := by
    have hndC : (L ++ n :: M).Nodup := hperm.nodup_iff.mpr List.nodup_range
    rw [List.nodup_append]
    refine ⟨hndC, hTpw.imp (fun h => Nat.ne_of_lt h), ?_⟩
    intro x hx y hy hxy
    have hxlt : x < n + 1 := List.mem_range.mp (hperm.subset hx)
    have hyn := hTn y hy
    omega
  rw [hEq, fert_decomp T.length L M T n le_rfl hndAll hMne hLlt hMlt hTn hTpw, hTlen]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjℓ : j < ℓ := Finset.mem_range.mp hj
  rw [mul_comm]
  congr 1
  · -- fert (M ++ T.take j) = fert (tailExt M0 j)
    let gS : ℕ → ℕ := fun y => if y < r_idx then y + k else if y < i then y + (k + 1) else y + (n + 1 - i)
    have hgS : StrictMono gS := by
      intro a b hab; dsimp only [gS]; split_ifs <;> omega
    have hndS : (tailExt M₀ j).Nodup := by
      unfold tailExt; rw [List.nodup_append]
      refine ⟨hndM0, List.nodup_range.map (fun a b h => by omega), ?_⟩
      intro x hx y hy hxy
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
      have := hallM0 x hx; omega
    have hmapS : (tailExt M₀ j).map gS = M ++ T.take j := by
      unfold tailExt; rw [List.map_append]
      congr 1
      · apply List.map_congr_left
        intro y hy
        have := hallM0 y hy
        simp only [gS, fM, k]; split_ifs <;> omega
      · apply List.ext_getElem
        · simp [T, hlenM0]; omega
        · intro c h1 h2
          simp only [List.getElem_map, List.getElem_range, List.getElem_take, T, hlenM0, gS]
          have h1' : ¬ (c + i < r_idx) := by omega
          have h2' : ¬ (c + i < i) := by omega
          simp [h1', h2']; omega
    rw [← hmapS, fert_map_strictMono hndS hgS]
  · -- fert (L ++ n :: T.drop (j + 1)) = fert (tailExt L0 (ℓ - j))
    let gU : ℕ → ℕ := fun x =>
      if x < k then x else if x = k then r else if x = n - i then n else x + (i + j + 1)
    have hgU : StrictMono gU := by
      intro a b hab; dsimp only [gU]; split_ifs <;> omega
    have hndU : (tailExt L₀ (ℓ - j)).Nodup := by
      unfold tailExt; rw [List.nodup_append]
      refine ⟨hndL0, List.nodup_range.map (fun a b h => by omega), ?_⟩
      intro x hx y hy hxy
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
      have := hallL0 x hx; omega
    have hmapU : (tailExt L₀ (ℓ - j)).map gU = L ++ n :: T.drop (j + 1) := by
      unfold tailExt; rw [List.map_append]
      congr 1
      · apply List.map_congr_left
        intro x hx
        have := hallL0 x hx
        simp only [gU, fL, r, k]; split_ifs <;> omega
      · apply List.ext_getElem
        · simp [T, hlenL0]; omega
        · intro c h1 h2
          cases c with
          | zero =>
            simp only [List.getElem_map, List.getElem_range, List.getElem_cons_zero, hlenL0, zero_add, gU]
            have h1' : ¬ (n - i < k) := by omega
            have h2' : ¬ (n - i = k) := by omega
            simp [h1', h2']
          | succ c =>
            simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ, List.getElem_drop, T, hlenL0, gU]
            have h1' : ¬ (c + 1 + (n - i) < k) := by omega
            have h2' : ¬ (c + 1 + (n - i) = k) := by omega
            simp [h1', h2']; omega
    rw [← hmapU, fert_map_strictMono hndU hgU]

private lemma combine_inj {n : ℕ}
    {i₁ r₁ i₂ r₂ : ℕ} {M₁ L₁ M₂ L₂ : List ℕ}
    (hi₁1 : 1 ≤ i₁) (hi₁n : i₁ < n) (hr₁ : r₁ ≤ i₁)
    (hM₁ : M₁.Perm (List.range i₁)) (hL₁ : L₁.Perm (List.range (n - i₁)))
    (hi₂1 : 1 ≤ i₂) (hi₂n : i₂ < n) (hr₂ : r₂ ≤ i₂)
    (hM₂ : M₂.Perm (List.range i₂)) (hL₂ : L₂.Perm (List.range (n - i₂)))
    (heq : combine n i₁ r₁ M₁ L₁ = combine n i₂ r₂ M₂ L₂) :
    i₁ = i₂ ∧ r₁ = r₂ ∧ M₁ = M₂ ∧ L₁ = L₂ := by
  unfold combine at heq
  have hn1 : n ∉ L₁.map (fL n i₁ r₁) := by
    intro h; obtain ⟨x, hx, hfx⟩ := List.mem_map.mp h
    have := List.mem_range.mp (hL₁.subset hx)
    simp only [fL] at hfx; split_ifs at hfx <;> omega
  have hn2 : n ∉ L₂.map (fL n i₂ r₂) := by
    intro h; obtain ⟨x, hx, hfx⟩ := List.mem_map.mp h
    have := List.mem_range.mp (hL₂.subset hx)
    simp only [fL] at hfx; split_ifs at hfx <;> omega
  obtain ⟨hLeq, hMeq⟩ := append_eq_split_of_not_mem hn1 hn2 heq
  have hi : i₁ = i₂ := by
    have := congrArg List.length hMeq
    simp only [List.length_map] at this
    have h1 : M₁.length = i₁ := by simpa using hM₁.length_eq
    have h2 : M₂.length = i₂ := by simpa using hM₂.length_eq
    omega
  subst hi
  have hr : r₁ = r₂ := by
    have hmax1 : ∀ x ∈ L₁.map (fL n i₁ r₁), x ≤ (n - i₁ - 1) + r₁ := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp (hL₁.subset hy); simp only [fL]; split_ifs <;> omega
    have hmax2 : ∀ x ∈ L₂.map (fL n i₁ r₂), x ≤ (n - i₁ - 1) + r₂ := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp (hL₂.subset hy); simp only [fL]; split_ifs <;> omega
    have hmem1 : (n - i₁ - 1) + r₁ ∈ L₁.map (fL n i₁ r₁) :=
      List.mem_map.mpr ⟨n - i₁ - 1, hL₁.mem_iff.mpr (List.mem_range.mpr (by omega)), by simp [fL]⟩
    have hmem2 : (n - i₁ - 1) + r₂ ∈ L₂.map (fL n i₁ r₂) :=
      List.mem_map.mpr ⟨n - i₁ - 1, hL₂.mem_iff.mpr (List.mem_range.mpr (by omega)), by simp [fL]⟩
    have h12 := hmax2 _ (hLeq ▸ hmem1)
    have h21 := hmax1 _ (hLeq.symm ▸ hmem2)
    omega
  subst hr
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact List.map_injective_iff.mpr (fM_strictMono n i₁ r₁ hi₁n).injective hMeq
  · apply List.ext_getElem
    · have := congrArg List.length hLeq; simpa using this
    · intro idx h1 h2
      have hget := congrArg (fun l => l[idx]?) hLeq
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.map_some, Option.some.injEq] at hget
      have ha := List.mem_range.mp (hL₁.subset (List.getElem_mem h1))
      have hb := List.mem_range.mp (hL₂.subset (List.getElem_mem h2))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := fL_strictMonoOn n i₁ r₁ _ _ ha hb hlt; omega
      · have := fL_strictMonoOn n i₁ r₁ _ _ hb ha hgt; omega

private lemma combine_surj {n : ℕ} {π : List ℕ}
    (hπ : π ∈ W2 (n + 1)) (hhead : π.head? ≠ some n) (hlast : π.getLast? ≠ some n) :
    ∃ i r_idx M₀ L₀,
      1 ≤ i ∧ i < n ∧ r_idx ≤ i ∧ M₀ ∈ W2 i ∧ L₀ ∈ W2 (n - i) ∧ isLegal M₀ r_idx ∧
      combine n i r_idx M₀ L₀ = π := by
  obtain ⟨hperm, hw2⟩ := mem_W2_iff.mp hπ
  have hnd : π.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hn_mem : n ∈ π := hperm.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨L, M, rfl⟩ := List.append_of_mem hn_mem
  have hLne : L ≠ [] := by intro h; subst h; simp at hhead
  have hMne : M ≠ [] := by intro h; subst h; simp at hlast
  have hnd' := List.nodup_append.mp hnd
  have hndL : L.Nodup := hnd'.1
  have hndM : M.Nodup := (List.nodup_cons.mp hnd'.2.1).2
  have hnL : n ∉ L := fun h => hnd'.2.2 n h n (by simp) rfl
  have hnM : n ∉ M := (List.nodup_cons.mp hnd'.2.1).1
  have hLM_perm : (L ++ M).Perm (List.range n) := by
    have h1 : (L ++ n :: M).Perm (n :: (L ++ M)) := List.perm_middle
    have h2 : (List.range (n + 1)).Perm (n :: List.range n) := by
      rw [List.range_succ]; exact List.perm_append_singleton n (List.range n)
    exact (List.perm_cons n).mp (h1.symm.trans (hperm.trans h2))
  have hLlt : ∀ x ∈ L, x < n := fun x hx => List.mem_range.mp (hLM_perm.subset (by simp [hx]))
  have hMlt : ∀ y ∈ M, y < n := fun y hy => List.mem_range.mp (hLM_perm.subset (by simp [hy]))
  set i := M.length
  have hi1 : 1 ≤ i := List.length_pos_of_ne_nil hMne
  have hlenLM : L.length + i = n := by simpa [i] using hLM_perm.length_eq
  have hin : i < n := by have := List.length_pos_of_ne_nil hLne; omega
  set k := n - i - 1
  have hlenL : L.length = k + 1 := by omega
  obtain ⟨r, _, hrL, hr_max⟩ := max?_spec hLne
  -- Key West claim: every x in L \ {r} is < every y in M!
  have hwest := (isW2_iff hnd).mp hw2
  have hsep : ∀ x ∈ L, x ≠ r → ∀ y ∈ M, x < y := by
    intro x hx hxr y hy
    by_contra hge
    have hne_xy : x ≠ y := hnd'.2.2 x hx y (by simp [hy])
    have hyx : y < x := by omega
    have hxr_lt : x < r := lt_of_le_of_ne (hr_max x hx) hxr
    have hrn : r < n := hLlt r hrL
    rcases Before_total hx hrL hxr with hxr_b | hrx_b
    · -- 2341: (x, r, n, y)
      exact hwest.1 x r n y
        (Before_append.mpr (Or.inl hxr_b))
        (Before_append.mpr (Or.inr (Or.inr ⟨hrL, by simp⟩)))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inl ⟨rfl, hy⟩)))))
        ⟨hyx, hxr_lt, hrn⟩
    · -- 3241: (r, x, n, y) needs e > n between r and x in L, impossible!
      obtain ⟨e, hre, hex, hne⟩ := hwest.2 r x n y
        (Before_append.mpr (Or.inl hrx_b))
        (Before_append.mpr (Or.inr (Or.inr ⟨hx, by simp⟩)))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inl ⟨rfl, hy⟩)))))
        hyx hxr_lt hrn
      have he_mem : e ∈ L ++ n :: M := Before_mem_right hre
      have he_lt : e < n + 1 := List.mem_range.mp (hperm.subset he_mem)
      omega
  -- Deduce L \ {r} < k and M, r >= k via Finset cardinality!
  let SL := L.toFinset.erase r
  let SM := insert r M.toFinset
  have hSL_card : SL.card = k := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hrL), List.toFinset_card_of_nodup hndL]
    omega
  have hrM : r ∉ M := fun h => hnd'.2.2 r hrL r (by simp [h]) rfl
  have hSM_card : SM.card = i + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hrM]), List.toFinset_card_of_nodup hndM]
  have hSL_lt_SM : ∀ x ∈ SL, ∀ y ∈ SM, x < y := by
    intro x hx y hy
    simp only [SL, SM, Finset.mem_erase, List.mem_toFinset, Finset.mem_insert] at hx hy
    rcases hy with rfl | hyM
    · exact lt_of_le_of_ne (hr_max x hx.2) hx.1
    · exact hsep x hx.2 hx.1 y hyM
  have hL_lt_k : ∀ x ∈ L, x ≠ r → x < k := by
    intro x hx hxr
    by_contra hge
    have hsub : SM ⊆ Finset.Ico (x + 1) n := by
      intro y hy
      rw [Finset.mem_Ico]
      refine ⟨by have := hSL_lt_SM x (Finset.mem_erase.mpr ⟨hxr, List.mem_toFinset.mpr hx⟩) y hy; omega, ?_⟩
      simp only [SM, Finset.mem_insert, List.mem_toFinset] at hy
      rcases hy with hyr | hyM
      · rw [hyr]; exact hLlt r hrL
      · exact hMlt y hyM
    have hc := Finset.card_le_card hsub
    rw [hSM_card, Nat.card_Ico] at hc
    omega
  have hSM_ge_k : ∀ y ∈ SM, k ≤ y := by
    intro y hy
    by_contra hlt
    have hsub : SL ⊆ Finset.range y := by
      intro x hx
      rw [Finset.mem_range]
      exact hSL_lt_SM x hx y hy
    have hc := Finset.card_le_card hsub
    rw [hSL_card, Finset.card_range] at hc
    omega
  have hr_ge_k : k ≤ r := hSM_ge_k r (Finset.mem_insert_self r _)
  have hM_ge_k : ∀ y ∈ M, k ≤ y := fun y hy => hSM_ge_k y (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hy))
  set r_idx := r - k
  have hr_le_i : r_idx ≤ i := by have := hLlt r hrL; omega
  have hr_eq : k + r_idx = r := by omega
  -- Define L0 and M0 as inverse maps!
  let invL : ℕ → ℕ := fun x => if x = r then k else x
  let invM : ℕ → ℕ := fun y => if y < r then y - k else y - (k + 1)
  let L₀ := L.map invL
  let M₀ := M.map invM
  have hL_rec : L₀.map (fL n i r_idx) = L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, invL, fL, id_eq]
    by_cases hxr : x = r
    · subst hxr; simp [k, hr_eq]
    · have := hL_lt_k x hx hxr
      simp [hxr, show x ≠ n - i - 1 by omega]
  have hM_rec : M₀.map (fM n i r_idx) = M := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id M]
    apply List.map_congr_left
    intro y hy
    have hyk := hM_ge_k y hy
    have hyr : y ≠ r := fun h => hrM (h ▸ hy)
    simp only [Function.comp_apply, invM, fM, id_eq]
    split_ifs <;> omega
  have hcomb : combine n i r_idx M₀ L₀ = L ++ n :: M := by
    unfold combine; rw [hL_rec, hM_rec]
  -- Check L0.Perm (range (n - i)) and M0.Perm (range i)
  have hL0_nodup : L₀.Nodup := by
    have hndL' : (L₀.map (fL n i r_idx)).Nodup := by rw [hL_rec]; exact hndL
    exact hndL'.of_map _
  have hM0_nodup : M₀.Nodup := by
    have hndM' : (M₀.map (fM n i r_idx)).Nodup := by rw [hM_rec]; exact hndM
    exact hndM'.of_map _
  have hL0_lt : ∀ x ∈ L₀, x < n - i := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    dsimp only [invL]
    by_cases hyr : y = r
    · simp [hyr, k]; omega
    · have := hL_lt_k y hy hyr; simp [hyr]; omega
  have hM0_lt : ∀ x ∈ M₀, x < i := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hyk := hM_ge_k y hy; have hyn := hMlt y hy; have hyr : y ≠ r := fun h => hrM (h ▸ hy)
    dsimp only [invM]; split_ifs <;> omega
  have hL0_perm : L₀.Perm (List.range (n - i)) := by
    rw [List.perm_iff_count]
    -- Use Finset equality since both are Nodup with same length and L0 ⊆ range (n - i)!
    have hsub : L₀.toFinset ⊆ Finset.range (n - i) := fun x hx =>
      Finset.mem_range.mpr (hL0_lt x (List.mem_toFinset.mp hx))
    have hfin : L₀.toFinset = Finset.range (n - i) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [List.toFinset_card_of_nodup hL0_nodup, Finset.card_range]
      simp [L₀, hlenL]; omega
    intro a
    rw [List.Nodup.count hL0_nodup, List.Nodup.count List.nodup_range]
    have hmem : a ∈ L₀ ↔ a ∈ List.range (n - i) := by
      rw [← List.mem_toFinset, hfin, Finset.mem_range, List.mem_range]
    simp [hmem]
  have hM0_perm : M₀.Perm (List.range i) := by
    rw [List.perm_iff_count]
    have hsub : M₀.toFinset ⊆ Finset.range i := fun x hx =>
      Finset.mem_range.mpr (hM0_lt x (List.mem_toFinset.mp hx))
    have hfin : M₀.toFinset = Finset.range i := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [List.toFinset_card_of_nodup hM0_nodup, Finset.card_range]
      simp [M₀, i]
    intro a
    rw [List.Nodup.count hM0_nodup, List.Nodup.count List.nodup_range]
    have hmem : a ∈ M₀ ↔ a ∈ List.range i := by
      rw [← List.mem_toFinset, hfin, Finset.mem_range, List.mem_range]
    simp [hmem]
  -- Check L0 ∈ W2 (n - i), M0 ∈ W2 i, isLegal M0 r_idx!
  have hL_w2 : IsW2 L := by
    rw [isW2_iff hndL]
    constructor
    · intro b c d a hbc hcd hda
      exact hwest.1 b c d a (Before_append.mpr (Or.inl hbc)) (Before_append.mpr (Or.inl hcd))
        (Before_append.mpr (Or.inl hda))
    · intro c b d a hcb hbd hda hab hbc hcd
      obtain ⟨e, hce, heb, hde⟩ := hwest.2 c b d a (Before_append.mpr (Or.inl hcb))
        (Before_append.mpr (Or.inl hbd)) (Before_append.mpr (Or.inl hda)) hab hbc hcd
      have hbL : b ∈ L := Before_mem_right hcb
      rw [Before_append, Before_cons] at heb
      rcases heb with h1 | (⟨rfl, hbM⟩ | h1) | ⟨_, hbNM⟩
      · have heL : e ∈ L := Before_mem_left h1
        rw [Before_append, Before_cons] at hce
        rcases hce with h2 | (⟨rfl, heM⟩ | h2) | ⟨_, heNM⟩
        · exact ⟨e, h2, h1, hde⟩
        · exact False.elim (hnd'.2.2 e heL e (by simp [heM]) rfl)
        · exact False.elim (hnd'.2.2 e heL e (by simp [Before_mem_right h2]) rfl)
        · simp only [List.mem_cons] at heNM
          rcases heNM with rfl | heM
          · exact False.elim (hnL heL)
          · exact False.elim (hnd'.2.2 e heL e (by simp [heM]) rfl)
      · exact False.elim (hnd'.2.2 b hbL b (by simp [hbM]) rfl)
      · exact False.elim (hnd'.2.2 b hbL b (by simp [Before_mem_right h1]) rfl)
      · simp only [List.mem_cons] at hbNM
        rcases hbNM with rfl | hbM
        · exact False.elim (hnL hbL)
        · exact False.elim (hnd'.2.2 b hbL b (by simp [hbM]) rfl)
  have hM_w2 : IsW2 M := by
    rw [isW2_iff hndM]
    constructor
    · intro b c d a hbc hcd hda
      exact hwest.1 b c d a
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hbc)))))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hcd)))))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hda)))))
    · intro c b d a hcb hbd hda hab hbc hcd
      obtain ⟨e, hce, heb, hde⟩ := hwest.2 c b d a
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hcb)))))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hbd)))))
        (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hda))))) hab hbc hcd
      have hcM : c ∈ M := Before_mem_left hcb
      rw [Before_append, Before_cons] at hce
      rcases hce with h1 | (⟨rfl, _⟩ | h1) | ⟨hcL, _⟩
      · exact False.elim (hnd'.2.2 c (Before_mem_left h1) c (by simp [hcM]) rfl)
      · exact False.elim (hnM hcM)
      · have heM : e ∈ M := Before_mem_right h1
        rw [Before_append, Before_cons] at heb
        rcases heb with h2 | (⟨rfl, _⟩ | h2) | ⟨heL, _⟩
        · exact False.elim (hnd'.2.2 e (Before_mem_left h2) e (by simp [heM]) rfl)
        · exact False.elim (hnM heM)
        · exact ⟨e, h1, h2, hde⟩
        · exact False.elim (hnd'.2.2 e heL e (by simp [heM]) rfl)
      · exact False.elim (hnd'.2.2 c hcL c (by simp [hcM]) rfl)
  let fL' : ℕ → ℕ := fun x => if x < k then x else x + r_idx
  have hfL' : StrictMono fL' := by intro a b hab; dsimp only [fL']; split_ifs <;> omega
  have hL0_w2 : IsW2 L₀ := by
    have hL_eq : L = L₀.map fL' := by
      rw [← hL_rec]
      apply List.map_congr_left
      intro x hx
      have := hL0_lt x hx; simp only [fL, fL', k]; split_ifs <;> omega
    rw [hL_eq] at hL_w2
    exact (isW2_map_strictMono hL0_nodup hfL').mp hL_w2
  have hM0_w2 : IsW2 M₀ := by
    rw [← hM_rec] at hM_w2
    exact (isW2_map_strictMono hM0_nodup (fM_strictMono n i r_idx hin)).mp hM_w2
  have hleg_M0 : isLegal M₀ r_idx := by
    rintro ⟨x₀, y₀, z₀, hxy0, hyz0, hz0, hx0, hxy_lt⟩
    have hxyM : Before M (fM n i r_idx x₀) (fM n i r_idx y₀) := by
      rw [← hM_rec]; exact (Before_map_iff (fM_strictMono n i r_idx hin).injective).mpr hxy0
    have hyzM : Before M (fM n i r_idx y₀) (fM n i r_idx z₀) := by
      rw [← hM_rec]; exact (Before_map_iff (fM_strictMono n i r_idx hin).injective).mpr hyz0
    have hfx_gt : r < fM n i r_idx x₀ := by simp only [fM]; split_ifs <;> omega
    have hfz_lt : fM n i r_idx z₀ < r := by simp only [fM, hz0, ↓reduceIte]; omega
    exact hwest.1 r (fM n i r_idx x₀) (fM n i r_idx y₀) (fM n i r_idx z₀)
      (Before_append.mpr (Or.inr (Or.inr ⟨hrL, by simp [Before_mem_left hxyM]⟩)))
      (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hxyM)))))
      (Before_append.mpr (Or.inr (Or.inl (Before_cons.mpr (Or.inr hyzM)))))
      ⟨hfz_lt, hfx_gt, fM_strictMono n i r_idx hin hxy_lt⟩
  exact ⟨i, r_idx, M₀, L₀, hi1, hin, hr_le_i, mem_W2_iff.mpr ⟨hM0_perm, hM0_w2⟩,
    mem_W2_iff.mpr ⟨hL0_perm, hL0_w2⟩, hleg_M0, hcomb⟩

/-! ### Module 5a: Defant Recurrence for B n ℓ g -/

noncomputable def B (n ℓ g : ℕ) : ℕ :=
  ∑ π ∈ (W2 n).filter (fun π => leg π = g), fert (tailExt π ℓ)

private lemma A134664_eq_sum_B {n : ℕ} (hn : 1 ≤ n) :
    A134664 n = ∑ g ∈ Finset.range (n + 2), B n 0 g := by
  rw [A134664_eq_sum_fert]
  unfold B
  rw [← Finset.sum_fiberwise_of_maps_to (g := leg) (t := Finset.range (n + 2))]
  · refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun π _ => by rw [tailExt_zero]))
  · intro π hπ
    rw [Finset.mem_range]
    have := (leg_bounds (mem_W2_iff.mp hπ).1 hn).2
    omega

private lemma B_zero_g {n ℓ : ℕ} (hn : 1 ≤ n) : B n ℓ 0 = 0 := by
  unfold B
  refine Finset.sum_eq_zero (fun π hπ => ?_)
  have h1 := Finset.mem_filter.mp hπ
  have h2 := (leg_bounds (mem_W2_iff.mp h1.1).1 hn).1
  omega

private lemma B_one (ℓ g : ℕ) : B 1 ℓ g = if g = 2 then cat (ℓ + 1) else 0 := by
  have hW1 : W2 1 = {[0]} := by
    ext π
    rw [mem_W2_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hperm, _⟩
      have : List.range 1 = [0] := rfl
      rw [this] at hperm
      exact List.Perm.eq_singleton hperm
    · rintro rfl
      refine ⟨List.Perm.refl _, ?_⟩
      unfold IsW2; decide
  have hleg0 : leg [0] = 2 := by
    have h1 := leg_bounds (n := 1) (π := [0]) (List.Perm.refl _) le_rfl
    omega
  have htail : tailExt [0] ℓ = List.range (ℓ + 1) := by
    unfold tailExt
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      cases k with
      | zero => simp
      | succ k => simp
  unfold B
  rw [hW1]
  split_ifs with hg
  · subst hg
    have hf : ({[0]} : Finset (List ℕ)).filter (fun π => leg π = 2) = {[0]} := by
      ext π; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact hleg0
    rw [hf, Finset.sum_singleton, htail, fert_range]
  · have hf : ({[0]} : Finset (List ℕ)).filter (fun π => leg π = g) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; rw [hleg0]; exact Ne.symm hg
    rw [hf, Finset.sum_empty]

private lemma B_succ {n ℓ g : ℕ} (hn : 1 ≤ n) (hg : 1 ≤ g) :
    B (n + 1) ℓ g =
      B n (ℓ + 1) (g - 1) +
      ∑ j ∈ Finset.range ℓ,
        (B n j (g - 1) * cat (ℓ - j) +
         ∑ i ∈ Finset.Icc 1 (n - 1),
           ∑ a ∈ Finset.range (i + 2),
             ∑ b ∈ Finset.range (n - i + 2),
               if b + 1 ≤ g ∧ g ≤ a + b then B i j a * B (n - i) (ℓ - j) b else 0) := by
  let S := (W2 (n + 1)).filter (fun π => leg π = g)
  let S_end := S.filter (fun π => π.getLast? = some n)
  let S_start := S.filter (fun π => π.head? = some n)
  let S_mid := S.filter (fun π => π.head? ≠ some n ∧ π.getLast? ≠ some n)
  have hne_both : ∀ π ∈ S, ¬ (π.head? = some n ∧ π.getLast? = some n) := by
    intro π hπ ⟨hh, hl⟩
    have hperm := (mem_W2_iff.mp (Finset.mem_filter.mp hπ).1).1
    have hnd : π.Nodup := hperm.nodup_iff.mpr List.nodup_range
    have hlen : π.length = n + 1 := by simpa using hperm.length_eq
    cases π with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      cases t with
      | nil => simp at hlen; omega
      | cons b t' =>
        have hlast_mem : n ∈ b :: t' := by
          have : (b :: t').getLast? = some n := by simpa using hl
          exact List.mem_of_getLast? this
        exact (List.nodup_cons.mp hnd).1 hlast_mem
  have hpart : S = S_end ∪ S_start ∪ S_mid := by
    ext π
    simp only [S_end, S_start, S_mid, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hπ
      by_cases hl : π.getLast? = some n
      · left; left; exact ⟨hπ, hl⟩
      · by_cases hh : π.head? = some n
        · left; right; exact ⟨hπ, hh⟩
        · right; exact ⟨hπ, hh, hl⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint S_end S_start := by
    rw [Finset.disjoint_left]; intro π h1 h2
    exact hne_both π (Finset.mem_filter.mp h1).1 ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h1).2⟩
  have hd2 : Disjoint (S_end ∪ S_start) S_mid := by
    rw [Finset.disjoint_left]; intro π h12 h3
    simp only [S_end, S_start, S_mid, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h3.2.2 h
    · exact h3.2.1 h
  -- Sum over S_end = B n (ℓ + 1) (g - 1)
  have hEnd : ∑ π ∈ S_end, fert (tailExt π ℓ) = B n (ℓ + 1) (g - 1) := by
    unfold B
    symm
    refine Finset.sum_bij (fun π' _ => π' ++ [n]) ?_ ?_ ?_ ?_
    · intro π' hπ'
      simp only [S_end, S, Finset.mem_filter] at hπ' ⊢
      obtain ⟨hperm', hw2'⟩ := mem_W2_iff.mp hπ'.1
      have hperm : (π' ++ [n]).Perm (List.range (n + 1)) := by
        rw [List.range_succ]; exact hperm'.append_right [n]
      refine ⟨⟨mem_W2_iff.mpr ⟨hperm, (isW2_append_max_iff hperm').mpr hw2'⟩, ?_⟩, by simp⟩
      rw [leg_append_max hperm', hπ'.2]; omega
    · intro a₁ _ a₂ _ h; exact List.append_inj_left' h rfl
    · intro π hπ
      simp only [S_end, S, Finset.mem_filter] at hπ
      obtain ⟨⟨hW2, hleg⟩, hlast⟩ := hπ
      obtain ⟨hperm, hw2⟩ := mem_W2_iff.mp hW2
      have hne : π ≠ [] := by intro h; simp [h] at hlast
      obtain ⟨π', x, rfl⟩ := exists_concat_of_ne_nil hne
      simp only [List.getLast?_append_of_ne_nil _ (by simp : [x] ≠ []), List.getLast?_singleton, Option.some.injEq] at hlast
      subst x
      have hperm' : π'.Perm (List.range n) := by
        rw [List.range_succ] at hperm
        exact (List.perm_append_right_iff [n]).mp hperm
      refine ⟨π', ?_, rfl⟩
      simp only [Finset.mem_filter]
      refine ⟨mem_W2_iff.mpr ⟨hperm', (isW2_append_max_iff hperm').mp hw2⟩, ?_⟩
      rw [leg_append_max hperm'] at hleg; omega
    · intro π' hπ'
      have hlen : π'.length = n := by simpa using (mem_W2_iff.mp (Finset.mem_filter.mp hπ').1).1.length_eq
      rw [tailExt_append_max hlen]
  -- Sum over S_start = ∑ j ∈ range ℓ, B n j (g - 1) * cat (ℓ - j)
  have hStart : ∑ π ∈ S_start, fert (tailExt π ℓ) =
      ∑ j ∈ Finset.range ℓ, B n j (g - 1) * cat (ℓ - j) := by
    have hbij : ∑ π ∈ S_start, fert (tailExt π ℓ) =
        ∑ M ∈ (W2 n).filter (fun M => leg M = g - 1),
          ∑ j ∈ Finset.range ℓ, fert (tailExt M j) * cat (ℓ - j) := by
      symm
      refine Finset.sum_bij (fun M _ => n :: M) ?_ ?_ ?_ ?_
      · intro M hM
        simp only [S_start, S, Finset.mem_filter] at hM ⊢
        obtain ⟨hpermM, hw2M⟩ := mem_W2_iff.mp hM.1
        have hperm : (n :: M).Perm (List.range (n + 1)) := by
          rw [List.range_succ]
          exact (hpermM.cons n).trans (List.perm_append_singleton n (List.range n)).symm
        refine ⟨⟨mem_W2_iff.mpr ⟨hperm, (isW2_cons_max_iff hpermM).mpr hw2M⟩, ?_⟩, rfl⟩
        rw [leg_cons_max hpermM, hM.2]; omega
      · intro a₁ _ a₂ _ h; exact (List.cons.inj h).2
      · intro π hπ
        simp only [S_start, S, Finset.mem_filter] at hπ
        obtain ⟨⟨hW2, hleg⟩, hhead⟩ := hπ
        obtain ⟨hperm, hw2⟩ := mem_W2_iff.mp hW2
        cases π with
        | nil => simp at hhead
        | cons x M =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst x
          have hpermM : M.Perm (List.range n) := by
            have h1 : (List.range (n + 1)).Perm (n :: List.range n) := by
              rw [List.range_succ]; exact List.perm_append_singleton n (List.range n)
            exact (List.perm_cons n).mp (hperm.trans h1)
          refine ⟨M, ?_, rfl⟩
          simp only [Finset.mem_filter]
          refine ⟨mem_W2_iff.mpr ⟨hpermM, (isW2_cons_max_iff hpermM).mp hw2⟩, ?_⟩
          rw [leg_cons_max hpermM] at hleg; omega
      · intro M hM
        have hpermM := (mem_W2_iff.mp (Finset.mem_filter.mp hM).1).1
        exact (fert_tailExt_cons_max hn hpermM ℓ).symm
    rw [hbij, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul]; rfl
  -- Sum over S_mid = ∑ j, ∑ i, ∑ a, ∑ b, if b+1 <= g <= a+b then B i j a * B (n-i) (ℓ-j) b else 0
  have hMid : ∑ π ∈ S_mid, fert (tailExt π ℓ) =
      ∑ j ∈ Finset.range ℓ,
        ∑ i ∈ Finset.Icc 1 (n - 1),
          ∑ a ∈ Finset.range (i + 2),
            ∑ b ∈ Finset.range (n - i + 2),
              if b + 1 ≤ g ∧ g ≤ a + b then B i j a * B (n - i) (ℓ - j) b else 0 := by
    let PSet := (Finset.Icc 1 (n - 1)).sigma (fun i =>
      (W2 i).sigma (fun M₀ =>
        (W2 (n - i)).sigma (fun L₀ =>
          (legalSet M₀).filter (fun r_idx =>
            leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card = g))))
    have hbij : ∑ π ∈ S_mid, fert (tailExt π ℓ) =
        ∑ p ∈ PSet, ∑ j ∈ Finset.range ℓ, fert (tailExt p.2.1 j) * fert (tailExt p.2.2.1 (ℓ - j)) := by
      symm
      refine Finset.sum_bij (fun p _ => combine n p.1 p.2.2.2 p.2.1 p.2.2.1) ?_ ?_ ?_ ?_
      · intro ⟨i, M₀, L₀, r_idx⟩ hp
        simp only [PSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
        obtain ⟨⟨hi1, hin1⟩, hM0, hL0, hr_leg, hg_eq⟩ := hp
        have hin : i < n := by omega
        obtain ⟨hM_perm, hM_w2⟩ := mem_W2_iff.mp hM0
        obtain ⟨hL_perm, hL_w2⟩ := mem_W2_iff.mp hL0
        have hlenM0 : M₀.length = i := by simpa using hM_perm.length_eq
        simp only [legalSet, Finset.mem_filter, Finset.mem_range, hlenM0] at hr_leg
        have hr : r_idx ≤ i := by omega
        simp only [S_mid, S, Finset.mem_filter]
        have hcomb_perm := combine_perm hi1 hin hr hM_perm hL_perm
        have hcomb_w2 := combine_isW2 hi1 hin hr hM_perm hL_perm hM_w2 hL_w2 hr_leg.2
        have hcomb_leg := combine_leg hi1 hin hr hM_perm hL_perm
        refine ⟨⟨mem_W2_iff.mpr ⟨hcomb_perm, hcomb_w2⟩, by rw [hcomb_leg]; exact hg_eq⟩, ?_, ?_⟩
        · -- head? ≠ some n
          have hLne : L₀.map (fL n i r_idx) ≠ [] := by
            intro h; have := congrArg List.length h
            have hl : L₀.length = n - i := by simpa using hL_perm.length_eq
            simp [hl] at this; omega
          cases hL : L₀.map (fL n i r_idx) with
          | nil => exact False.elim (hLne hL)
          | cons x xs =>
            unfold combine; rw [hL]
            simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
            have hx : x ∈ L₀.map (fL n i r_idx) := by rw [hL]; simp
            obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
            have := List.mem_range.mp (hL_perm.subset hx₀)
            simp only [fL]; split_ifs <;> omega
        · -- getLast? ≠ some n
          have hMne : M₀.map (fM n i r_idx) ≠ [] := by
            intro h; have := congrArg List.length h
            simp [hlenM0] at this; omega
          obtain ⟨M', y, hMy⟩ := exists_concat_of_ne_nil hMne
          unfold combine; rw [hMy]
          have hA : L₀.map (fL n i r_idx) ++ n :: (M' ++ [y]) =
              (L₀.map (fL n i r_idx) ++ n :: M') ++ [y] := by simp
          rw [hA, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
          simp only [ne_eq, Option.some.injEq]
          have hy : y ∈ M₀.map (fM n i r_idx) := by rw [hMy]; simp
          obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
          have := List.mem_range.mp (hM_perm.subset hy₀)
          simp only [fM]; split_ifs <;> omega
      · intro ⟨i₁, M₁, L₁, r₁⟩ hp₁ ⟨i₂, M₂, L₂, r₂⟩ hp₂ heq
        simp only [PSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp₁ hp₂
        have hM₁ := (mem_W2_iff.mp hp₁.2.1).1
        have hL₁ := (mem_W2_iff.mp hp₁.2.2.1).1
        have hM₂ := (mem_W2_iff.mp hp₂.2.1).1
        have hL₂ := (mem_W2_iff.mp hp₂.2.2.1).1
        have hr₁ : r₁ ≤ i₁ := by
          have := (Finset.mem_filter.mp hp₁.2.2.2.1).1
          rw [Finset.mem_range, show M₁.length = i₁ by simpa using hM₁.length_eq] at this; omega
        have hr₂ : r₂ ≤ i₂ := by
          have := (Finset.mem_filter.mp hp₂.2.2.2.1).1
          rw [Finset.mem_range, show M₂.length = i₂ by simpa using hM₂.length_eq] at this; omega
        obtain ⟨hi, hr, hM, hL⟩ := combine_inj hp₁.1.1 (by omega) hr₁ hM₁ hL₁ hp₂.1.1 (by omega) hr₂ hM₂ hL₂ heq
        subst hi; subst hr; subst hM; subst hL; rfl
      · intro π hπ
        simp only [S_mid, S, Finset.mem_filter] at hπ
        obtain ⟨⟨hW2, hleg⟩, hhead, hlast⟩ := hπ
        obtain ⟨i, r_idx, M₀, L₀, hi1, hin, hr, hM0, hL0, hr_leg, hcomb⟩ := combine_surj hW2 hhead hlast
        have hM_perm := (mem_W2_iff.mp hM0).1
        have hL_perm := (mem_W2_iff.mp hL0).1
        have hlenM0 : M₀.length = i := by simpa using hM_perm.length_eq
        refine ⟨⟨i, M₀, L₀, r_idx⟩, ?_, hcomb⟩
        simp only [PSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        refine ⟨⟨hi1, by omega⟩, hM0, hL0, ?_, ?_⟩
        · simp only [legalSet, Finset.mem_filter, Finset.mem_range, hlenM0]
          exact ⟨by omega, hr_leg⟩
        · rw [← combine_leg hi1 hin hr hM_perm hL_perm, hcomb]; exact hleg
      · intro ⟨i, M₀, L₀, r_idx⟩ hp
        simp only [PSet, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp
        have hM_perm := (mem_W2_iff.mp hp.2.1).1
        have hL_perm := (mem_W2_iff.mp hp.2.2.1).1
        have hr : r_idx ≤ i := by
          have := (Finset.mem_filter.mp hp.2.2.2.1).1
          rw [Finset.mem_range, show M₀.length = i by simpa using hM_perm.length_eq] at this; omega
        exact (fert_tailExt_combine hp.1.1 (by omega) hr hM_perm hL_perm ℓ).symm
    rw [hbij]
    -- Expand sigma sum on PSet!
    simp only [PSet, Finset.sum_sigma]
    -- Swap ∑ j to the outside!
    have hinner : ∀ i ∈ Finset.Icc 1 (n - 1),
        (∑ M₀ ∈ W2 i, ∑ L₀ ∈ W2 (n - i),
          ∑ _r ∈ (legalSet M₀).filter (fun r_idx =>
            leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card = g),
            ∑ j ∈ Finset.range ℓ, fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))) =
        ∑ j ∈ Finset.range ℓ,
          ∑ a ∈ Finset.range (i + 2),
            ∑ b ∈ Finset.range (n - i + 2),
              if b + 1 ≤ g ∧ g ≤ a + b then B i j a * B (n - i) (ℓ - j) b else 0 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin1 : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
      have hni1 : 1 ≤ n - i := by omega
      have hconst : ∀ M₀ ∈ W2 i, ∀ L₀ ∈ W2 (n - i),
          (∑ _r ∈ (legalSet M₀).filter (fun r_idx =>
              leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card = g),
            ∑ j ∈ Finset.range ℓ, fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))) =
          ∑ j ∈ Finset.range ℓ,
            if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
              fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))
            else 0 := by
        intro M₀ _ L₀ _
        rw [Finset.sum_const, smul_eq_mul, card_filter_aboveCount (legalSet M₀) (leg L₀) g]
        have haddc : leg L₀ + (legalSet M₀).card = leg M₀ + leg L₀ := by unfold leg; omega
        rw [haddc]
        split_ifs <;> simp
      have h1 : (∑ M₀ ∈ W2 i, ∑ L₀ ∈ W2 (n - i),
          ∑ _r ∈ (legalSet M₀).filter (fun r_idx =>
            leg L₀ + ((legalSet M₀).filter (fun y => r_idx ≤ y)).card = g),
            ∑ j ∈ Finset.range ℓ, fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))) =
          ∑ j ∈ Finset.range ℓ,
            ∑ M₀ ∈ W2 i, ∑ L₀ ∈ W2 (n - i),
              if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
                fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))
              else 0 := by
        trans (∑ M₀ ∈ W2 i, ∑ L₀ ∈ W2 (n - i), ∑ j ∈ Finset.range ℓ,
            if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
              fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))
            else 0)
        · refine Finset.sum_congr rfl (fun M₀ hM₀ => Finset.sum_congr rfl (fun L₀ hL₀ => hconst M₀ hM₀ L₀ hL₀))
        · trans (∑ M₀ ∈ W2 i, ∑ j ∈ Finset.range ℓ, ∑ L₀ ∈ W2 (n - i),
              if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
                fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j))
              else 0)
          · refine Finset.sum_congr rfl (fun M₀ _ => Finset.sum_comm)
          · exact Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      -- Fiberwise group M0 by leg M0 in range (i+2), L0 by leg L0 in range (n-i+2)!
      rw [← Finset.sum_fiberwise_of_maps_to (g := leg) (t := Finset.range (i + 2))
        (fun M₀ hM₀ => Finset.mem_range.mpr (by have := (leg_bounds (mem_W2_iff.mp hM₀).1 hi1).2; omega))]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hswapL : ∑ M₀ ∈ (W2 i).filter (fun M₀ => leg M₀ = a),
          ∑ L₀ ∈ W2 (n - i),
            (if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
              fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j)) else 0) =
          ∑ b ∈ Finset.range (n - i + 2),
            if b + 1 ≤ g ∧ g ≤ a + b then B i j a * B (n - i) (ℓ - j) b else 0 := by
        have hstep1 : ∀ M₀ ∈ (W2 i).filter (fun M₀ => leg M₀ = a),
            (∑ L₀ ∈ W2 (n - i),
              if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
                fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j)) else 0) =
            ∑ b ∈ Finset.range (n - i + 2),
              if b + 1 ≤ g ∧ g ≤ a + b then fert (tailExt M₀ j) * B (n - i) (ℓ - j) b else 0 := by
          intro M₀ hM₀
          have haM : leg M₀ = a := (Finset.mem_filter.mp hM₀).2
          rw [← Finset.sum_fiberwise_of_maps_to (g := leg) (t := Finset.range (n - i + 2))
            (fun L₀ hL₀ => Finset.mem_range.mpr (by have := (leg_bounds (mem_W2_iff.mp hL₀).1 hni1).2; omega))]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hcongr : ∑ L₀ ∈ (W2 (n - i)).filter (fun L₀ => leg L₀ = b),
              (if leg L₀ + 1 ≤ g ∧ g ≤ leg M₀ + leg L₀ then
                fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j)) else 0) =
              ∑ L₀ ∈ (W2 (n - i)).filter (fun L₀ => leg L₀ = b),
                if b + 1 ≤ g ∧ g ≤ a + b then
                  fert (tailExt M₀ j) * fert (tailExt L₀ (ℓ - j)) else 0 := by
            refine Finset.sum_congr rfl (fun L₀ hL₀ => ?_)
            rw [haM, (Finset.mem_filter.mp hL₀).2]
          rw [hcongr]
          split_ifs
          · rw [← Finset.mul_sum]; rfl
          · simp
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs
        · rw [← Finset.sum_mul]; rfl
        · simp
      exact hswapL
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  -- Combine S_end + S_start + S_mid!
  change ∑ π ∈ S, fert (tailExt π ℓ) = _
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, hEnd, hStart, hMid]
  rw [add_assoc, ← Finset.sum_add_distrib]

/-! ### Module 5b: Pure-Bool GF(2) DP Engine and Correctness Proof -/

private def b2n (b : Bool) : ℕ := if b then 1 else 0
private def n2b (n : ℕ) : Bool := decide (n % 2 = 1)

private lemma n2b_zero : n2b 0 = false := rfl
private lemma n2b_one : n2b 1 = true := rfl

private lemma n2b_add (a b : ℕ) : n2b (a + b) = xor (n2b a) (n2b b) := by
  unfold n2b
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb]

private lemma n2b_mul (a b : ℕ) : n2b (a * b) = (n2b a && n2b b) := by
  unfold n2b
  have ha : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
  have hb : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.mul_mod, ha, hb]

private lemma n2b_b2n (b : Bool) : n2b (b2n b) = b := by
  cases b <;> rfl

private lemma b2n_n2b (n : ℕ) : b2n (n2b n) = n % 2 := by
  unfold b2n n2b
  have h := Nat.mod_two_eq_zero_or_one n
  rcases h with h | h <;> simp [h]

private lemma n2b_mod2 (n : ℕ) : n2b (n % 2) = n2b n := by
  unfold n2b; simp

private lemma n2b_sum_congr {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, n2b (f x) = n2b (g x)) :
    n2b (∑ x ∈ s, f x) = n2b (∑ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, n2b_add, n2b_add]
    rw [h a (Finset.mem_insert_self a s), ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]

private lemma foldl_xor_range (k : ℕ) (f : ℕ → Bool) (init : Bool) :
    (List.range k).foldl (fun acc i => xor acc (f i)) init =
      xor init (n2b (∑ i ∈ Finset.range k, b2n (f i))) := by
  induction k with
  | zero => simp [n2b_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, n2b_add, n2b_b2n, Bool.xor_assoc]

/-- Catalan numbers mod 2 for k <= 17. -/
private def catMod2List : List ℕ :=
  [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

private def catMod2 (k : ℕ) : Bool :=
  k == 0 || k == 1 || k == 3 || k == 7 || k == 15

private lemma cat_succ_mod2 (n : ℕ) :
    cat (n + 1) % 2 = (∑ k ∈ Finset.range (n + 1), (cat k % 2) * (cat (n - k) % 2)) % 2 := by
  rw [cat_succ, Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun k => (cat k % 2) * (cat (n - k) % 2))]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => Nat.mul_mod _ _ 2)

private lemma cat_mod2_list_check :
    ∀ m ∈ Finset.range 17,
      (∑ j ∈ Finset.range (m + 1), catMod2List.getD j 0 * catMod2List.getD (m - j) 0) % 2 =
        catMod2List.getD (m + 1) 0 := by
  decide

private lemma cat_mod2_eq_list : ∀ k : ℕ, k ≤ 17 → cat k % 2 = catMod2List.getD k 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => simp [cat, catMod2List]
    | succ m =>
      rw [cat_succ_mod2]
      have hcongr : ∑ j ∈ Finset.range (m + 1), (cat j % 2) * (cat (m - j) % 2) =
          ∑ j ∈ Finset.range (m + 1), catMod2List.getD j 0 * catMod2List.getD (m - j) 0 := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        rw [ih j (by omega) (by omega), ih (m - j) (by omega) (by omega)]
      rw [hcongr]
      exact cat_mod2_list_check m (Finset.mem_range.mpr (by omega))

private lemma cat_mod2_check_bool :
    ∀ k ∈ Finset.range 18, decide (catMod2List.getD k 0 = 1) = catMod2 k := by
  decide

private lemma n2b_cat_eq {k : ℕ} (hk : k ≤ 17) : n2b (cat k) = catMod2 k := by
  unfold n2b
  rw [cat_mod2_eq_list k hk]
  exact cat_mod2_check_bool k (Finset.mem_range.mpr (by omega))

/-- Pure-Bool vector operations for GF(2) polynomials over g. -/
private def vecBit (v : List Bool) (g : ℕ) : Bool := v.getD g false

private lemma vecBit_nil (g : ℕ) : vecBit [] g = false := rfl

private lemma vecBit_cons_zero (b : Bool) (v : List Bool) : vecBit (b :: v) 0 = b := rfl

private lemma vecBit_cons_succ (b : Bool) (v : List Bool) (g : ℕ) :
    vecBit (b :: v) (g + 1) = vecBit v g := rfl

private lemma vecBit_eq_false_of_ge {v : List Bool} {g : ℕ} (hg : v.length ≤ g) :
    vecBit v g = false := by
  unfold vecBit
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hg]

private def xorVec : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: xorVec xs ys

private lemma vecBit_xorVec : ∀ (u v : List Bool) (g : ℕ),
    vecBit (xorVec u v) g = xor (vecBit u g) (vecBit v g) := by
  intro u
  induction u with
  | nil => intro v g; simp [xorVec, vecBit_nil]
  | cons x xs ih =>
    intro v g
    cases v with
    | nil => simp [xorVec, vecBit_nil]
    | cons y ys =>
      cases g with
      | zero => rfl
      | succ g => exact ih ys g

private def trimVec : List Bool → List Bool
  | [] => []
  | b :: bs =>
      match trimVec bs with
      | [] => if b then [true] else []
      | t => b :: t

private lemma vecBit_trimVec : ∀ (v : List Bool) (g : ℕ), vecBit (trimVec v) g = vecBit v g := by
  intro v
  induction v with
  | nil => intro g; rfl
  | cons b bs ih =>
    intro g
    simp only [trimVec]
    cases ht : trimVec bs with
    | nil =>
      have hbs : ∀ k, vecBit bs k = false := fun k => by
        rw [← ih k, ht]; rfl
      cases b
      · cases g with
        | zero => rfl
        | succ g => simp [vecBit_nil, vecBit_cons_succ, hbs]
      · cases g with
        | zero => rfl
        | succ g => simp [vecBit_cons_succ, vecBit_nil, hbs]
    | cons c cs =>
      cases g with
      | zero => rfl
      | succ g =>
        simp only [vecBit_cons_succ]
        rw [← ht, ih g]

private def shift1 : List Bool → List Bool
  | [] => []
  | xs => false :: xs

private lemma vecBit_shift1 (v : List Bool) (g : ℕ) :
    vecBit (shift1 v) g = if g = 0 then false else vecBit v (g - 1) := by
  cases v with
  | nil => cases g <;> rfl
  | cons x xs =>
    cases g with
    | zero => rfl
    | succ g => rfl

private def suffixXorAux : List Bool → List Bool
  | [] => []
  | b :: bs =>
      let rest := suffixXorAux bs
      xor b (rest.headD false) :: rest

private lemma vecBit_suffixXorAux : ∀ (v : List Bool) (d : ℕ),
    vecBit (suffixXorAux v) d = n2b (∑ a ∈ Finset.Ico d v.length, b2n (vecBit v a)) := by
  intro v
  induction v with
  | nil => intro d; simp [suffixXorAux, vecBit_nil, n2b_zero]
  | cons b bs ih =>
    intro d
    cases d with
    | zero =>
      simp only [suffixXorAux, vecBit_cons_zero]
      have hhead : (suffixXorAux bs).headD false = vecBit (suffixXorAux bs) 0 := by
        cases suffixXorAux bs <;> rfl
      rw [hhead, ih 0]
      have hsum : ∑ a ∈ Finset.Ico 0 (b :: bs).length, b2n (vecBit (b :: bs) a) =
          b2n b + ∑ a ∈ Finset.Ico 0 bs.length, b2n (vecBit bs a) := by
        simp only [List.length_cons, Nat.Ico_zero_eq_range, Finset.sum_range_succ']
        rw [add_comm]
        rfl
      rw [hsum, n2b_add, n2b_b2n]
    | succ d =>
      simp only [suffixXorAux, vecBit_cons_succ, ih d]
      congr 1
      simp only [List.length_cons]
      have hsum : ∑ a ∈ Finset.Ico (d + 1) (bs.length + 1), b2n (vecBit (b :: bs) a) =
          ∑ a ∈ Finset.Ico d bs.length, b2n (vecBit bs a) := by
        symm
        refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
        · intro a₁ _ a₂ _ h; omega
        · intro a ha
          simp only [Finset.mem_Ico] at ha
          exact ⟨a - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro a _; rfl
      exact hsum.symm

private def suffixXor : List Bool → List Bool
  | [] => []
  | _ :: tail => false :: suffixXorAux tail

private lemma vecBit_suffixXor (v : List Bool) (d : ℕ) :
    vecBit (suffixXor v) d =
      if d = 0 then false else n2b (∑ a ∈ Finset.Ico d v.length, b2n (vecBit v a)) := by
  cases v with
  | nil =>
    cases d <;> simp [suffixXor, vecBit_nil, n2b_zero]
  | cons b tail =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [suffixXor, vecBit_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [vecBit_suffixXorAux]
      congr 1
      simp only [List.length_cons]
      refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro a ha
        simp only [Finset.mem_Ico] at ha
        exact ⟨a - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a _; rfl

private def clmulAux : List Bool → List Bool → List Bool
  | _, [] => []
  | sx, false :: ys => false :: clmulAux sx ys
  | sx, true :: ys => xorVec sx (false :: clmulAux sx ys)

private lemma vecBit_clmulAux (sx : List Bool) : ∀ (ys : List Bool) (g : ℕ),
    vecBit (clmulAux sx ys) g =
      n2b (∑ b ∈ Finset.range ys.length,
        if b ≤ g then b2n (vecBit ys b) * b2n (vecBit sx (g - b)) else 0) := by
  intro ys
  induction ys with
  | nil => intro g; simp [clmulAux, vecBit_nil, n2b_zero]
  | cons y ys ih =>
    intro g
    have hsplit : ∑ b ∈ Finset.range (y :: ys).length,
          (if b ≤ g then b2n (vecBit (y :: ys) b) * b2n (vecBit sx (g - b)) else 0) =
        b2n y * b2n (vecBit sx g) +
        ∑ b ∈ Finset.range ys.length,
          if b + 1 ≤ g then b2n (vecBit ys b) * b2n (vecBit sx (g - (b + 1))) else 0 := by
      simp only [List.length_cons, Finset.sum_range_succ', Nat.zero_le, ↓reduceIte,
        Nat.sub_zero, vecBit_cons_zero, vecBit_cons_succ, add_comm]
    rw [hsplit, n2b_add, n2b_mul, n2b_b2n, n2b_b2n]
    cases y with
    | false =>
      simp only [clmulAux, Bool.false_and, Bool.false_xor]
      cases g with
      | zero => simp [vecBit_cons_zero, n2b_zero]
      | succ g =>
        simp only [vecBit_cons_succ, ih g]
        congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have h1 : b + 1 ≤ g + 1 ↔ b ≤ g := by omega
        simp only [h1, Nat.succ_sub_succ_eq_sub]
    | true =>
      simp only [clmulAux, Bool.true_and, vecBit_xorVec]
      congr 1
      cases g with
      | zero => simp [vecBit_cons_zero, n2b_zero]
      | succ g =>
        simp only [vecBit_cons_succ, ih g]
        congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have h1 : b + 1 ≤ g + 1 ↔ b ≤ g := by omega
        simp only [h1, Nat.succ_sub_succ_eq_sub]

private lemma vecBit_clmul_suffixXor {u v : List Bool} {K_a K_b : ℕ} {F G : ℕ → ℕ}
    (hu : ∀ a, vecBit u a = n2b (F a))
    (hv : ∀ b, vecBit v b = n2b (G b))
    (hu_bd : ∀ a, K_a ≤ a → F a = 0)
    (hv_bd : ∀ b, K_b ≤ b → G b = 0)
    (g : ℕ) :
    vecBit (clmulAux (suffixXor u) v) g =
      n2b (∑ a ∈ Finset.range K_a, ∑ b ∈ Finset.range K_b,
        if b + 1 ≤ g ∧ g ≤ a + b then F a * G b else 0) := by
  rw [vecBit_clmulAux]
  -- Extend range v.length to max v.length K_b, then shrink to K_b!
  have hv_zero : ∀ b, K_b ≤ b → vecBit v b = false := fun b hb => by rw [hv b, hu_bd |> fun _ => hv_bd b hb, n2b_zero]
  have hu_zero : ∀ a, K_a ≤ a → vecBit u a = false := fun a ha => by rw [hu a, hu_bd a ha, n2b_zero]
  have hsum_v : ∀ (f : ℕ → ℕ), (∀ b, vecBit v b = false → f b = 0) →
      ∑ b ∈ Finset.range v.length, f b = ∑ b ∈ Finset.range K_b, f b := by
    intro f hf
    have h1 : ∑ b ∈ Finset.range v.length, f b = ∑ b ∈ Finset.range (max v.length K_b), f b := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) (fun b _ hb => ?_)
      rw [Finset.mem_range] at hb
      exact hf b (vecBit_eq_false_of_ge (by omega))
    have h2 : ∑ b ∈ Finset.range K_b, f b = ∑ b ∈ Finset.range (max v.length K_b), f b := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun b _ hb => ?_)
      rw [Finset.mem_range] at hb
      exact hf b (hv_zero b (by omega))
    rw [h1, h2]
  rw [hsum_v (fun b => if b ≤ g then b2n (vecBit v b) * b2n (vecBit (suffixXor u) (g - b)) else 0)
      (fun b hb => by simp [hb, b2n])]
  -- Now swap RHS sum to ∑ b ∈ range K_b, ∑ a ∈ range K_a!
  rw [Finset.sum_comm]
  refine n2b_sum_congr (Finset.range K_b) _ _ (fun b _ => ?_)
  by_cases hbg : b + 1 ≤ g
  · have hble : b ≤ g := by omega
    have hgb_ne : g - b ≠ 0 := by omega
    simp only [hble, ↓reduceIte, vecBit_suffixXor, hgb_ne, n2b_mul, n2b_b2n]
    -- Show ∑ a ∈ Ico (g - b) u.length, b2n (vecBit u a) = ∑ a ∈ range K_a, if g - b <= a then b2n (vecBit u a) else 0
    have hIco : ∑ a ∈ Finset.Ico (g - b) u.length, b2n (vecBit u a) =
        ∑ a ∈ Finset.range K_a, if g - b ≤ a then b2n (vecBit u a) else 0 := by
      let M := max u.length K_a
      have h1 : ∑ a ∈ Finset.Ico (g - b) u.length, b2n (vecBit u a) =
          ∑ a ∈ Finset.range M, if g - b ≤ a then b2n (vecBit u a) else 0 := by
        rw [← Finset.sum_filter]
        have hsub : Finset.Ico (g - b) u.length ⊆ (Finset.range M).filter (fun a => g - b ≤ a) := by
          intro a ha
          simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at ha ⊢
          exact ⟨by omega, ha.1⟩
        refine Finset.sum_subset hsub (fun a ha hnot => ?_)
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        simp [vecBit_eq_false_of_ge (hnot ha.2), b2n]
      have h2 : ∑ a ∈ Finset.range K_a, (if g - b ≤ a then b2n (vecBit u a) else 0) =
          ∑ a ∈ Finset.range M, (if g - b ≤ a then b2n (vecBit u a) else 0) := by
        refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun a _ ha => ?_)
        rw [Finset.mem_range] at ha
        simp [hu_zero a (by omega), b2n]
      rw [h1, h2]
    rw [hIco]
    -- Now match LHS = n2b (G b) && n2b (∑ a, if g - b <= a then b2n (n2b (F a)) else 0)
    -- with RHS = n2b (∑ a ∈ range K_a, if b + 1 <= g ∧ g <= a + b then F a * G b else 0)!
    have hR : ∑ a ∈ Finset.range K_a, (if b + 1 ≤ g ∧ g ≤ a + b then F a * G b else 0) =
        G b * ∑ a ∈ Finset.range K_a, if g - b ≤ a then F a else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hc : (b + 1 ≤ g ∧ g ≤ a + b) ↔ g - b ≤ a := by omega
      simp only [hc]
      split_ifs <;> ring
    rw [hR, n2b_mul, hv b]
    congr 1
    refine n2b_sum_congr (Finset.range K_a) _ _ (fun a _ => ?_)
    split_ifs
    · rw [n2b_b2n, hu a]
    · rfl
  · -- b + 1 > g: both sides are false!
    have hR0 : ∑ a ∈ Finset.range K_a, (if b + 1 ≤ g ∧ g ≤ a + b then F a * G b else 0) = 0 := by
      refine Finset.sum_eq_zero (fun a _ => by simp [hbg])
    rw [hR0, n2b_zero]
    by_cases hble : b ≤ g
    · have hgb0 : g - b = 0 := by omega
      simp [hble, hgb0, vecBit_suffixXor, b2n, n2b_zero]
    · simp [hble, n2b_zero]

private def parityVec (xs : List Bool) : Bool := xs.foldl xor false

private lemma parityVec_eq_n2b_sum : ∀ (xs : List Bool) (M : ℕ), xs.length ≤ M →
    parityVec xs = n2b (∑ g ∈ Finset.range M, b2n (vecBit xs g)) := by
  intro xs
  have hfold : ∀ (init : Bool), xs.foldl xor init = xor init (n2b (∑ g ∈ Finset.range xs.length, b2n (vecBit xs g))) := by
    induction xs with
    | nil => intro init; simp [n2b_zero]
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, ih (xor init x), Finset.sum_range_succ',
        vecBit_cons_zero, vecBit_cons_succ, n2b_add, n2b_b2n]
      cases init <;> cases x <;> cases n2b (∑ k ∈ Finset.range xs.length, b2n (vecBit xs k)) <;> rfl
  intro M hM
  unfold parityVec
  rw [hfold false, Bool.false_xor]
  congr 1
  refine Finset.sum_subset (Finset.range_mono hM) (fun g _ hg => ?_)
  rw [Finset.mem_range] at hg
  rw [vecBit_eq_false_of_ge (by omega)]
  rfl

/-- Bottom-up GF(2) DP table builder (0-indexed j in range l). -/
private def getEntry (tbl : List (List (List Bool))) (n l : ℕ) : List Bool :=
  (tbl.getD (n - 1) []).getD l []

private def computeCell (tbl : List (List (List Bool))) (n l : ℕ) : List Bool :=
  let base := shift1 (getEntry tbl n (l + 1))
  let res := (List.range l).foldl (fun acc j =>
    let acc1 := if catMod2 (l - j) then xorVec acc (shift1 (getEntry tbl n j)) else acc
    (List.range (n - 1)).foldl (fun acc2 i0 =>
      let i := i0 + 1
      let aVec := getEntry tbl i j
      let bVec := getEntry tbl (n - i) (l - j)
      if aVec.isEmpty || bVec.isEmpty then acc2
      else xorVec acc2 (clmulAux (suffixXor aVec) bVec)
    ) acc1
  ) base
  trimVec res

private def nextRow (N : ℕ) (tbl : List (List (List Bool))) (n : ℕ) : List (List Bool) :=
  let maxL := N - (n + 1)
  (List.range (maxL + 1)).map (fun l => computeCell tbl n l)

private def row1 (N : ℕ) : List (List Bool) :=
  (List.range N).map (fun l => if catMod2 (l + 1) then [false, false, true] else [])

private def buildTableStep : ℕ → ℕ → List (List (List Bool))
  | N, 0 => [row1 N]
  | N, k + 1 =>
      let prev := buildTableStep N k
      prev ++ [nextRow N prev (k + 1)]

private def w3Mod2 (tbl : List (List (List Bool))) (n : ℕ) : Bool :=
  parityVec (getEntry tbl n 0)

private lemma vecBit_foldl_xorVec {α : Type*} (L : List α) (f : α → List Bool) (init : List Bool) (g : ℕ) :
    vecBit (L.foldl (fun acc x => xorVec acc (f x)) init) g =
      L.foldl (fun acc x => xor acc (vecBit (f x) g)) (vecBit init g) := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldl_cons, ih, vecBit_xorVec]

private lemma B_eq_zero_of_gt {n ℓ g : ℕ} (hn : 1 ≤ n) (hg : n + 2 ≤ g) : B n ℓ g = 0 := by
  unfold B
  refine Finset.sum_eq_zero (fun π hπ => ?_)
  have h1 := Finset.mem_filter.mp hπ
  have h2 := (leg_bounds (mem_W2_iff.mp h1.1).1 hn).2
  omega

private lemma buildTableStep_spec :
    ∀ k : ℕ, k ≤ 16 →
      (buildTableStep 17 k).length = k + 1 ∧
      (∀ n ℓ g, 1 ≤ n → n ≤ k + 1 → n + ℓ ≤ 17 →
        vecBit (getEntry (buildTableStep 17 k) n ℓ) g = n2b (B n ℓ g)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, ?_⟩
    intro n ℓ g hn1 hnle hnl
    have hn : n = 1 := by omega
    subst hn
    have hℓ : ℓ < 17 := by omega
    have hget : getEntry (buildTableStep 17 0) 1 ℓ =
        if catMod2 (ℓ + 1) then [false, false, true] else [] := by
      unfold getEntry buildTableStep row1
      simp only [Nat.sub_self, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hℓ]
      rfl
    rw [hget, B_one]
    split_ifs with hc hg hg
    · subst hg; simp [vecBit, n2b_cat_eq (by omega : ℓ + 1 ≤ 17), hc]
    · cases g with
      | zero => simp [vecBit, n2b_zero]
      | succ g =>
        cases g with
        | zero => simp [vecBit, n2b_zero]
        | succ g =>
          cases g with
          | zero => exact False.elim (hg rfl)
          | succ g => simp [vecBit, n2b_zero]
    · subst hg
      have hcat := n2b_cat_eq (by omega : ℓ + 1 ≤ 17)
      simp [vecBit_nil, hcat, hc]
    · simp [vecBit_nil, n2b_zero]
  | succ k ih =>
    intro hk16
    obtain ⟨hlen_prev, hprev⟩ := ih (by omega)
    set prev := buildTableStep 17 k
    have hstep : buildTableStep 17 (k + 1) = prev ++ [nextRow 17 prev (k + 1)] := rfl
    have hlen_curr : (buildTableStep 17 (k + 1)).length = k + 2 := by
      rw [hstep, List.length_append, hlen_prev]; simp
    refine ⟨hlen_curr, ?_⟩
    intro n ℓ g hn1 hnle hnl
    by_cases hnk : n ≤ k + 1
    · have hget_eq : getEntry (buildTableStep 17 (k + 1)) n ℓ = getEntry prev n ℓ := by
        unfold getEntry
        rw [hstep]
        have hlt : n - 1 < prev.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget_eq]
      exact hprev n ℓ g hn1 hnk hnl
    · have hn_eq : n = k + 2 := by omega
      subst hn_eq
      set np := k + 1
      have hnp1 : 1 ≤ np := by omega
      have hℓ_le : ℓ < 17 - (np + 1) + 1 := by omega
      have hget_new : getEntry (buildTableStep 17 (k + 1)) (np + 1) ℓ = computeCell prev np ℓ := by
        unfold getEntry
        rw [hstep]
        have hidx : np + 1 - 1 = prev.length := by omega
        simp only [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        unfold nextRow
        rw [List.getElem?_map, List.getElem?_range hℓ_le]
        rfl
      rw [hget_new]
      -- Compute vecBit (computeCell prev np ℓ) g!
      have hcell_bit : vecBit (computeCell prev np ℓ) g =
          xor (vecBit (shift1 (getEntry prev np (ℓ + 1))) g)
            (n2b (∑ j ∈ Finset.range ℓ,
              b2n (xor (if catMod2 (ℓ - j) then vecBit (shift1 (getEntry prev np j)) g else false)
                (n2b (∑ i0 ∈ Finset.range (np - 1),
                  b2n (let i := i0 + 1
                       let aVec := getEntry prev i j
                       let bVec := getEntry prev (np - i) (ℓ - j)
                       if aVec.isEmpty || bVec.isEmpty then false
                       else vecBit (clmulAux (suffixXor aVec) bVec) g)))))) := by
        unfold computeCell
        rw [vecBit_trimVec]
        -- Rewrite outer foldl over j using vecBit_foldl_xorVec-style induction!
        let stepJ : ℕ → List Bool := fun j =>
          let t1 := if catMod2 (ℓ - j) then shift1 (getEntry prev np j) else []
          (List.range (np - 1)).foldl (fun acc2 i0 =>
            let i := i0 + 1
            let aVec := getEntry prev i j
            let bVec := getEntry prev (np - i) (ℓ - j)
            if aVec.isEmpty || bVec.isEmpty then acc2
            else xorVec acc2 (clmulAux (suffixXor aVec) bVec)) t1
        have hinner_bit : ∀ (L : List ℕ) (init : List Bool) (j : ℕ),
            vecBit (L.foldl (fun acc2 i0 =>
              let i := i0 + 1
              let aVec := getEntry prev i j
              let bVec := getEntry prev (np - i) (ℓ - j)
              if aVec.isEmpty || bVec.isEmpty then acc2
              else xorVec acc2 (clmulAux (suffixXor aVec) bVec)) init) g =
            L.foldl (fun acc2 i0 =>
              xor acc2 (let i := i0 + 1
                        let aVec := getEntry prev i j
                        let bVec := getEntry prev (np - i) (ℓ - j)
                        if aVec.isEmpty || bVec.isEmpty then false
                        else vecBit (clmulAux (suffixXor aVec) bVec) g)) (vecBit init g) := by
          intro L
          induction L with
          | nil => intro init j; rfl
          | cons a L ihL =>
            intro init j
            simp only [List.foldl_cons]
            split_ifs with h
            · simp only [Bool.xor_false]; exact ihL init j
            · rw [ihL _ j, vecBit_xorVec]
        have houter_bit : ∀ (L : List ℕ) (init : List Bool),
            vecBit (L.foldl (fun acc j =>
              let acc1 := if catMod2 (ℓ - j) then xorVec acc (shift1 (getEntry prev np j)) else acc
              (List.range (np - 1)).foldl (fun acc2 i0 =>
                let i := i0 + 1
                let aVec := getEntry prev i j
                let bVec := getEntry prev (np - i) (ℓ - j)
                if aVec.isEmpty || bVec.isEmpty then acc2
                else xorVec acc2 (clmulAux (suffixXor aVec) bVec)) acc1) init) g =
            L.foldl (fun acc j =>
              xor acc (xor (if catMod2 (ℓ - j) then vecBit (shift1 (getEntry prev np j)) g else false)
                (n2b (∑ i0 ∈ Finset.range (np - 1),
                  b2n (let i := i0 + 1
                       let aVec := getEntry prev i j
                       let bVec := getEntry prev (np - i) (ℓ - j)
                       if aVec.isEmpty || bVec.isEmpty then false
                       else vecBit (clmulAux (suffixXor aVec) bVec) g))))) (vecBit init g) := by
          intro L
          induction L with
          | nil => intro init; rfl
          | cons j L ihL =>
            intro init
            simp only [List.foldl_cons]
            rw [ihL]
            congr 1
            rw [hinner_bit, foldl_xor_range]
            by_cases hc : catMod2 (ℓ - j) = true
            · simp only [hc, ↓reduceIte, vecBit_xorVec, Bool.xor_assoc]
            · have hcf : catMod2 (ℓ - j) = false := Bool.eq_false_iff.mpr hc
              simp [hcf]
        rw [houter_bit, foldl_xor_range]
      rw [hcell_bit]
      -- Now evaluate each piece using IH hprev!
      have hmid_piece : ∀ j ∈ Finset.range ℓ, ∀ i0 ∈ Finset.range (np - 1),
          (let i := i0 + 1
           let aVec := getEntry prev i j
           let bVec := getEntry prev (np - i) (ℓ - j)
           if aVec.isEmpty || bVec.isEmpty then false
           else vecBit (clmulAux (suffixXor aVec) bVec) g) =
          n2b (∑ a ∈ Finset.range ((i0 + 1) + 2), ∑ b ∈ Finset.range (np - (i0 + 1) + 2),
            if b + 1 ≤ g ∧ g ≤ a + b then B (i0 + 1) j a * B (np - (i0 + 1)) (ℓ - j) b else 0) := by
        intro j hj i0 hi0
        have hjℓ : j < ℓ := Finset.mem_range.mp hj
        have hi0lt : i0 < np - 1 := Finset.mem_range.mp hi0
        set i := i0 + 1
        have hi1 : 1 ≤ i := by omega
        have hinp : i ≤ np - 1 := by omega
        have hni1 : 1 ≤ np - i := by omega
        have hA : ∀ a, vecBit (getEntry prev i j) a = n2b (B i j a) :=
          fun a => hprev i j a hi1 (by omega) (by omega)
        have hB : ∀ b, vecBit (getEntry prev (np - i) (ℓ - j)) b = n2b (B (np - i) (ℓ - j) b) :=
          fun b => hprev (np - i) (ℓ - j) b hni1 (by omega) (by omega)
        have hcl := vecBit_clmul_suffixXor hA hB
          (fun a ha => B_eq_zero_of_gt hi1 ha)
          (fun b hb => B_eq_zero_of_gt hni1 hb) g
        dsimp only
        split_ifs with hemp
        · rw [Bool.or_eq_true] at hemp
          symm
          rw [← hcl]
          rcases hemp with hae | hbe
          · have hnil : getEntry prev i j = [] := List.isEmpty_iff.mp hae
            rw [hnil]
            simp [suffixXor, vecBit_clmulAux, vecBit_nil, b2n, n2b_zero]
          · have hnil : getEntry prev (np - i) (ℓ - j) = [] := List.isEmpty_iff.mp hbe
            rw [hnil]
            simp [clmulAux, vecBit_nil]
        · exact hcl
      cases g with
      | zero =>
        rw [B_zero_g (by omega), n2b_zero, vecBit_shift1]
        simp only [↓reduceIte, Bool.false_xor]
        have hzero : ∑ j ∈ Finset.range ℓ,
            b2n (xor (if catMod2 (ℓ - j) then vecBit (shift1 (getEntry prev np j)) 0 else false)
              (n2b (∑ i0 ∈ Finset.range (np - 1),
                b2n (let i := i0 + 1
                     let aVec := getEntry prev i j
                     let bVec := getEntry prev (np - i) (ℓ - j)
                     if aVec.isEmpty || bVec.isEmpty then false
                     else vecBit (clmulAux (suffixXor aVec) bVec) 0)))) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have h1 : (if catMod2 (ℓ - j) then vecBit (shift1 (getEntry prev np j)) 0 else false) = false := by
            split_ifs <;> simp [vecBit_shift1]
          have h2 : ∑ i0 ∈ Finset.range (np - 1),
              b2n (let i := i0 + 1
                   let aVec := getEntry prev i j
                   let bVec := getEntry prev (np - i) (ℓ - j)
                   if aVec.isEmpty || bVec.isEmpty then false
                   else vecBit (clmulAux (suffixXor aVec) bVec) 0) = 0 := by
            refine Finset.sum_eq_zero (fun i0 hi0 => ?_)
            rw [hmid_piece j hj i0 hi0]
            have h0 : ∑ a ∈ Finset.range (i0 + 1 + 2), ∑ b ∈ Finset.range (np - (i0 + 1) + 2),
                (if b + 1 ≤ 0 ∧ 0 ≤ a + b then B (i0 + 1) j a * B (np - (i0 + 1)) (ℓ - j) b else 0) = 0 := by
              refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp))
            rw [h0, n2b_zero]; rfl
          rw [h1, h2, n2b_zero]; rfl
        rw [hzero, n2b_zero]
      | succ g' =>
        set g := g' + 1
        rw [B_succ hnp1 (by omega : 1 ≤ g), n2b_add]
        congr 1
        · rw [vecBit_shift1]
          simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact hprev np (ℓ + 1) g' hnp1 (by omega) (by omega)
        · refine n2b_sum_congr (Finset.range ℓ) _ _ (fun j hj => ?_)
          have hjℓ : j < ℓ := Finset.mem_range.mp hj
          rw [n2b_b2n, n2b_add]
          congr 1
          · rw [n2b_mul, n2b_cat_eq (by omega : ℓ - j ≤ 17), vecBit_shift1]
            simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [hprev np j g' hnp1 (by omega) (by omega)]
            cases catMod2 (ℓ - j) <;> simp
          · -- Match ∑ i0 ∈ range (np - 1) with ∑ i ∈ Icc 1 (np - 1)!
            have hIcc : ∑ i ∈ Finset.Icc 1 (np - 1),
                ∑ a ∈ Finset.range (i + 2), ∑ b ∈ Finset.range (np - i + 2),
                  (if b + 1 ≤ g ∧ g ≤ a + b then B i j a * B (np - i) (ℓ - j) b else 0) =
                ∑ i0 ∈ Finset.range (np - 1),
                  ∑ a ∈ Finset.range (i0 + 1 + 2), ∑ b ∈ Finset.range (np - (i0 + 1) + 2),
                    (if b + 1 ≤ g ∧ g ≤ a + b then B (i0 + 1) j a * B (np - (i0 + 1)) (ℓ - j) b else 0) := by
              symm
              refine Finset.sum_bij (fun i0 _ => i0 + 1) ?_ ?_ ?_ ?_
              · intro i0 hi0; rw [Finset.mem_range] at hi0; rw [Finset.mem_Icc]; omega
              · intro a _ b _ h; omega
              · intro i hi; rw [Finset.mem_Icc] at hi
                exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro i0 _; rfl
            rw [hIcc]
            refine n2b_sum_congr (Finset.range (np - 1)) _ _ (fun i0 hi0 => ?_)
            rw [n2b_b2n, hmid_piece j hj i0 hi0]

private lemma w3Mod2_eq_n2b_A134664 {n : ℕ} (hn1 : 1 ≤ n) (hn17 : n ≤ 17)
    (hlen : (getEntry (buildTableStep 17 16) n 0).length ≤ n + 2) :
    w3Mod2 (buildTableStep 17 16) n = n2b (A134664 n) := by
  unfold w3Mod2
  rw [parityVec_eq_n2b_sum _ (n + 2) hlen, A134664_eq_sum_B hn1]
  refine n2b_sum_congr (Finset.range (n + 2)) _ _ (fun g _ => ?_)
  rw [n2b_b2n]
  exact (buildTableStep_spec 16 le_rfl).2 n 0 g hn1 hn17 (by omega)

/-! ### Module 6: Step-by-Step Pure-Kernel Evaluation for n = 1..17 and Proof of H2 -/

private def r1 : List (List Bool) := [[false, false, true], [], [false, false, true], [], [], [], [false, false, true], [], [], [], [], [], [], [], [false, false, true], [], []]
private def r2 : List (List Bool) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def r3 : List (List Bool) := [[], [], [false, false, false, true, true], [], [false, false, false, true, true], [], [false, false, false, true, true], [], [], [], [], [], [false, false, false, true, true], [], [false, false, false, true, true]]
private def r4 : List (List Bool) := [[], [false, false, false, false, true, true], [], [], [], [false, false, false, false, true, true], [], [], [], [], [], [], [], [false, false, false, false, true, true]]
private def r5 : List (List Bool) := [[false, false, false, false, false, true, true], [], [false, false, false, false, true, true], [], [false, false, false, false, false, false, true], [], [false, false, false, false, false, true], [], [], [], [false, false, false, false, true], [], [false, false, false, false, false, false, true]]
private def r6 : List (List Bool) := [[], [], [], [], [], [], [], [], [], [], [], []]
private def r7 : List (List Bool) := [[], [], [false, false, false, false, false, true, false, true, true], [], [false, false, false, false, false, true], [], [false, false, false, true, true, true, false, true, true], [], [false, false, false, true, true, false, false, true, true], [], [false, false, false, true, true]]
private def r8 : List (List Bool) := [[], [false, false, false, false, false, false, true, false, true, true], [], [false, false, false, false, false, false, false, false, true, true], [], [false, false, false, false, true, true, true], [], [], [], [false, false, false, false, true, true, false, false, true, true]]
private def r9 : List (List Bool) := [[false, false, false, false, false, false, false, true, false, true, true], [], [false, false, false, false, false, false, true, false, true, false, true], [], [false, false, false, true, true, false, false, true, true, true, true], [], [false, false, false, true, true, false, true, false, true, false, true], [], [false, false, false, false, false, false, true, false, true, false, true]]
private def r10 : List (List Bool) := [[], [], [], [false, false, false, true, false, false, true, true], [], [], [], []]
private def r11 : List (List Bool) := [[], [], [false, false, false, true, false, true, true, true, true], [], [false, false, false, true, false, true, false, true], [], [false, false, false, true, false, false, false, true]]
private def r12 : List (List Bool) := [[], [false, false, false, false, true, false, true, true, true, true], [], [], [], [false, false, false, true, false, true, false, false, true, true]]
private def r13 : List (List Bool) := [[false, false, false, false, false, true, false, true, true, true, true], [], [false, false, false, false, false, true, true, true, true, true], [], [false, false, false, true, false, true, true, false, true, true, false, false, false, true, true]]
private def r14 : List (List Bool) := [[], [false, false, false, false, false, false, true], [], [false, false, false, true, false, false, true, true, false, false, true, true]]
private def r15 : List (List Bool) := [[false, false, false, false, false, false, false, true], [], [false, false, false, true, false, false, false, true, true, false, true, false, false, false, false, true, true]]
private def r16 : List (List Bool) := [[], [false, false, false, false, true, false, false, true, true, true, false, true, false, false, false, false, true, true]]
private def r17 : List (List Bool) := [[false, false, false, false, false, true, false, false, true, true, true, false, true, false, false, false, false, true, true]]

private lemma h_t0 : buildTableStep 17 0 = [r1] := by decide
private lemma h_t1 : buildTableStep 17 1 = [r1, r2] := by
  show buildTableStep 17 0 ++ [nextRow 17 (buildTableStep 17 0) 1] = [r1, r2]
  rw [h_t0]; decide
private lemma h_t2 : buildTableStep 17 2 = [r1, r2, r3] := by
  show buildTableStep 17 1 ++ [nextRow 17 (buildTableStep 17 1) 2] = [r1, r2, r3]
  rw [h_t1]; decide
private lemma h_t3 : buildTableStep 17 3 = [r1, r2, r3, r4] := by
  show buildTableStep 17 2 ++ [nextRow 17 (buildTableStep 17 2) 3] = [r1, r2, r3, r4]
  rw [h_t2]; decide
private lemma h_t4 : buildTableStep 17 4 = [r1, r2, r3, r4, r5] := by
  show buildTableStep 17 3 ++ [nextRow 17 (buildTableStep 17 3) 4] = [r1, r2, r3, r4, r5]
  rw [h_t3]; decide
private lemma h_t5 : buildTableStep 17 5 = [r1, r2, r3, r4, r5, r6] := by
  show buildTableStep 17 4 ++ [nextRow 17 (buildTableStep 17 4) 5] = [r1, r2, r3, r4, r5, r6]
  rw [h_t4]; decide
private lemma h_t6 : buildTableStep 17 6 = [r1, r2, r3, r4, r5, r6, r7] := by
  show buildTableStep 17 5 ++ [nextRow 17 (buildTableStep 17 5) 6] = [r1, r2, r3, r4, r5, r6, r7]
  rw [h_t5]; decide
private lemma h_t7 : buildTableStep 17 7 = [r1, r2, r3, r4, r5, r6, r7, r8] := by
  show buildTableStep 17 6 ++ [nextRow 17 (buildTableStep 17 6) 7] = [r1, r2, r3, r4, r5, r6, r7, r8]
  rw [h_t6]; decide
private lemma h_t8 : buildTableStep 17 8 = [r1, r2, r3, r4, r5, r6, r7, r8, r9] := by
  show buildTableStep 17 7 ++ [nextRow 17 (buildTableStep 17 7) 8] = [r1, r2, r3, r4, r5, r6, r7, r8, r9]
  rw [h_t7]; decide
private lemma h_t9 : buildTableStep 17 9 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] := by
  show buildTableStep 17 8 ++ [nextRow 17 (buildTableStep 17 8) 9] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
  rw [h_t8]; decide
private lemma h_t10 : buildTableStep 17 10 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11] := by
  show buildTableStep 17 9 ++ [nextRow 17 (buildTableStep 17 9) 10] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11]
  rw [h_t9]; decide
private lemma h_t11 : buildTableStep 17 11 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] := by
  show buildTableStep 17 10 ++ [nextRow 17 (buildTableStep 17 10) 11] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
  rw [h_t10]; decide
private lemma h_t12 : buildTableStep 17 12 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13] := by
  show buildTableStep 17 11 ++ [nextRow 17 (buildTableStep 17 11) 12] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]
  rw [h_t11]; decide
private lemma h_t13 : buildTableStep 17 13 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14] := by
  show buildTableStep 17 12 ++ [nextRow 17 (buildTableStep 17 12) 13] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  rw [h_t12]; decide
private lemma h_t14 : buildTableStep 17 14 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15] := by
  show buildTableStep 17 13 ++ [nextRow 17 (buildTableStep 17 13) 14] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
  rw [h_t13]; decide
private lemma h_t15 : buildTableStep 17 15 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16] := by
  show buildTableStep 17 14 ++ [nextRow 17 (buildTableStep 17 14) 15] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
  rw [h_t14]; decide
private lemma h_t16 : buildTableStep 17 16 = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17] := by
  show buildTableStep 17 15 ++ [nextRow 17 (buildTableStep 17 15) 16] = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
  rw [h_t15]; decide

private lemma odd_A134664_1 : A134664 1 % 2 = 1 := by
  have h := cert_stack_sort_small.1
  omega

private lemma odd_A134664_9 : A134664 9 % 2 = 1 := by
  have hlen : (getEntry (buildTableStep 17 16) 9 0).length ≤ 11 := by rw [h_t16]; decide
  have hw := w3Mod2_eq_n2b_A134664 (n := 9) (by omega) (by omega) hlen
  have hval : w3Mod2 (buildTableStep 17 16) 9 = true := by rw [h_t16]; decide
  rw [hval] at hw
  exact of_decide_eq_true hw.symm

private lemma odd_A134664_13 : A134664 13 % 2 = 1 := by
  have hlen : (getEntry (buildTableStep 17 16) 13 0).length ≤ 15 := by rw [h_t16]; decide
  have hw := w3Mod2_eq_n2b_A134664 (n := 13) (by omega) (by omega) hlen
  have hval : w3Mod2 (buildTableStep 17 16) 13 = true := by rw [h_t16]; decide
  rw [hval] at hw
  exact of_decide_eq_true hw.symm

private lemma odd_A134664_15 : A134664 15 % 2 = 1 := by
  have hlen : (getEntry (buildTableStep 17 16) 15 0).length ≤ 17 := by rw [h_t16]; decide
  have hw := w3Mod2_eq_n2b_A134664 (n := 15) (by omega) (by omega) hlen
  have hval : w3Mod2 (buildTableStep 17 16) 15 = true := by rw [h_t16]; decide
  rw [hval] at hw
  exact of_decide_eq_true hw.symm

private lemma odd_A134664_17 : A134664 17 % 2 = 1 := by
  have hlen : (getEntry (buildTableStep 17 16) 17 0).length ≤ 19 := by rw [h_t16]; decide
  have hw := w3Mod2_eq_n2b_A134664 (n := 17) (by omega) (by omega) hlen
  have hval : w3Mod2 (buildTableStep 17 16) 17 = true := by rw [h_t16]; decide
  rw [hval] at hw
  exact of_decide_eq_true hw.symm

private lemma A324918_ge_3 {n : ℕ} (hn : 13 ≤ n) : 3 ≤ A324918 n := by
  unfold A324918
  have hsub : ({1, 9, 13} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]
    rcases hk with rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => A134664 k % 2) hsub
  have hval : ∑ k ∈ ({1, 9, 13} : Finset ℕ), A134664 k % 2 = 3 := by
    simp [odd_A134664_1, odd_A134664_9, odd_A134664_13]
  omega

private lemma A324918_ge_5 {n : ℕ} (hn : 17 ≤ n) : 5 ≤ A324918 n := by
  unfold A324918
  have hsub : ({1, 9, 13, 15, 17} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun k => A134664 k % 2) hsub
  have hval : ∑ k ∈ ({1, 9, 13, 15, 17} : Finset ℕ), A134664 k % 2 = 5 := by
    simp [odd_A134664_1, odd_A134664_9, odd_A134664_13, odd_A134664_15, odd_A134664_17]
  omega

private lemma cert_a_16_31 : a 16 = 3 ∧ a 31 = 5 := by decide

theorem prove_H2 : H2 := by
  intro n hlo hhi
  by_cases h16 : n ≤ 16
  · calc a n ≤ a 16 := a_mono h16
      _ = 3 := cert_a_16_31.1
      _ ≤ A324918 n := A324918_ge_3 hlo
  · calc a n ≤ a 31 := a_mono (by omega)
      _ = 5 := cert_a_16_31.2
      _ ≤ A324918 n := A324918_ge_5 (by omega)

end OMA.H2Proof

theorem OMA.solution : OMA.R_oeis_a324965_R1.H2 :=
  OMA.H2Proof.prove_H2
