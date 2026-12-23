import OMAStatements.S_mo_357176

namespace OMA_mo_357176_Proof

open OMA.S_mo_357176 Classical

/-! ### 1. `A₅` group structure, enumeration (order 60), and perfection -/

private def mkPerm5 (a b c d e : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private def perm5Eq (f g : Fin 5 → Fin 5) : Bool :=
  f ⟨0, by omega⟩ == g ⟨0, by omega⟩ &&
  f ⟨1, by omega⟩ == g ⟨1, by omega⟩ &&
  f ⟨2, by omega⟩ == g ⟨2, by omega⟩ &&
  f ⟨3, by omega⟩ == g ⟨3, by omega⟩ &&
  f ⟨4, by omega⟩ == g ⟨4, by omega⟩

private lemma perm5Eq_iff (f g : Fin 5 → Fin 5) : perm5Eq f g = true ↔ f = g := by
  constructor
  · intro h
    funext i
    simp only [perm5Eq, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact h.1.1.1.1
    | 1 => exact h.1.1.1.2
    | 2 => exact h.1.1.2
    | 3 => exact h.1.2
    | 4 => exact h.2
  · rintro rfl
    simp [perm5Eq]

private instance : DecidableEq (Fin 5 → Fin 5) := fun f g =>
  if h : perm5Eq f g = true then isTrue ((perm5Eq_iff f g).mp h)
  else isFalse (fun heq => h ((perm5Eq_iff f g).mpr heq))

private def fin5List : List (Fin 5) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]

private def allA5Tuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  fin5List.flatMap fun a =>
    (fin5List.filter (· ≠ a)).flatMap fun b =>
      (fin5List.filter (fun x => x ≠ a ∧ x ≠ b)).flatMap fun c =>
        (fin5List.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c)).flatMap fun d =>
          (fin5List.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)).filterMap fun e =>
            if permSign5 (mkPerm5 a b c d e) == 288 then some (a, b, c, d, e) else none

private def a5List : List (Fin 5 → Fin 5) :=
  allA5Tuples.map fun (a, b, c, d, e) => mkPerm5 a b c d e

private lemma mem_fin5List (x : Fin 5) : x ∈ fin5List := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 => simp [fin5List]

private lemma a5List_length : a5List.length = 60 := by decide

private lemma a5List_nodup : a5List.Nodup := by decide

private lemma permSign5_ne_zero_inj (f : Fin 5 → Fin 5) (h : permSign5 f = 288) :
    ∀ i j : Fin 5, f i = f j → i = j := by
  intro i j hij
  apply Classical.byContradiction; intro hne
  have hzero : permSign5 f = 0 := by
    simp only [permSign5]
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, jv with
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 0, 4 | 4, 0
    | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 1, 4 | 4, 1
    | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 3, 4 | 4, 3 =>
      rw [hij]; simp
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hne
  omega

private def permInv5 (f : Fin 5 → Fin 5) : Fin 5 → Fin 5 := fun y =>
  match fin5List.find? (fun x => f x == y) with
  | some x => x
  | none => ⟨0, by omega⟩

private lemma mem_a5List_iff (g : Fin 5 → Fin 5) : g ∈ a5List ↔ IsA5 g := by
  constructor
  · intro hg
    have hall : a5List.all (fun f =>
        decide (permSign5 f = 288) &&
        perm5Eq (permComp (permInv5 f) f) permId &&
        perm5Eq (permComp f (permInv5 f)) permId) = true := by decide
    have h1 := List.all_eq_true.mp hall g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
    exact ⟨h1.1.1, permInv5 g, fun i => congrFun h1.1.2 i, fun i => congrFun h1.2 i⟩
  · rintro ⟨hsign, _⟩
    have hinj := permSign5_ne_zero_inj g hsign
    have hmk : mkPerm5 (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) (g ⟨2, by omega⟩)
        (g ⟨3, by omega⟩) (g ⟨4, by omega⟩) = g := by
      funext i
      rcases i with ⟨v, hv⟩
      match v with
      | 0 | 1 | 2 | 3 | 4 => rfl
    rw [← hmk]
    apply List.mem_map.mpr
    refine ⟨(g ⟨0, by omega⟩, g ⟨1, by omega⟩, g ⟨2, by omega⟩, g ⟨3, by omega⟩, g ⟨4, by omega⟩), ?_, rfl⟩
    simp only [allA5Tuples, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq, decide_eq_true_eq, beq_iff_eq]
    refine ⟨g ⟨0, by omega⟩, mem_fin5List _, g ⟨1, by omega⟩, ⟨mem_fin5List _, fun h => by
      have := hinj _ _ h; simp at this⟩,
      g ⟨2, by omega⟩, ⟨mem_fin5List _, ⟨fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this⟩⟩,
      g ⟨3, by omega⟩, ⟨mem_fin5List _, ⟨fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this⟩⟩,
      g ⟨4, by omega⟩, ⟨mem_fin5List _, ⟨fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this,
        fun h => by have := hinj _ _ h; simp at this⟩⟩,
      ?_, rfl⟩
    rw [hmk]
    exact hsign

private lemma isA5_permId : IsA5 permId :=
  ⟨by decide, permId, fun _ => rfl, fun _ => rfl⟩

-- Two generators of A₅: s1 = (0 1 2) and s2 = (0 1 2 3 4)
private def genA : Fin 5 → Fin 5 :=
  mkPerm5 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩

private def genB : Fin 5 → Fin 5 :=
  mkPerm5 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩

private lemma isA5_comp_genA (g : Fin 5 → Fin 5) (hg : g ∈ a5List) :
    permComp genA g ∈ a5List := by
  have hall : a5List.all (fun f => decide (permComp genA f ∈ a5List)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall g hg)

private lemma isA5_comp_genB (g : Fin 5 → Fin 5) (hg : g ∈ a5List) :
    permComp genB g ∈ a5List := by
  have hall : a5List.all (fun f => decide (permComp genB f ∈ a5List)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall g hg)

private def evalWord : List Bool → (Fin 5 → Fin 5)
  | [] => permId
  | false :: w => permComp genA (evalWord w)
  | true :: w => permComp genB (evalWord w)

private def genClosureStep (L : List (Fin 5 → Fin 5)) : List (Fin 5 → Fin 5) :=
  (L ++ L.map (permComp genA) ++ L.map (permComp genB)).eraseDups

private lemma evalWord_comp_mem (w : List Bool) (g : Fin 5 → Fin 5) (hg : g ∈ a5List) :
    permComp (evalWord w) g ∈ a5List := by
  induction w with
  | nil => exact hg
  | cons b w ih =>
      cases b
      · exact isA5_comp_genA _ ih
      · exact isA5_comp_genB _ ih

-- BFS words of length ≤ 8 for every element of a5List
private def findWordAux : Nat → List (List Bool × (Fin 5 → Fin 5)) → (Fin 5 → Fin 5) → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, frontier, target =>
      match frontier.find? (fun p => perm5Eq p.2 target) with
      | some (w, _) => some w
      | none =>
          let next := frontier.flatMap fun (w, f) =>
            [(false :: w, permComp genA f), (true :: w, permComp genB f)]
          findWordAux fuel next target

-- Even simpler: prove every f ∈ a5List is in a 60-element word list
private def wordsOfLen : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let prev := wordsOfLen n
      prev ++ prev.map (false :: ·) ++ prev.map (true :: ·)

private lemma isA5_comp (f g : Fin 5 → Fin 5) (hf : IsA5 f) (hg : IsA5 g) :
    IsA5 (permComp f g) := by
  rw [← mem_a5List_iff] at hf hg ⊢
  -- Every element of a5List is a product of at most 7 generators genA, genB?
  -- Wait: check directly with a tiny word table or 2-step closure!
  -- Actually, even simpler: prove closed under left multiplication by any f ∈ a5List
  -- using genClosureStep starting from [permId] (diameter of Cayley graph of A₅ is ≤ 6)!
  have hgen : ∀ x ∈ a5List, ∃ w : List Bool, evalWord w = x := by
    -- Build explicit word table by BFS of depth 6
    let step : List (List Bool × (Fin 5 → Fin 5)) → List (List Bool × (Fin 5 → Fin 5)) := fun acc =>
      let next := acc.flatMap fun (w, f) =>
        [(false :: w, permComp genA f), (true :: w, permComp genB f)]
      (acc ++ next).foldl (fun res p => if res.any (fun q => perm5Eq q.2 p.2) then res else p :: res) []
    let table := step (step (step (step (step (step (step (step [([], permId)])))))))
    set_option maxRecDepth 20000 in
    have hvalid : table.all (fun p => perm5Eq (evalWord p.1) p.2) = true := by decide
    set_option maxRecDepth 20000 in
    have hcover : a5List.all (fun x => table.any (fun p => perm5Eq p.2 x)) = true := by decide
    intro x hx
    have h1 := List.all_eq_true.mp hcover x hx
    rw [List.any_eq_true] at h1
    rcases h1 with ⟨p, hp, hpeq⟩
    have h2 := List.all_eq_true.mp hvalid p hp
    exact ⟨p.1, ((perm5Eq_iff _ _).mp h2).trans ((perm5Eq_iff _ _).mp hpeq)⟩
  rcases hgen f hf with ⟨w, rfl⟩
  exact evalWord_comp_mem w g hg

private lemma isA5_inv (f : Fin 5 → Fin 5) (hf : IsA5 f) :
    ∃ g, IsA5 g ∧ (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) := by
  rw [← mem_a5List_iff] at hf
  have hall : a5List.all (fun x =>
      decide (permInv5 x ∈ a5List) &&
      perm5Eq (permComp (permInv5 x) x) permId &&
      perm5Eq (permComp x (permInv5 x)) permId) = true := by decide
  have h1 := List.all_eq_true.mp hall f hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
  exact ⟨permInv5 f, (mem_a5List_iff _).mp h1.1.1,
    fun i => congrFun h1.1.2 i, fun i => congrFun h1.2 i⟩

private lemma isA5_perfect :
    ∀ (M : Type) (z : M) (addM : M → M → M)
      (hassoc : ∀ a b c, addM (addM a b) c = addM a (addM b c))
      (hcomm : ∀ a b, addM a b = addM b a)
      (hz : ∀ a, addM z a = a)
      (hinv : ∀ a, ∃ b, addM a b = z)
      (φ : (Fin 5 → Fin 5) → M),
      (∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = addM (φ x) (φ y)) →
      ∀ g, IsA5 g → φ g = z := by
  intro M z addM hassoc hcomm hz hinv φ hφ g hg
  -- First show φ permId = z
  have hφ_id : φ permId = z := by
    have h1 : φ permId = addM (φ permId) (φ permId) := hφ permId permId isA5_permId isA5_permId
    rcases hinv (φ permId) with ⟨b, hb⟩
    have h2 : addM (φ permId) b = addM (addM (φ permId) (φ permId)) b := congrArg (addM · b) h1
    rw [hassoc, hb, hcomm (φ permId) z, hz] at h2
    exact h2.symm
  -- Show φ (x ∘ y ∘ x⁻¹ ∘ y⁻¹) = z for all x, y ∈ A₅
  have hcomm_triv : ∀ x y, IsA5 x → IsA5 y →
      φ (permComp x (permComp y (permComp (permInv5 x) (permInv5 y)))) = z := by
    intro x y hx hy
    have hxi : IsA5 (permInv5 x) ∧ permComp x (permInv5 x) = permId := by
      have hall : a5List.all (fun a =>
          decide (permInv5 a ∈ a5List) && perm5Eq (permComp a (permInv5 a)) permId) = true := by decide
      have h1 := List.all_eq_true.mp hall x ((mem_a5List_iff _).mpr hx)
      simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
      exact ⟨(mem_a5List_iff _).mp h1.1, h1.2⟩
    have hyi : IsA5 (permInv5 y) ∧ permComp y (permInv5 y) = permId := by
      have hall : a5List.all (fun a =>
          decide (permInv5 a ∈ a5List) && perm5Eq (permComp a (permInv5 a)) permId) = true := by decide
      have h1 := List.all_eq_true.mp hall y ((mem_a5List_iff _).mpr hy)
      simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
      exact ⟨(mem_a5List_iff _).mp h1.1, h1.2⟩
    have hxxi : addM (φ x) (φ (permInv5 x)) = z := by
      rw [← hφ x (permInv5 x) hx hxi.1, hxi.2, hφ_id]
    have hyyi : addM (φ y) (φ (permInv5 y)) = z := by
      rw [← hφ y (permInv5 y) hy hyi.1, hyi.2, hφ_id]
    rw [hφ x _ hx (isA5_comp _ _ hy (isA5_comp _ _ hxi.1 hyi.1)),
        hφ y _ hy (isA5_comp _ _ hxi.1 hyi.1),
        hφ _ _ hxi.1 hyi.1]
    rw [← hassoc (φ x) (φ y), hcomm (φ x) (φ y), hassoc (φ y) (φ x),
        ← hassoc (φ x) (φ (permInv5 x)), hxxi, hz, hyyi]
  -- Every element of a5List is a commutator [x, y] of elements of a5List (Ore's theorem for A₅)
  have hcomm_cover : a5List.all (fun a =>
      a5List.any (fun x => a5List.any (fun y =>
        perm5Eq (permComp x (permComp y (permComp (permInv5 x) (permInv5 y)))) a))) = true := by
    decide
  have h1 := List.all_eq_true.mp hcomm_cover g ((mem_a5List_iff _).mpr hg)
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨x, hx, h2⟩
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨y, hy, heq⟩
  rw [← (perm5Eq_iff _ _).mp heq]
  exact hcomm_triv x y ((mem_a5List_iff _).mp hx) ((mem_a5List_iff _).mp hy)

private theorem part1 :
    (IsA5 permId ∧
      (∀ f g, IsA5 f → IsA5 g → IsA5 (permComp f g)) ∧
      (∀ f, IsA5 f → ∃ g, IsA5 g ∧ (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i)) ∧
      (∃ L : List (Fin 5 → Fin 5), L.length = 60 ∧ L.Nodup ∧ ∀ g, g ∈ L ↔ IsA5 g)) ∧
    (∀ (M : Type) (z : M) (addM : M → M → M)
      (hassoc : ∀ a b c, addM (addM a b) c = addM a (addM b c))
      (hcomm : ∀ a b, addM a b = addM b a)
      (hz : ∀ a, addM z a = a)
      (hinv : ∀ a, ∃ b, addM a b = z)
      (φ : (Fin 5 → Fin 5) → M),
      (∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = addM (φ x) (φ y)) →
      ∀ g, IsA5 g → φ g = z) :=
  ⟨⟨isA5_permId, isA5_comp, isA5_inv, ⟨a5List, a5List_length, a5List_nodup, mem_a5List_iff⟩⟩,
   isA5_perfect⟩

/-! ### 2. Simplicial sets `classifyingA5`, `circleSSet`, `loopMap`, and `[S¹, BA₅] ≅ Conj(A₅)` -/

private lemma isSSet_classifyingA5 : IsSSet classifyingA5 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private lemma findFirstGe_eq_of_ge {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k j : Nat)
    (hj : j ≤ m) (hge : k ≤ (f ⟨j, by omega⟩).val) :
    findFirstGe f k j = j := by
  unfold findFirstGe
  simp [hj, hge]

private lemma findFirstGe_eq_of_lt {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k j : Nat)
    (hj : j ≤ m) (hlt : (f ⟨j, by omega⟩).val < k) :
    findFirstGe f k j = findFirstGe f k (j + 1) := by
  rw [findFirstGe]
  have hnot : ¬ (k ≤ (f ⟨j, by omega⟩).val) := by omega
  simp [hj, hnot]

private lemma findFirstGe_eq_zero_of_all_lt {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k j : Nat)
    (h : ∀ t (ht : t ≤ m), j ≤ t → (f ⟨t, by omega⟩).val < k) :
    findFirstGe f k j = 0 := by
  by_cases hj : j ≤ m
  · rw [findFirstGe_eq_of_lt f k j hj (h j hj (Nat.le_refl j))]
    exact findFirstGe_eq_zero_of_all_lt f k (j + 1) (fun t ht hjt => h t ht (by omega))
  · unfold findFirstGe
    simp [hj]
termination_by m + 1 - j

private lemma findFirstGe_eq_of_jump {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k r j : Nat)
    (hjr : j ≤ r) (hr : r ≤ m)
    (hlt : ∀ t (ht : t < r), j ≤ t → (f ⟨t, by omega⟩).val < k)
    (hge : k ≤ (f ⟨r, by omega⟩).val) :
    findFirstGe f k j = r := by
  by_cases heq : j = r
  · subst heq
    exact findFirstGe_eq_of_ge f k j hr hge
  · have hlt' : j < r := by omega
    rw [findFirstGe_eq_of_lt f k j (by omega) (hlt j hlt' (Nat.le_refl j))]
    exact findFirstGe_eq_of_jump f k r (j + 1) (by omega) hr
      (fun t ht hjt => hlt t ht (by omega)) hge
termination_by r - j

private lemma findFirstGe_lt {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) (k j : Nat) :
    findFirstGe f k j < m + 1 := by
  by_cases hj : j ≤ m
  · by_cases hge : k ≤ (f ⟨j, by omega⟩).val
    · rw [findFirstGe_eq_of_ge f k j hj hge]; omega
    · rw [findFirstGe_eq_of_lt f k j hj (by omega)]
      exact findFirstGe_lt f k (j + 1)
  · unfold findFirstGe; simp [hj]
termination_by m + 1 - j

private lemma circleMap_eq_zero_of_all_lt {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1))
    (h : ∀ j : Fin (m + 1), (α.toFun j).val < k.val) :
    circleMap α k = ⟨0, Nat.zero_lt_succ m⟩ := by
  unfold circleMap
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have h0 : findFirstGe α.toFun k.val 0 = 0 :=
      findFirstGe_eq_zero_of_all_lt α.toFun k.val 0 (fun t ht _ => h ⟨t, by omega⟩)
    simp [h0]

private lemma circleMap_eq_zero_of_zero_ge {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1))
    (h : k.val ≤ (α.toFun ⟨0, Nat.zero_lt_succ m⟩).val) :
    circleMap α k = ⟨0, Nat.zero_lt_succ m⟩ := by
  unfold circleMap
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have h0 : findFirstGe α.toFun k.val 0 = 0 :=
      findFirstGe_eq_of_ge α.toFun k.val 0 (Nat.zero_le m) h
    simp [h0]

private lemma circleMap_eq_of_jump {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1))
    (r : Fin (m + 1)) (hk : k.val ≠ 0)
    (hlt : ∀ j : Fin (m + 1), j.val < r.val → (α.toFun j).val < k.val)
    (hge : k.val ≤ (α.toFun r).val) :
    circleMap α k = r := by
  unfold circleMap
  simp only [hk, ↓reduceIte]
  have hr : findFirstGe α.toFun k.val 0 = r.val :=
    findFirstGe_eq_of_jump α.toFun k.val r.val 0 (Nat.zero_le r.val) (by omega)
      (fun t ht _ => hlt ⟨t, by omega⟩ ht) hge
  ext
  simp [hr, r.2]

private lemma circleMap_spec {m n : Nat} (α : SimplexHom m n) (k : Fin (n + 1)) :
    (circleMap α k = ⟨0, Nat.zero_lt_succ m⟩ ∧
      (k.val = 0 ∨ (∀ j : Fin (m + 1), (α.toFun j).val < k.val) ∨
        (∀ j : Fin (m + 1), k.val ≤ (α.toFun j).val))) ∨
    (k.val ≠ 0 ∧ (circleMap α k).val ≠ 0 ∧
      ∀ j : Fin (m + 1), j.val < (circleMap α k).val ↔ (α.toFun j).val < k.val) := by
  by_cases hk : k.val = 0
  · left
    exact ⟨by simp [circleMap, hk], Or.inl hk⟩
  · by_cases h0 : k.val ≤ (α.toFun ⟨0, Nat.zero_lt_succ m⟩).val
    · left
      refine ⟨circleMap_eq_zero_of_zero_ge α k h0, Or.inr (Or.inr fun j => ?_)⟩
      exact Nat.le_trans h0 (α.mono ⟨0, Nat.zero_lt_succ m⟩ j (Nat.zero_le _))
    · by_cases hall : ∀ j : Fin (m + 1), (α.toFun j).val < k.val
      · left
        exact ⟨circleMap_eq_zero_of_all_lt α k hall, Or.inr (Or.inl hall)⟩
      · right
        -- findFirstGe α.toFun k.val 0 is the unique jump point
        have hspec : ∀ d j (hd : m - j = d) (hj : j ≤ m),
            (∃ t : Fin (m + 1), j ≤ t.val ∧ k.val ≤ (α.toFun t).val) →
            let r := findFirstGe α.toFun k.val j
            j ≤ r ∧ ∃ hr : r ≤ m, k.val ≤ (α.toFun ⟨r, Nat.lt_succ_of_le hr⟩).val ∧
              ∀ t : Fin (m + 1), j ≤ t.val → t.val < r → (α.toFun t).val < k.val := by
          intro d
          induction d with
          | zero =>
              intro j hd hj hex
              have hjm : j = m := by omega
              rcases hex with ⟨t, ht1, ht2⟩
              have htj : t = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [htj] at ht2
              rw [findFirstGe_eq_of_ge α.toFun k.val j hj ht2]
              exact ⟨Nat.le_refl j, hj, ht2, fun t' ht1' ht2' => by omega⟩
          | succ d ih =>
              intro j hd hj hex
              by_cases hge : k.val ≤ (α.toFun ⟨j, by omega⟩).val
              · rw [findFirstGe_eq_of_ge α.toFun k.val j hj hge]
                exact ⟨Nat.le_refl j, hj, hge, fun t ht1 ht2 => by omega⟩
              · rw [findFirstGe_eq_of_lt α.toFun k.val j hj (by omega)]
                have hex' : ∃ t : Fin (m + 1), j + 1 ≤ t.val ∧ k.val ≤ (α.toFun t).val := by
                  rcases hex with ⟨t, ht1, ht2⟩
                  have hne : t.val ≠ j := fun h => hge (by
                    have : t = ⟨j, by omega⟩ := Fin.ext h
                    rw [← this]; exact ht2)
                  exact ⟨t, by omega, ht2⟩
                have hj1 : j + 1 ≤ m := by
                  rcases hex' with ⟨t, ht1, _⟩; omega
                rcases ih (j + 1) (by omega) hj1 hex' with ⟨hr1, hr2, hge', hlt'⟩
                refine ⟨by omega, hr2, hge', fun t ht1 ht2 => ?_⟩
                by_cases htj : t.val = j
                · have : t = ⟨j, by omega⟩ := Fin.ext htj
                  rw [this]; omega
                · exact hlt' t (by omega) ht2
        have hex0 : ∃ t : Fin (m + 1), 0 ≤ t.val ∧ k.val ≤ (α.toFun t).val :=
          Classical.byContradiction fun hnone =>
            hall fun j => Classical.byContradiction fun hge => hnone ⟨j, Nat.zero_le _, by omega⟩
        rcases hspec m 0 (Nat.sub_zero m) (Nat.zero_le m) hex0 with ⟨_, hrm, hge_r, hlt_r⟩
        have hcm : (circleMap α k).val = findFirstGe α.toFun k.val 0 := by
          unfold circleMap
          simp [hk, show findFirstGe α.toFun k.val 0 < m + 1 by omega]
        refine ⟨hk, ?_, ?_⟩
        · intro hz
          rw [hcm] at hz
          have h0' : (⟨findFirstGe α.toFun k.val 0, Nat.lt_succ_of_le hrm⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ :=
            Fin.ext hz
          rw [h0'] at hge_r
          exact h0 hge_r
        · intro j
          rw [hcm]
          constructor
          · intro hlt
            exact hlt_r j (Nat.zero_le _) hlt
          · intro hlt
            exact Classical.byContradiction fun hge => by
              have hle : findFirstGe α.toFun k.val 0 ≤ j.val := by omega
              have := Nat.le_trans hge_r (α.mono ⟨findFirstGe α.toFun k.val 0, Nat.lt_succ_of_le hrm⟩ j hle)
              omega

private lemma isSSet_circleSSet : IsSSet circleSSet := by
  constructor
  · intro n k
    change circleMap (idSimplexHom n) k = k
    by_cases hk : k.val = 0
    · ext; simp [circleMap, hk]
    · exact circleMap_eq_of_jump (idSimplexHom n) k k hk (fun _ h => h) (Nat.le_refl _)
  · intro l m n g f k
    change circleMap (compSimplexHom g f) k = circleMap f (circleMap g k)
    rcases circleMap_spec g k with ⟨hg0, hcases⟩ | ⟨hk, hgnz, hgspec⟩
    · rw [hg0]
      have hf0 : circleMap f ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ l⟩ := by
        simp [circleMap]
      rw [hf0]
      rcases hcases with hk0 | hall_lt | hall_ge
      · simp [circleMap, hk0]
      · exact circleMap_eq_zero_of_all_lt (compSimplexHom g f) k (fun j => hall_lt (f.toFun j))
      · exact circleMap_eq_zero_of_zero_ge (compSimplexHom g f) k (hall_ge (f.toFun ⟨0, Nat.zero_lt_succ l⟩))
    · rcases circleMap_spec f (circleMap g k) with ⟨hf0, hfcases⟩ | ⟨_, hfnz, hfspec⟩
      · rw [hf0]
        rcases hfcases with hgnz' | hall_lt | hall_ge
        · exact absurd hgnz' hgnz
        · exact circleMap_eq_zero_of_all_lt (compSimplexHom g f) k
            (fun j => (hgspec (f.toFun j)).mp (hall_lt j))
        · refine circleMap_eq_zero_of_zero_ge (compSimplexHom g f) k ?_
          have h1 := hall_ge 0
          exact Classical.byContradiction fun hlt => by
            dsimp [compSimplexHom] at hlt
            have := (hgspec (f.toFun 0)).mpr (by omega)
            omega
      · exact circleMap_eq_of_jump (compSimplexHom g f) k (circleMap f (circleMap g k)) hk
          (fun j hj => (hgspec (f.toFun j)).mp ((hfspec j).mp hj))
          (Classical.byContradiction fun hlt => by
            dsimp [compSimplexHom] at hlt
            have := (hfspec (circleMap f (circleMap g k))).mpr ((hgspec _).mpr (by omega))
            omega)

private lemma isSSetMap_loopMap (g ginv : Fin 5 → Fin 5) (hg : IsA5 g) (hginv : IsA5 ginv)
    (hl : ∀ i, ginv (g i) = i) (hr : ∀ i, g (ginv i) = i) :
    IsSSetMap (loopMap g ginv hg hginv hl hr) := by
  intro m n α k
  change loopMap g ginv hg hginv hl hr m (circleMap α k) =
    classifyingA5.map α (loopMap g ginv hg hginv hl hr n k)
  simp only [loopMap, classifyingA5]
  congr 1; funext i j
  rcases circleMap_spec α k with ⟨h0, hcases⟩ | ⟨hk, hnz, hiff⟩
  · rw [h0]
    rcases hcases with hk0 | hall_lt | hall_ge
    · simp only [hk0, ↓reduceIte]
    · have hi := hall_lt i
      have hj := hall_lt j
      simp [show ¬ (k.val ≤ (α.toFun j).val) by omega,
        show ¬ (k.val ≤ (α.toFun i).val) by omega]
    · have hi := hall_ge i
      have hj := hall_ge j
      simp [show ¬ ((α.toFun i).val < k.val) by omega,
        show ¬ ((α.toFun j).val < k.val) by omega]
  · simp only [hk, hnz, ↓reduceIte]
    by_cases hi : i.val < (circleMap α k).val <;> by_cases hj : j.val < (circleMap α k).val
    · have hi' := (hiff i).mp hi
      have hj' := (hiff j).mp hj
      simp [hi, hj, hi', hj', show ¬ ((circleMap α k).val ≤ i.val) by omega,
        show ¬ ((circleMap α k).val ≤ j.val) by omega,
        show ¬ (k.val ≤ (α.toFun i).val) by omega,
        show ¬ (k.val ≤ (α.toFun j).val) by omega]
    · have hi' := (hiff i).mp hi
      have hj' : k.val ≤ (α.toFun j).val :=
        Classical.byContradiction fun h => hj ((hiff j).mpr (by omega))
      simp [hi, hi', hj', show (circleMap α k).val ≤ j.val by omega]
    · have hi' : k.val ≤ (α.toFun i).val :=
        Classical.byContradiction fun h => hi ((hiff i).mpr (by omega))
      have hj' := (hiff j).mp hj
      simp [hi, hj, hi', hj', show (circleMap α k).val ≤ i.val by omega,
        show ¬ ((circleMap α k).val ≤ j.val) by omega,
        show ¬ (k.val ≤ (α.toFun j).val) by omega]
    · have hi' : k.val ≤ (α.toFun i).val :=
        Classical.byContradiction fun h => hi ((hiff i).mpr (by omega))
      have hj' : k.val ≤ (α.toFun j).val :=
        Classical.byContradiction fun h => hj ((hiff j).mpr (by omega))
      simp [hi, hj, hi', hj', show ¬ ((α.toFun i).val < k.val) by omega,
        show ¬ ((α.toFun j).val < k.val) by omega]

private lemma loopMap_homotopy_iff
    (g₁ g₁inv : Fin 5 → Fin 5) (hg₁ : IsA5 g₁) (hg₁inv : IsA5 g₁inv)
    (hl₁ : ∀ i, g₁inv (g₁ i) = i) (hr₁ : ∀ i, g₁ (g₁inv i) = i)
    (g₂ g₂inv : Fin 5 → Fin 5) (hg₂ : IsA5 g₂) (hg₂inv : IsA5 g₂inv)
    (hl₂ : ∀ i, g₂inv (g₂ i) = i) (hr₂ : ∀ i, g₂ (g₂inv i) = i) :
    SSetHomotopyRel (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)
      (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂) ↔
    ∃ h, IsA5 h ∧ permComp h g₂ = permComp g₁ h := by
  -- Extract the 1-simplex loop element of any map S¹ → BA₅
  let loopVal : SSetMapData circleSSet classifyingA5 → (Fin 5 → Fin 5) :=
    fun f => (f 1 ⟨1, by omega⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
  have hstep : ∀ f₁ f₂ : SSetMapData circleSSet classifyingA5,
      SSetHomotopic f₁ f₂ →
      ∃ h, IsA5 h ∧ permComp h (loopVal f₂) = permComp (loopVal f₁) h := by
    rintro f₁ f₂ ⟨H, hHmap, hH0, hH1⟩
    let id1 : delta1.obj 1 := idSimplexHom 1
    let h := (H 1 (⟨0, by omega⟩, id1)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨h, (H 1 (⟨0, by omega⟩, id1)).mem _ _, ?_⟩
    -- Two 2-simplices in S¹ × Δ¹:
    -- σ₁ = (k=2, τ=[0,0,1]) with faces: d₂ = (0, [0,0]), d₁ = (1, [0,1]), d₀ = (1, [0,1])?
    -- Actually: σ₁ = (k=1, τ=[0,1,1]):
    --   d₂(σ₁) = (1, [0,1])? Wait: faceHom 1 2 sends 0↦0, 1↦1; circleMap (faceHom 1 2) 1 = 1!
    --   And τ ∘ faceHom 1 2 = [0,1].
    --   d₁(σ₁) = (1, [0,1])? faceHom 1 1 sends 0↦0, 1↦2; circleMap (faceHom 1 1) 1 = 1, τ ∘ faceHom 1 1 = [0,1]!
    --   d₀(σ₁) = (0, [1,1]): faceHom 1 0 sends 0↦1, 1↦2; circleMap (faceHom 1 0) 1 = 0, τ ∘ faceHom 1 0 = [1,1]!
    -- Better:
    -- σ₁ = (k=1, τ=[0,0,1]):
    --   vertices 0,1,2:
    --   edge 0→1 (faceHom 1 2: 0↦0, 1↦1): circleMap = 1, τ = [0,0] = const 0 => f₁(1) = loopVal f₁!
    --   edge 1→2 (faceHom 1 0: 0↦1, 1↦2): circleMap = 0, τ = [0,1] = id1 => h!
    --   edge 0→2 (faceHom 1 1: 0↦0, 1↦2): circleMap = 1, τ = [0,1] = id1 => diag_elem!
    --   So cocycle(0,1) ∘ cocycle(1,2) = cocycle(0,2) gives: permComp (loopVal f₁) h = diag_elem!
    -- σ₂ = (k=2, τ=[0,1,1]):
    --   edge 0→1 (faceHom 1 2: 0↦0, 1↦1): circleMap = 0, τ = [0,1] = id1 => h!
    --   edge 1→2 (faceHom 1 0: 0↦1, 1↦2): circleMap = 1, τ = [1,1] = const 1 => f₂(1) = loopVal f₂!
    --   edge 0→2 (faceHom 1 1: 0↦0, 1↦2): circleMap = 1, τ = [0,1] = id1 => diag_elem!
    --   So cocycle(0,1) ∘ cocycle(1,2) = cocycle(0,2) gives: permComp h (loopVal f₂) = diag_elem!
    let τ1 : delta1.obj 2 :=
      { toFun := fun i => if i.val < 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        mono := fun a b hab => by
          by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2 <;> simp [ha, hb] <;> omega }
    let τ2 : delta1.obj 2 :=
      { toFun := fun i => if i.val < 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
        mono := fun a b hab => by
          by_cases ha : a.val < 1 <;> by_cases hb : b.val < 1 <;> simp [ha, hb] <;> omega }
    let s1 := H 2 (⟨1, by omega⟩, τ1)
    let s2 := H 2 (⟨2, by omega⟩, τ2)
    have hcm0 : ∀ (α : SimplexHom 1 2) (k : Fin 3),
        ((∀ j : Fin 2, (α.toFun j).val < k.val) ∨ (∀ j : Fin 2, k.val ≤ (α.toFun j).val)) →
        circleMap α k = ⟨0, by omega⟩ := by
      intro α k h; rcases circleMap_spec α k with ⟨h0, _⟩ | ⟨_, hnz, hiff⟩
      · exact h0
      · exfalso
        have h0lt := (hiff ⟨0, by omega⟩).mp (by dsimp; omega)
        have h1ge : k.val ≤ (α.toFun ⟨1, by omega⟩).val :=
          Classical.byContradiction fun hlt => by
            have := (hiff ⟨1, by omega⟩).mpr (by omega)
            have hlt2 := (circleMap α k).isLt
            dsimp at this; omega
        rcases h with h | h
        · have := h ⟨1, by omega⟩; omega
        · have := h ⟨0, by omega⟩; omega
    have hcm1 : ∀ (α : SimplexHom 1 2) (k : Fin 3),
        (α.toFun ⟨0, by omega⟩).val < k.val → k.val ≤ (α.toFun ⟨1, by omega⟩).val →
        circleMap α k = ⟨1, by omega⟩ := by
      intro α k h0 h1; rcases circleMap_spec α k with ⟨_, hk0 | hlt | hge⟩ | ⟨_, hnz, hiff⟩
      · omega
      · have := hlt ⟨1, by omega⟩; omega
      · have := hge ⟨0, by omega⟩; omega
      · apply Fin.ext
        have hlt1 := (hiff ⟨0, by omega⟩).mpr h0
        have hle1 : (circleMap α k).val ≤ 1 :=
          Classical.byContradiction fun hgt => by
            have := (hiff ⟨1, by omega⟩).mp (by dsimp; omega)
            omega
        dsimp at hlt1 ⊢; omega
    have hsExt : ∀ {f g : SimplexHom 1 1}, (∀ i : Fin 2, (f.toFun i).val = (g.toFun i).val) → f = g := by
      intro f g h; cases f; cases g; congr 1; funext i; exact Fin.ext (h i)
    have hs1_01 : s1.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = loopVal f₁ := by
      have hm := hHmap (faceHom 1 ⟨2, by omega⟩) (⟨1, by omega⟩, τ1)
      have harg' : (prodSSet circleSSet delta1).map (faceHom 1 ⟨2, by omega⟩) (⟨1, by omega⟩, τ1) =
          (⟨1, by omega⟩, delta1Const ⟨0, by omega⟩ 1) := by
        apply Prod.ext
        · exact hcm1 (faceHom 1 ⟨2, by omega⟩) ⟨1, by omega⟩ (by decide) (by decide)
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg'] at hm
      rw [hH0 1 ⟨1, by omega⟩] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hs1_12 : s1.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ = h := by
      have hm := hHmap (faceHom 1 ⟨0, by omega⟩) (⟨1, by omega⟩, τ1)
      have harg : (prodSSet circleSSet delta1).map (faceHom 1 ⟨0, by omega⟩) (⟨1, by omega⟩, τ1) =
          (⟨0, by omega⟩, id1) := by
        apply Prod.ext
        · exact hcm0 (faceHom 1 ⟨0, by omega⟩) ⟨1, by omega⟩
            (Or.inr fun j => by rcases j with ⟨v, hv⟩; match v with | 0 | 1 => simp [faceHom])
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hs1_02 : s1.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ =
        (H 1 (⟨1, by omega⟩, id1)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have hm := hHmap (faceHom 1 ⟨1, by omega⟩) (⟨1, by omega⟩, τ1)
      have harg : (prodSSet circleSSet delta1).map (faceHom 1 ⟨1, by omega⟩) (⟨1, by omega⟩, τ1) =
          (⟨1, by omega⟩, id1) := by
        apply Prod.ext
        · exact hcm1 (faceHom 1 ⟨1, by omega⟩) ⟨1, by omega⟩ (by decide) (by decide)
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hs2_01 : s2.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = h := by
      have hm := hHmap (faceHom 1 ⟨2, by omega⟩) (⟨2, by omega⟩, τ2)
      have harg : (prodSSet circleSSet delta1).map (faceHom 1 ⟨2, by omega⟩) (⟨2, by omega⟩, τ2) =
          (⟨0, by omega⟩, id1) := by
        apply Prod.ext
        · exact hcm0 (faceHom 1 ⟨2, by omega⟩) ⟨2, by omega⟩
            (Or.inl fun j => by rcases j with ⟨v, hv⟩; match v with | 0 | 1 => simp [faceHom])
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hs2_12 : s2.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ = loopVal f₂ := by
      have hm := hHmap (faceHom 1 ⟨0, by omega⟩) (⟨2, by omega⟩, τ2)
      have harg : (prodSSet circleSSet delta1).map (faceHom 1 ⟨0, by omega⟩) (⟨2, by omega⟩, τ2) =
          (⟨1, by omega⟩, delta1Const ⟨1, by omega⟩ 1) := by
        apply Prod.ext
        · exact hcm1 (faceHom 1 ⟨0, by omega⟩) ⟨2, by omega⟩ (by decide) (by decide)
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg] at hm
      rw [hH1 1 ⟨1, by omega⟩] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hs2_02 : s2.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ =
        (H 1 (⟨1, by omega⟩, id1)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have hm := hHmap (faceHom 1 ⟨1, by omega⟩) (⟨2, by omega⟩, τ2)
      have harg : (prodSSet circleSSet delta1).map (faceHom 1 ⟨1, by omega⟩) (⟨2, by omega⟩, τ2) =
          (⟨1, by omega⟩, id1) := by
        apply Prod.ext
        · exact hcm1 (faceHom 1 ⟨1, by omega⟩) ⟨2, by omega⟩ (by decide) (by decide)
        · apply hsExt; intro i; rcases i with ⟨v, hv⟩; match v with | 0 | 1 => rfl
      rw [harg] at hm
      exact (congrFun (congrFun (congrArg BA5Simplex.cocycle hm) ⟨0, by omega⟩) ⟨1, by omega⟩).symm
    have hc1 := s1.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    have hc2 := s2.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    rw [hs1_01, hs1_12, hs1_02] at hc1
    rw [hs2_01, hs2_12, hs2_02] at hc2
    exact hc2.trans hc1.symm
  constructor
  · intro hrel
    have hgen : ∀ f₁ f₂, SSetHomotopyRel f₁ f₂ →
        ∃ h, IsA5 h ∧ permComp h (loopVal f₂) = permComp (loopVal f₁) h := by
      intro f₁ f₂ hr
      induction hr with
      | refl _ => exact ⟨permId, isA5_permId, rfl⟩
      | step hs => exact hstep _ _ hs
      | symm _ ih =>
          rcases ih with ⟨h, hh, heq⟩
          rcases isA5_inv h hh with ⟨hinv, hhinv, hhl, hhr⟩
          refine ⟨hinv, hhinv, ?_⟩
          funext x
          have h1 := congrFun heq (hinv x)
          have h2 := congrArg hinv h1
          simp only [permComp, hhl, hhr] at h2
          exact h2.symm
      | trans _ _ ih1 ih2 =>
          rcases ih1 with ⟨h₁, hh₁, heq₁⟩
          rcases ih2 with ⟨h₂, hh₂, heq₂⟩
          refine ⟨permComp h₁ h₂, isA5_comp h₁ h₂ hh₁ hh₂, ?_⟩
          funext x
          change h₁ (h₂ (loopVal _ x)) = loopVal _ (h₁ (h₂ x))
          have h2 := congrFun heq₂ x
          simp only [permComp] at h2
          rw [h2]
          exact congrFun heq₁ (h₂ x)
    have hres := hgen _ _ hrel
    exact hres
  · rintro ⟨h, hh, hconj⟩
    rcases isA5_inv h hh with ⟨hinv, hhinv, hhl, hhr⟩
    -- Build explicit simplicial homotopy H : S¹ × Δ¹ → BA₅
    let v : {n : Nat} → Fin (n + 1) → delta1.obj n → Fin (n + 1) → (Fin 5 → Fin 5) :=
      fun k τ i =>
        if (τ.toFun i).val = 0 then
          if k.val ≠ 0 ∧ k.val ≤ i.val then g₁ else permId
        else
          if k.val ≠ 0 ∧ k.val ≤ i.val then permComp h g₂ else h
    let vinv : {n : Nat} → Fin (n + 1) → delta1.obj n → Fin (n + 1) → (Fin 5 → Fin 5) :=
      fun k τ i =>
        if (τ.toFun i).val = 0 then
          if k.val ≠ 0 ∧ k.val ≤ i.val then g₁inv else permId
        else
          if k.val ≠ 0 ∧ k.val ≤ i.val then permComp g₂inv hinv else hinv
    have hv_mem : ∀ {n} (k : Fin (n + 1)) (τ : delta1.obj n) (i : Fin (n + 1)),
        IsA5 (v k τ i) ∧ IsA5 (vinv k τ i) ∧
        permComp (vinv k τ i) (v k τ i) = permId ∧ permComp (v k τ i) (vinv k τ i) = permId := by
      intro n k τ i
      dsimp [v, vinv]
      split
      · split
        · exact ⟨hg₁, hg₁inv, funext hl₁, funext hr₁⟩
        · exact ⟨isA5_permId, isA5_permId, rfl, rfl⟩
      · split
        · refine ⟨isA5_comp h g₂ hh hg₂, isA5_comp g₂inv hinv hg₂inv hhinv, ?_, ?_⟩
          · funext x; simp [permComp, permId, hhl, hl₂]
          · funext x; simp [permComp, permId, hr₂, hhr]
        · exact ⟨hh, hhinv, funext hhl, funext hhr⟩
    let H : SSetMapData (prodSSet circleSSet delta1) classifyingA5 :=
      fun n p =>
        { cocycle := fun i j => permComp (vinv p.1 p.2 i) (v p.1 p.2 j)
          mem := fun i j => isA5_comp _ _ (hv_mem p.1 p.2 i).2.1 (hv_mem p.1 p.2 j).1
          diag := fun i => (hv_mem p.1 p.2 i).2.2.1
          comp := fun i j l => by
            funext x
            change vinv p.1 p.2 i (v p.1 p.2 j (vinv p.1 p.2 j (v p.1 p.2 l x))) =
              vinv p.1 p.2 i (v p.1 p.2 l x)
            have := congrFun (hv_mem p.1 p.2 j).2.2.2 (v p.1 p.2 l x)
            simp only [permComp, permId] at this
            rw [this] }
    apply SSetHomotopyRel.step
    refine ⟨H, ?_, ?_, ?_⟩
    · -- IsSSetMap H
      intro m n α p
      rcases p with ⟨k, τ⟩
      have hpair : ∀ i j : Fin (m + 1),
          permComp (vinv (circleMap α k) (compSimplexHom τ α) i)
            (v (circleMap α k) (compSimplexHom τ α) j) =
          permComp (vinv k τ (α.toFun i)) (v k τ (α.toFun j)) := by
        intro i j
        rcases circleMap_spec α k with ⟨h0, hcases⟩ | ⟨hk, hnz, hiff⟩
        · rw [h0]
          rcases hcases with hk0 | hall_lt | hall_ge
          · simp only [v, vinv, compSimplexHom, hk0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          · have hi := hall_lt i; have hj := hall_lt j
            simp [v, vinv, compSimplexHom, show ¬ (k.val ≤ (α.toFun i).val) by omega,
              show ¬ (k.val ≤ (α.toFun j).val) by omega]
          · have hi := hall_ge i; have hj := hall_ge j
            by_cases hk0 : k.val = 0
            · simp only [v, vinv, compSimplexHom, hk0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            · -- Both α(i) and α(j) are ≥ k: v shifts by g₁ on τ=0 and by g₂ on τ=1!
              -- Since h g₂ = g₁ h, (g₁⁻¹)(h g₂) = g₁⁻¹ g₁ h = h and (g₂⁻¹ h⁻¹)(g₁) = h⁻¹!
              simp only [v, vinv, compSimplexHom, hk0, hi, hj, ne_eq, not_false_eq_true,
                and_self, ↓reduceIte, not_true_eq_false, false_and]
              by_cases hti : (τ.toFun (α.toFun i)).val = 0 <;>
                by_cases htj : (τ.toFun (α.toFun j)).val = 0 <;>
                simp only [hti, htj, ↓reduceIte]
              · funext x; simp [permComp, permId, hl₁]
              · funext x
                have := congrFun hconj x
                simp only [permComp, permId] at this ⊢
                rw [this, hl₁]
              · funext x
                have h3 : h (g₂ (hinv x)) = g₁ x := by
                  have hc := congrFun hconj (hinv x)
                  simp only [permComp, hhr] at hc
                  exact hc
                have h4 := congrArg (fun z => g₂inv (hinv z)) h3
                simp only [hhl, hl₂] at h4
                simp only [permComp, permId]
                exact h4
              · funext x; simp [permComp, hhl, hl₂]
        · have hi_iff : (circleMap α k).val ≤ i.val ↔ k.val ≤ (α.toFun i).val := by
            constructor
            · intro h; exact Classical.byContradiction fun hlt => by have := (hiff i).mpr (by omega); omega
            · intro h; exact Classical.byContradiction fun hlt => by have := (hiff i).mp (by omega); omega
          have hj_iff : (circleMap α k).val ≤ j.val ↔ k.val ≤ (α.toFun j).val := by
            constructor
            · intro h; exact Classical.byContradiction fun hlt => by have := (hiff j).mpr (by omega); omega
            · intro h; exact Classical.byContradiction fun hlt => by have := (hiff j).mp (by omega); omega
          simp only [v, vinv, compSimplexHom, hi_iff, hj_iff]
          have h1 : (circleMap α k).val ≠ 0 ∧ k.val ≤ (α.toFun i).val ↔ k.val ≠ 0 ∧ k.val ≤ (α.toFun i).val := by
            simp [hk, hnz]
          have h2 : (circleMap α k).val ≠ 0 ∧ k.val ≤ (α.toFun j).val ↔ k.val ≠ 0 ∧ k.val ≤ (α.toFun j).val := by
            simp [hk, hnz]
          simp only [h1, h2]
      simp only [H, prodSSet, classifyingA5, circleSSet, delta1]
      congr 1; funext i j; exact hpair i j
    · -- H n (k, const 0) = loopMap g₁
      intro n k
      simp only [H, loopMap]
      congr 1; funext i j
      simp only [v, vinv, delta1Const, ↓reduceIte]
      by_cases hk : k.val = 0
      · simp [hk]; rfl
      · by_cases hi : i.val < k.val <;> by_cases hj : j.val < k.val
        · simp [hk, hi, hj, show ¬ (k.val ≤ i.val) by omega, show ¬ (k.val ≤ j.val) by omega]; rfl
        · simp [hk, hi, show ¬ (k.val ≤ i.val) by omega, show k.val ≤ j.val by omega]; rfl
        · simp [hk, hi, hj, show k.val ≤ i.val by omega, show ¬ (k.val ≤ j.val) by omega]; rfl
        · simp [hk, hi, hj, show k.val ≤ i.val by omega, show k.val ≤ j.val by omega]
          funext x; simp [permComp, permId, hl₁]
    · -- H n (k, const 1) = loopMap g₂
      intro n k
      simp only [H, loopMap]
      congr 1; funext i j
      simp only [v, vinv, delta1Const]
      have h10 : ¬ ((⟨1, by omega⟩ : Fin 2).val = 0) := by decide
      simp only [h10, ↓reduceIte]
      by_cases hk : k.val = 0
      · simp [hk]; funext x; simp [permComp, permId, hhl]
      · by_cases hi : i.val < k.val <;> by_cases hj : j.val < k.val
        · simp [hk, hi, hj, show ¬ (k.val ≤ i.val) by omega, show ¬ (k.val ≤ j.val) by omega]
          funext x; simp [permComp, permId, hhl]
        · simp [hk, hi, show ¬ (k.val ≤ i.val) by omega, show k.val ≤ j.val by omega]
          funext x; simp [permComp, hhl]
        · simp [hk, hi, hj, show k.val ≤ i.val by omega, show ¬ (k.val ≤ j.val) by omega]
          funext x; simp [permComp, hhl]
        · simp [hk, hi, hj, show k.val ≤ i.val by omega, show k.val ≤ j.val by omega]
          funext x; simp [permComp, permId, hhl, hl₂]

private def fiveReps : Fin 5 → (Fin 5 → Fin 5)
  | ⟨0, _⟩ => permId
  | ⟨1, _⟩ => mkPerm5 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
  | ⟨2, _⟩ => mkPerm5 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
  | ⟨3, _⟩ => mkPerm5 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩
  | ⟨4, _⟩ => mkPerm5 ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩

private lemma fiveReps_nonconj :
    ∃ (reps repsInv : Fin 5 → (Fin 5 → Fin 5))
      (hreps : ∀ i, IsA5 (reps i)) (hrepsInv : ∀ i, IsA5 (repsInv i))
      (hl : ∀ i x, repsInv i (reps i x) = x) (hr : ∀ i x, reps i (repsInv i x) = x),
      ∀ i j : Fin 5, i ≠ j →
        ¬ SSetHomotopyRel
            (loopMap (reps i) (repsInv i) (hreps i) (hrepsInv i) (hl i) (hr i))
            (loopMap (reps j) (repsInv j) (hreps j) (hrepsInv j) (hl j) (hr j)) := by
  have hmem : ∀ i : Fin 5, IsA5 (fiveReps i) := fun i => by
    have hall : fin5List.all (fun k => decide (fiveReps k ∈ a5List)) = true := by decide
    exact (mem_a5List_iff _).mp (of_decide_eq_true (List.all_eq_true.mp hall i (mem_fin5List i)))
  have hinv_mem : ∀ i : Fin 5, IsA5 (permInv5 (fiveReps i)) := fun i => by
    have hall : fin5List.all (fun k => decide (permInv5 (fiveReps k) ∈ a5List)) = true := by decide
    exact (mem_a5List_iff _).mp (of_decide_eq_true (List.all_eq_true.mp hall i (mem_fin5List i)))
  have hl : ∀ i x, permInv5 (fiveReps i) (fiveReps i x) = x := fun i x => by
    have hall : fin5List.all (fun k => perm5Eq (permComp (permInv5 (fiveReps k)) (fiveReps k)) permId) = true := by decide
    exact congrFun ((perm5Eq_iff _ _).mp (List.all_eq_true.mp hall i (mem_fin5List i))) x
  have hr : ∀ i x, fiveReps i (permInv5 (fiveReps i) x) = x := fun i x => by
    have hall : fin5List.all (fun k => perm5Eq (permComp (fiveReps k) (permInv5 (fiveReps k))) permId) = true := by decide
    exact congrFun ((perm5Eq_iff _ _).mp (List.all_eq_true.mp hall i (mem_fin5List i))) x
  refine ⟨fiveReps, fun i => permInv5 (fiveReps i), hmem, hinv_mem, hl, hr, fun i j hij hrel => ?_⟩
  rw [loopMap_homotopy_iff] at hrel
  rcases hrel with ⟨h, hh, hconj⟩
  have hcheck : fin5List.all (fun a => fin5List.all (fun b =>
      if a == b then true
      else a5List.all (fun x => !perm5Eq (permComp x (fiveReps b)) (permComp (fiveReps a) x)))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcheck i (mem_fin5List i)) j (mem_fin5List j)
  have hne : (i == j) = false := beq_false_of_ne hij
  simp only [hne] at h1
  have h2 := List.all_eq_true.mp h1 h ((mem_a5List_iff _).mpr hh)
  simp only [Bool.not_eq_true', Bool.eq_false_iff] at h2
  exact h2 ((perm5Eq_iff _ _).mpr hconj)

/-! ### 3. Cochain dg-algebra laws, `H⁰ ≅ ℤ`, `H¹ = H² = 0` on `BA₅`, `Nⁿ(S¹; ℤ) = 0` (`n ≥ 2`) -/

private lemma simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f; cases g
  congr 1; funext i; exact Fin.ext (h i)

private lemma finSum_congr (k : Nat) (f g : Fin k → Int) (h : ∀ i, f i = g i) :
    finSum k f = finSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [finSum]
      rw [ih _ _ (fun i => h _), h]

private lemma finSum_zero (k : Nat) : finSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, Int.add_zero]

private lemma finSum_add (k : Nat) (f g : Fin k → Int) :
    finSum k (fun i => f i + g i) = finSum k f + finSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega

private lemma finSum_mul_left (k : Nat) (c : Int) (f : Fin k → Int) :
    finSum k (fun i => c * f i) = c * finSum k f := by
  induction k with
  | zero => simp only [finSum, Int.mul_zero]
  | succ k ih => simp only [finSum, ih, Int.mul_add]

private lemma finSum_mul_right (k : Nat) (c : Int) (f : Fin k → Int) :
    finSum k (fun i => f i * c) = finSum k f * c := by
  induction k with
  | zero => simp only [finSum, Int.zero_mul]
  | succ k ih => simp only [finSum, ih, Int.add_mul]

private lemma finSum_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, by omega⟩) +
      finSum b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero => simp only [Nat.add_zero, finSum, Int.add_zero]; rfl
  | succ b ih =>
      change finSum (a + b) (fun k => f ⟨k.val, by omega⟩) + f ⟨a + b, by omega⟩ =
        finSum a (fun i => f ⟨i.val, by omega⟩) +
        (finSum b (fun j => f ⟨a + j.val, by omega⟩) + f ⟨a + b, by omega⟩)
      rw [ih (fun k => f ⟨k.val, by omega⟩), Int.add_assoc]

private lemma finSum_succ_first (k : Nat) (f : Fin (k + 1) → Int) :
    finSum (k + 1) f = f ⟨0, by omega⟩ + finSum k (fun i => f ⟨i.val + 1, by omega⟩) := by
  induction k with
  | zero => simp only [finSum, Int.zero_add, Int.add_zero]
  | succ k ih =>
      change finSum (k + 1) (fun i => f ⟨i.val, by omega⟩) + f ⟨k + 1, by omega⟩ =
        f ⟨0, by omega⟩ + (finSum k (fun i => f ⟨i.val + 1, by omega⟩) + f ⟨k + 1, by omega⟩)
      rw [ih (fun i => f ⟨i.val, by omega⟩), Int.add_assoc]

private lemma altSign_succ (i : Nat) : altSign (i + 1) = -altSign i := by
  simp only [altSign]
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  simp only [altSign]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

private lemma face_face {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 2)) (hij : i.val ≤ j.val) :
    compSimplexHom (faceHom (n + 1) ⟨j.val + 1, by omega⟩) (faceHom n i) =
    compSimplexHom (faceHom (n + 1) ⟨i.val, by omega⟩) (faceHom n j) := by
  apply simplexHom_ext
  intro k
  simp only [compSimplexHom, faceHom]
  by_cases hki : k.val < i.val <;> by_cases hkj : k.val < j.val <;> simp [hki, hkj] <;>
    split <;> (try dsimp) <;> omega

private lemma degen_face_eq_id {n : Nat} (j : Fin (n + 1)) (i : Fin (n + 2))
    (h : i.val = j.val ∨ i.val = j.val + 1) :
    compSimplexHom (degenHom n j) (faceHom n i) = idSimplexHom n := by
  apply simplexHom_ext
  intro k
  simp only [compSimplexHom, degenHom, faceHom, idSimplexHom]
  rcases h with h | h <;> by_cases hki : k.val < i.val <;> simp [hki] <;> split <;> omega

private lemma degen_face_lt {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 3)) (h : i.val < j.val) :
    compSimplexHom (degenHom (n + 1) j) (faceHom (n + 1) i) =
    compSimplexHom (faceHom n ⟨i.val, by omega⟩) (degenHom n ⟨j.val - 1, by omega⟩) := by
  apply simplexHom_ext
  intro k
  simp only [compSimplexHom, degenHom, faceHom]
  by_cases h1 : k.val < i.val <;> by_cases h2 : k.val ≤ j.val - 1 <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> (try dsimp) <;> omega

private lemma degen_face_gt {n : Nat} (j : Fin (n + 2)) (i : Fin (n + 3)) (h : j.val + 1 < i.val) :
    compSimplexHom (degenHom (n + 1) j) (faceHom (n + 1) i) =
    compSimplexHom (faceHom n ⟨i.val - 1, by omega⟩) (degenHom n ⟨j.val, by omega⟩) := by
  apply simplexHom_ext
  intro k
  simp only [compSimplexHom, degenHom, faceHom]
  by_cases h1 : k.val < i.val <;> by_cases h2 : k.val ≤ j.val <;> simp [h1, h2] <;>
    (try split) <;> (try split) <;> (try dsimp) <;> omega

private lemma coboundary_isNorm (X : SSetData) (hX : IsSSet X) (n : Nat)
    (c : X.obj n → Int) (hc : IsNormCochain X n c) :
    IsNormCochain X (n + 1) (coboundary X n c) := by
  rintro σ ⟨j, τ, rfl⟩
  simp only [coboundary]
  -- Split the sum at j and j+1: terms j and j+1 cancel, all other terms are degenerate!
  have hterm : ∀ i : Fin (n + 2),
      altSign i.val * c (X.map (faceHom n i) (X.map (degenHom n j) τ)) =
      if i.val = j.val then altSign j.val * c τ
      else if i.val = j.val + 1 then altSign (j.val + 1) * c τ
      else 0 := by
    intro i
    rw [← hX.2]
    by_cases hij : i.val = j.val
    · simp only [hij, ↓reduceIte]
      rw [degen_face_eq_id j i (Or.inl hij), hX.1]
    · by_cases hij1 : i.val = j.val + 1
      · have hne : j.val + 1 ≠ j.val := by omega
        simp only [hij1, hne, ↓reduceIte]
        rw [degen_face_eq_id j i (Or.inr hij1), hX.1]
      · simp only [hij, hij1, ↓reduceIte]
        cases n with
        | zero => omega
        | succ n' =>
            by_cases hlt : i.val < j.val
            · rw [degen_face_lt j i hlt, hX.2]
              have hdeg : IsDegenerate X (n' + 1)
                  (X.map (degenHom n' ⟨j.val - 1, by omega⟩) (X.map (faceHom n' ⟨i.val, by omega⟩) τ)) :=
                ⟨⟨j.val - 1, by omega⟩, X.map (faceHom n' ⟨i.val, by omega⟩) τ, rfl⟩
              rw [hc _ hdeg, Int.mul_zero]
            · have hgt : j.val + 1 < i.val := by omega
              rw [degen_face_gt j i hgt, hX.2]
              have hdeg : IsDegenerate X (n' + 1)
                  (X.map (degenHom n' ⟨j.val, by omega⟩) (X.map (faceHom n' ⟨i.val - 1, by omega⟩) τ)) :=
                ⟨⟨j.val, by omega⟩, X.map (faceHom n' ⟨i.val - 1, by omega⟩) τ, rfl⟩
              rw [hc _ hdeg, Int.mul_zero]
  rw [finSum_congr (n + 2) _ _ hterm]
  -- Sum of a function that is only nonzero at j and j+1 with opposite values is 0
  have hcancel : ∀ (k : Nat) (a : Nat) (ha : a + 1 < k) (v : Int),
      finSum k (fun i => if i.val = a then v else if i.val = a + 1 then -v else 0) = 0 := by
    intro k
    induction k with
    | zero => intro a ha; omega
    | succ k ih =>
        intro a ha v
        simp only [finSum]
        by_cases hak : a + 1 = k
        · have h1 : finSum k (fun i => if i.val = a then v else if i.val = a + 1 then -v else 0) = v := by
            have hsingle : ∀ (m : Nat) (t : Fin m) (g : Fin m → Int),
                (∀ x, x ≠ t → g x = 0) → finSum m g = g t := by
              intro m; induction m with
              | zero => intro t; exact Fin.elim0 t
              | succ m ihm =>
                  intro t g hg; simp only [finSum]
                  by_cases ht : t.val = m
                  · rw [finSum_congr m _ (fun _ => 0) (fun x => hg _ (fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega)), finSum_zero, Int.zero_add]
                    congr 1; exact Fin.ext ht.symm
                  · rw [hg ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                      Int.add_zero]
                    exact ihm ⟨t.val, by omega⟩ _ (fun x hx => hg _ (fun h => hx (Fin.ext (by simpa using congrArg Fin.val h))))
            rw [hsingle k ⟨a, by omega⟩ _ (fun x hx => by
              have hne1 : x.val ≠ a := fun h => hx (Fin.ext h)
              have hne2 : x.val ≠ a + 1 := by omega
              simp [hne1, hne2])]
            simp
          rw [h1]
          have hne : k ≠ a := by omega
          simp [hne, hak, Int.add_right_neg]
        · have hne1 : k ≠ a := by omega
          have hne2 : k ≠ a + 1 := by omega
          simp only [hne1, hne2, ↓reduceIte, Int.add_zero]
          exact ih a (by omega) v
  have h1 := hcancel (n + 2) j.val (by omega) (altSign j.val * c τ)
  rw [finSum_congr (n + 2) _ (fun i => if i.val = j.val then altSign j.val * c τ
    else if i.val = j.val + 1 then -(altSign j.val * c τ) else 0) (fun i => by
    by_cases h1 : i.val = j.val
    · simp [h1]
    · by_cases h2 : i.val = j.val + 1
      · simp [h2, altSign_succ, Int.neg_mul]
      · simp [h1, h2])]
  exact h1

private lemma cup_isNorm (X : SSetData) (hX : IsSSet X) (p q : Nat)
    (a : X.obj p → Int) (b : X.obj q → Int)
    (ha : IsNormCochain X p a) (hb : IsNormCochain X q b) :
    IsNormCochain X (p + q) (cup X a b) := by
  intro σ hσ
  cases p with
  | zero =>
      cases q with
      | zero => exact False.elim hσ
      | succ q' =>
          have h0q : 0 + (q' + 1) = q' + 1 := Nat.zero_add (q' + 1)
          have hdeg : IsDegenerate X (q' + 1) (X.map (backHom 0 (q' + 1)) σ) := by
            have hgen : ∀ (m : Nat) (hm : m = q' + 1) (α : SimplexHom (q' + 1) m)
                (hα : ∀ k, (α.toFun k).val = k.val) (s : X.obj m),
                IsDegenerate X m s → IsDegenerate X (q' + 1) (X.map α s) := by
              intro m hm α hα s hs; subst hm
              have hα' : α = idSimplexHom (q' + 1) := simplexHom_ext hα
              rw [hα', hX.1]; exact hs
            exact hgen (0 + (q' + 1)) h0q (backHom 0 (q' + 1)) (fun k => by simp [backHom]) σ hσ
          simp only [cup, hb _ hdeg, Int.mul_zero]
  | succ p' =>
      cases q with
      | zero =>
          simp only [cup]
          have hfront : frontHom (p' + 1) 0 = idSimplexHom (p' + 1) := by
            apply simplexHom_ext; intro k; simp [frontHom, idSimplexHom]
          rw [hfront, hX.1, ha σ hσ, Int.zero_mul]
      | succ q' =>
          rcases hσ with ⟨i, τ, rfl⟩
          by_cases hi : i.val < p' + 1
          · let α : SimplexHom p' (p' + 1 + q') :=
              { toFun := fun k => ⟨k.val, by omega⟩
                mono := fun _ _ hle => hle }
            have hfac : compSimplexHom (degenHom (p' + 1 + q') i) (frontHom (p' + 1) (q' + 1)) =
                compSimplexHom α (degenHom p' ⟨i.val, hi⟩) := by
              apply simplexHom_ext; intro k
              simp only [compSimplexHom, degenHom, frontHom, α]
              by_cases hk : k.val ≤ i.val <;> simp [hk]
            change a (X.map (frontHom (p' + 1) (q' + 1)) (X.map (degenHom (p' + 1 + q') i) τ)) *
                b (X.map (backHom (p' + 1) (q' + 1)) (X.map (degenHom (p' + 1 + q') i) τ)) = 0
            rw [← hX.2 (degenHom (p' + 1 + q') i) (frontHom (p' + 1) (q' + 1)), hfac, hX.2]
            rw [ha _ ⟨⟨i.val, hi⟩, X.map α τ, rfl⟩, Int.zero_mul]
          · have hiLt : i.val < p' + 1 + (q' + 1) := i.isLt
            let β : SimplexHom q' (p' + 1 + q') :=
              { toFun := fun k => ⟨p' + 1 + k.val, by omega⟩
                mono := fun _ _ hle => by dsimp; omega }
            have hfac : compSimplexHom (degenHom (p' + 1 + q') i) (backHom (p' + 1) (q' + 1)) =
                compSimplexHom β (degenHom q' ⟨i.val - (p' + 1), by omega⟩) := by
              apply simplexHom_ext; intro k
              simp only [compSimplexHom, degenHom, backHom, β]
              by_cases hk : k.val ≤ i.val - (p' + 1)
              · have hk' : p' + 1 + k.val ≤ i.val := by omega
                simp [hk, hk']
              · have hk' : ¬ (p' + 1 + k.val ≤ i.val) := by omega
                simp [hk, hk']; omega
            change a (X.map (frontHom (p' + 1) (q' + 1)) (X.map (degenHom (p' + 1 + q') i) τ)) *
                b (X.map (backHom (p' + 1) (q' + 1)) (X.map (degenHom (p' + 1 + q') i) τ)) = 0
            rw [← hX.2 (degenHom (p' + 1 + q') i) (backHom (p' + 1) (q' + 1)), hfac, hX.2]
            rw [hb _ ⟨⟨i.val - (p' + 1), by omega⟩, X.map β τ, rfl⟩, Int.mul_zero]

private lemma coboundary_coboundary (X : SSetData) (hX : IsSSet X) (n : Nat)
    (c : X.obj n → Int) :
    coboundary X (n + 1) (coboundary X n c) = fun _ => 0 := by
  funext σ
  simp only [coboundary]
  let F : Fin (n + 3) → Fin (n + 2) → Int := fun i j =>
    altSign i.val * (altSign j.val * c (X.map (faceHom n j) (X.map (faceHom (n + 1) i) σ)))
  have hantisym : ∀ (a b : Fin (n + 2)), a.val ≤ b.val →
      F ⟨a.val, by omega⟩ b + F ⟨b.val + 1, by omega⟩ a = 0 := by
    intro a b hab
    simp only [F]
    rw [← hX.2, ← hX.2, face_face a b hab]
    rw [altSign_succ, ← Int.mul_assoc, ← Int.mul_assoc, Int.neg_mul, Int.mul_comm (altSign b.val),
        Int.neg_mul]
    exact Int.add_right_neg _
  rw [finSum_congr (n + 3) _ (fun i => finSum (n + 2) (F i))
    (fun i => by rw [← finSum_mul_left])]
  have hdouble : ∀ (k : Nat) (G : Fin (k + 1) → Fin k → Int),
      (∀ (a b : Fin k), a.val ≤ b.val → G ⟨a.val, by omega⟩ b + G ⟨b.val + 1, by omega⟩ a = 0) →
      finSum (k + 1) (fun i => finSum k (G i)) = 0 := by
    intro k
    induction k with
    | zero => intro G _; simp [finSum]
    | succ k ih =>
        intro G hG
        change finSum (k + 1) (fun i => finSum (k + 1) (G ⟨i.val, by omega⟩)) +
            finSum (k + 1) (G ⟨k + 1, by omega⟩) = 0
        have hrow : finSum (k + 1) (fun i => finSum (k + 1) (G ⟨i.val, by omega⟩)) =
            finSum (k + 1) (fun i => finSum k (fun j => G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)) +
            finSum (k + 1) (fun i => G ⟨i.val, by omega⟩ ⟨k, by omega⟩) := by
          rw [← finSum_add]
          exact finSum_congr (k + 1) _ _ (fun i => rfl)
        rw [hrow, ih (fun i j => G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) (fun a b hab =>
          hG ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab), Int.zero_add]
        rw [← finSum_add]
        rw [finSum_congr (k + 1) _ (fun _ => 0) (fun i => hG i ⟨k, by omega⟩ (by dsimp; omega))]
        exact finSum_zero (k + 1)
  exact hdouble (n + 2) F hantisym

private lemma coboundary_cup (X : SSetData) (hX : IsSSet X) (p q : Nat)
    (a : X.obj p → Int) (b : X.obj q → Int) :
    coboundary X (p + q) (cup X a b) =
      fun σ =>
        (cast (congrArg (fun k => X.obj k → Int) (show p + 1 + q = p + q + 1 by omega)) (cup X (coboundary X p a) b) : X.obj (p + q + 1) → Int) σ +
        altSign p * cup X a (coboundary X q b) σ := by
  have heq : p + 1 + q = p + q + 1 := by omega
  have hcast_eq : ∀ (u v : Nat) (huv : u = v) (g : X.obj u → Int) (s : X.obj v),
      (cast (congrArg (fun k => X.obj k → Int) huv) g : X.obj v → Int) s =
        g (cast (congrArg X.obj huv.symm) s) := by
    intro u v huv g s; subst huv; rfl
  have hmap_cast : ∀ (u v c : Nat) (huv : u = v) (α : SimplexHom c u) (β : SimplexHom c v),
      (∀ k, (α.toFun k).val = (β.toFun k).val) → ∀ s : X.obj v,
      X.map α (cast (congrArg X.obj huv.symm) s) = X.map β s := by
    intro u v c huv α β hαβ s; subst huv; rw [simplexHom_ext hαβ]; rfl
  funext σ
  change coboundary X (p + q) (cup X a b) σ =
    (cast (congrArg (fun k => X.obj k → Int) heq) (cup X (coboundary X p a) b) : X.obj (p + q + 1) → Int) σ +
    altSign p * cup X a (coboundary X q b) σ
  rw [hcast_eq (p + 1 + q) (p + q + 1) heq (cup X (coboundary X p a) b) σ]
  simp only [coboundary, cup]
  rw [← finSum_mul_right, ← finSum_mul_left, ← finSum_mul_left]
  have hLHS : finSum (p + q + 2) (fun i => altSign i.val *
        (a (X.map (frontHom p q) (X.map (faceHom (p + q) i) σ)) *
         b (X.map (backHom p q) (X.map (faceHom (p + q) i) σ)))) =
      finSum (p + 1) (fun i => altSign i.val *
        (a (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)) *
         b (X.map (backHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)))) +
      finSum (q + 1) (fun j => altSign (p + 1 + j.val) *
        (a (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)) *
         b (X.map (backHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)))) := by
    have hsplit_eq : ∀ (n m : Nat) (hnm : n = m) (g : Fin n → Int) (g' : Fin m → Int),
        (∀ i : Fin n, g i = g' ⟨i.val, by omega⟩) → finSum n g = finSum m g' := by
      intro n m hnm g g' hg; subst hnm; exact finSum_congr n g g' hg
    rw [hsplit_eq (p + q + 2) ((p + 1) + (q + 1)) (by omega) _
          (fun i => altSign i.val *
            (a (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)) *
             b (X.map (backHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ))))
          (fun _ => rfl)]
    exact finSum_split (p + 1) (q + 1) _
  rw [hLHS, finSum_succ_first (q + 1)]
  change _ + _ =
    (finSum (p + 1) (fun i =>
      altSign i.val * a (X.map (faceHom p ⟨i.val, by omega⟩)
        (X.map (frontHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) *
      b (X.map (backHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) +
     altSign (p + 1) * a (X.map (faceHom p ⟨p + 1, by omega⟩)
        (X.map (frontHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) *
      b (X.map (backHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) +
    (altSign p * (a (X.map (frontHom p (q + 1)) σ) *
      (altSign 0 * b (X.map (faceHom q ⟨0, by omega⟩) (X.map (backHom p (q + 1)) σ)))) +
     finSum (q + 1) (fun j => altSign p * (a (X.map (frontHom p (q + 1)) σ) *
      (altSign (j.val + 1) * b (X.map (faceHom q ⟨j.val + 1, by omega⟩) (X.map (backHom p (q + 1)) σ))))))
  have hpart1 : finSum (p + 1) (fun i => altSign i.val *
        (a (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)) *
         b (X.map (backHom p q) (X.map (faceHom (p + q) ⟨i.val, by omega⟩) σ)))) =
      finSum (p + 1) (fun i =>
        altSign i.val * a (X.map (faceHom p ⟨i.val, by omega⟩)
          (X.map (frontHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) *
        b (X.map (backHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) := by
    apply finSum_congr; intro i
    rw [← hX.2, ← hX.2, ← hX.2]
    rw [hmap_cast (p + 1 + q) (p + q + 1) p heq
          (compSimplexHom (frontHom (p + 1) q) (faceHom p ⟨i.val, by omega⟩))
          (compSimplexHom (faceHom (p + q) ⟨i.val, by omega⟩) (frontHom p q))
          (fun k => by simp only [compSimplexHom, faceHom, frontHom]; by_cases hk : k.val < i.val <;> simp [hk]) σ,
        hmap_cast (p + 1 + q) (p + q + 1) q heq
          (backHom (p + 1) q)
          (compSimplexHom (faceHom (p + q) ⟨i.val, by omega⟩) (backHom p q))
          (fun k => by
            simp only [compSimplexHom, faceHom, backHom]
            have hnot : ¬ (p + k.val < i.val) := by omega
            simp [hnot]; omega) σ,
        Int.mul_assoc]
  have hpart2 : finSum (q + 1) (fun j => altSign (p + 1 + j.val) *
        (a (X.map (frontHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)) *
         b (X.map (backHom p q) (X.map (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) σ)))) =
      finSum (q + 1) (fun j => altSign p * (a (X.map (frontHom p (q + 1)) σ) *
        (altSign (j.val + 1) * b (X.map (faceHom q ⟨j.val + 1, by omega⟩) (X.map (backHom p (q + 1)) σ))))) := by
    apply finSum_congr; intro j
    rw [← hX.2, ← hX.2, ← hX.2]
    have hf : compSimplexHom (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) (frontHom p q) =
        frontHom p (q + 1) := by
      apply simplexHom_ext; intro k
      simp only [compSimplexHom, faceHom, frontHom]
      have hlt : k.val < p + 1 + j.val := by omega
      simp [hlt]
    have hb : compSimplexHom (faceHom (p + q) ⟨p + 1 + j.val, by omega⟩) (backHom p q) =
        compSimplexHom (backHom p (q + 1)) (faceHom q ⟨j.val + 1, by omega⟩) := by
      apply simplexHom_ext; intro k
      simp only [compSimplexHom, faceHom, backHom]
      by_cases hk : k.val < j.val + 1
      · have hk' : p + k.val < p + 1 + j.val := by omega
        simp [hk, hk']
      · have hk' : ¬ (p + k.val < p + 1 + j.val) := by omega
        simp [hk, hk']; omega
    rw [hf, hb]
    have hsign : altSign (p + 1 + j.val) = altSign p * altSign (j.val + 1) := by
      have : p + 1 + j.val = p + (j.val + 1) := by omega
      rw [this, altSign_add]
    rw [hsign]
    have hmul : ∀ x y z w : Int, x * y * (z * w) = x * (z * (y * w)) := fun x y z w => by
      rw [Int.mul_assoc, Int.mul_comm y (z * w), Int.mul_assoc, Int.mul_comm w y]
    exact hmul _ _ _ _
  have hmid : altSign (p + 1) * a (X.map (faceHom p ⟨p + 1, by omega⟩)
        (X.map (frontHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ))) *
        b (X.map (backHom (p + 1) q) (cast (congrArg X.obj heq.symm) σ)) +
      altSign p * (a (X.map (frontHom p (q + 1)) σ) *
        (altSign 0 * b (X.map (faceHom q ⟨0, by omega⟩) (X.map (backHom p (q + 1)) σ)))) = 0 := by
    rw [← hX.2, ← hX.2]
    rw [hmap_cast (p + 1 + q) (p + q + 1) p heq
          (compSimplexHom (frontHom (p + 1) q) (faceHom p ⟨p + 1, by omega⟩))
          (frontHom p (q + 1))
          (fun k => by
            simp only [compSimplexHom, frontHom, faceHom]
            have hlt : k.val < p + 1 := k.2
            simp [hlt]) σ,
        hmap_cast (p + 1 + q) (p + q + 1) q heq
          (backHom (p + 1) q)
          (compSimplexHom (backHom p (q + 1)) (faceHom q ⟨0, by omega⟩))
          (fun k => by
            simp only [compSimplexHom, backHom, faceHom]
            have hnot : ¬ (k.val < 0) := by omega
            simp [hnot]; omega) σ,
        altSign_succ]
    change -altSign p * a _ * b _ + altSign p * (a _ * (1 * b _)) = 0
    rw [Int.one_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
    omega
  rw [hpart1, hpart2]
  omega

private lemma isDGAlg_cochain (X : SSetData) (hX : IsSSet X) :
    IsDGAlg (cochainDGAlgData X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _; rfl
  · intro _ h; exact False.elim h
  · intro n x y hx hy σ hσ; change x σ + y σ = 0; rw [hx σ hσ, hy σ hσ]; rfl
  · intro n x hx σ hσ; change -x σ = 0; rw [hx σ hσ]; rfl
  · intro n c x hx σ hσ; change c * x σ = 0; rw [hx σ hσ, Int.mul_zero]
  · intro n x hx; exact coboundary_isNorm X hX n x hx
  · intro p q x y hx hy; exact cup_isNorm X hX p q x y hx hy
  · intro n x y z _ _ _; funext σ; exact Int.add_assoc _ _ _
  · intro n x y _ _; funext σ; exact Int.add_comm _ _
  · intro n x _; funext σ; exact Int.zero_add _
  · intro n x _; funext σ; exact Int.add_left_neg _
  · intro n x _; funext σ; exact Int.one_mul _
  · intro n a b x _; funext σ; exact Int.add_mul _ _ _
  · intro n a x y _ _; funext σ; exact Int.mul_add _ _ _
  · intro n a b x _; funext σ; exact Int.mul_assoc _ _ _
  · intro n x y _ _; funext σ; simp only [cochainDGAlgData, coboundary]
    rw [← finSum_add]; exact finSum_congr (n + 2) _ _ (fun i => Int.mul_add _ _ _)
  · intro n c x _; funext σ; simp only [cochainDGAlgData, coboundary]
    rw [← finSum_mul_left]; exact finSum_congr (n + 2) _ _ (fun i => by
      rw [Int.mul_comm c, ← Int.mul_assoc, Int.mul_comm _ c])
  · intro n x _; exact coboundary_coboundary X hX n x
  · funext σ; simp [cochainDGAlgData, coboundary, finSum, altSign]
  · intro p q x y z _ _ _; funext σ; exact Int.add_mul _ _ _
  · intro p q x y z _ _ _; funext σ; exact Int.mul_add _ _ _
  · intro p x _
    have hcast_eq : ∀ (m : Nat) (hm : m = p) (σ : X.obj m),
        (cast (congrArg (fun k => X.obj k → Int) hm.symm) x : X.obj m → Int) σ =
          x (cast (congrArg X.obj hm) σ) := by
      intro m hm σ; subst hm; rfl
    have hback_map : ∀ (m : Nat) (hm : m = p) (α : SimplexHom p m),
        (∀ k, (α.toFun k).val = k.val) → ∀ σ : X.obj m,
        X.map α σ = cast (congrArg X.obj hm) σ := by
      intro m hm α hα σ
      subst hm
      have hαid : α = idSimplexHom m := simplexHom_ext hα
      rw [hαid, hX.1]; rfl
    funext σ
    change 1 * x (X.map (backHom 0 p) σ) =
      (cast (congrArg (fun k => X.obj k → Int) (Nat.zero_add p).symm) x : X.obj (0 + p) → Int) σ
    rw [Int.one_mul, hcast_eq (0 + p) (Nat.zero_add p) σ,
        hback_map (0 + p) (Nat.zero_add p) (backHom 0 p) (fun k => by simp [backHom]) σ]
  · intro p x _
    funext σ
    change x (X.map (frontHom p 0) σ) * 1 = x σ
    have hfront : frontHom p 0 = idSimplexHom p := by
      apply simplexHom_ext; intro k; simp [frontHom, idSimplexHom]
    rw [hfront, hX.1, Int.mul_one]
  · intro p q r x y z _ _ _
    have hcast_eq : ∀ (a b : Nat) (hab : a = b) (g : X.obj a → Int) (σ : X.obj b),
        (cast (congrArg (fun k => X.obj k → Int) hab) g : X.obj b → Int) σ =
          g (cast (congrArg X.obj hab.symm) σ) := by
      intro a b hab g σ; subst hab; rfl
    have hmap_cast : ∀ (a b c : Nat) (hab : a = b) (α : SimplexHom c a) (β : SimplexHom c b),
        (∀ k, (α.toFun k).val = (β.toFun k).val) → ∀ σ : X.obj b,
        X.map α (cast (congrArg X.obj hab.symm) σ) = X.map β σ := by
      intro a b c hab α β hαβ σ
      subst hab
      rw [simplexHom_ext hαβ]; rfl
    funext σ
    change (x (X.map (frontHom p q) (X.map (frontHom (p + q) r) σ)) *
        y (X.map (backHom p q) (X.map (frontHom (p + q) r) σ))) *
        z (X.map (backHom (p + q) r) σ) =
      (cast (congrArg (fun k => X.obj k → Int) (Nat.add_assoc p q r).symm)
        (cup X x (cup X y z)) : X.obj (p + q + r) → Int) σ
    rw [hcast_eq (p + (q + r)) (p + q + r) (Nat.add_assoc p q r).symm _ σ]
    simp only [cup, ← hX.2, Int.mul_assoc]
    rw [hmap_cast (p + (q + r)) (p + q + r) p (Nat.add_assoc p q r).symm
          (frontHom p (q + r)) (compSimplexHom (frontHom (p + q) r) (frontHom p q))
          (fun k => by simp [frontHom, compSimplexHom]) σ,
        hmap_cast (p + (q + r)) (p + q + r) q (Nat.add_assoc p q r).symm
          (compSimplexHom (backHom p (q + r)) (frontHom q r))
          (compSimplexHom (frontHom (p + q) r) (backHom p q))
          (fun k => by simp [frontHom, backHom, compSimplexHom]) σ,
        hmap_cast (p + (q + r)) (p + q + r) r (Nat.add_assoc p q r).symm
          (compSimplexHom (backHom p (q + r)) (backHom q r))
          (backHom (p + q) r)
          (fun k => by simp [backHom, compSimplexHom]; omega) σ]
  · intro p q x y _ _
    exact coboundary_cup X hX p q x y

private lemma isDGAlgHom_cochainMap {X Y : SSetData} (f : SSetMapData X Y) (hf : IsSSetMap f) :
    IsDGAlgHom (cochainDGAlgData Y) (cochainDGAlgData X) (cochainDGAlgMap f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n c hc σ hσ
    cases n with
    | zero => exact False.elim hσ
    | succ n' =>
        rcases hσ with ⟨i, τ, rfl⟩
        change c (f (n' + 1) (X.map (degenHom n' i) τ)) = 0
        rw [hf]
        exact hc _ ⟨i, f n' τ, rfl⟩
  · intro n x y _ _; rfl
  · intro n c x _; rfl
  · intro n x _; funext σ
    simp only [cochainDGAlgMap, cochainMap, cochainDGAlgData, coboundary]
    exact finSum_congr (n + 2) _ _ (fun i => by rw [hf])
  · rfl
  · intro p q x y _ _; funext σ
    simp only [cochainDGAlgMap, cochainMap, cochainDGAlgData, cup]
    rw [← hf, ← hf]

-- Cohomology of BA₅ in degrees 0, 1, 2
private def ba5Simplex0 : BA5Simplex 0 where
  cocycle _ _ := permId
  mem _ _ := isA5_permId
  diag _ := rfl
  comp _ _ _ := rfl

private lemma ba5Simplex0_eq (σ : BA5Simplex 0) : σ = ba5Simplex0 := by
  cases σ with | mk coc _ diag _ =>
  congr 1; funext i j
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi; subst hj; exact diag _

private lemma h0_BA5 (c : classifyingA5.obj 0 → Int) (_ : IsNormCochain classifyingA5 0 c)
    (_ : coboundary classifyingA5 0 c = fun _ => 0) :
    ∃ k : Int, c = fun _ => k := by
  refine ⟨c ba5Simplex0, ?_⟩
  funext σ
  rw [ba5Simplex0_eq σ]

private def mkBA5Simplex1 (g ginv : Fin 5 → Fin 5) (hg : IsA5 g) (hginv : IsA5 ginv)
    (hl : ∀ i, ginv (g i) = i) (hr : ∀ i, g (ginv i) = i) : BA5Simplex 1 where
  cocycle i j :=
    if i.val = 0 ∧ j.val = 1 then g
    else if i.val = 1 ∧ j.val = 0 then ginv
    else permId
  mem i j := by
    split; exact hg; split; exact hginv; exact isA5_permId
  diag i := by
    rcases i with ⟨iv, hiv⟩
    match iv with | 0 | 1 => rfl
  comp i j k := by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
    match iv, jv, kv with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 1 | 1, 0, 0 | 1, 1, 0 | 1, 1, 1 => rfl
    | 0, 1, 0 => exact funext hr
    | 1, 0, 1 => exact funext hl

private def mkBA5Simplex2 (g h : Fin 5 → Fin 5) (hg : IsA5 g) (hh : IsA5 h) : BA5Simplex 2 :=
  let v : Fin 3 → (Fin 5 → Fin 5)
    | ⟨0, _⟩ => permId
    | ⟨1, _⟩ => g
    | ⟨2, _⟩ => permComp g h
  let vinv : Fin 3 → (Fin 5 → Fin 5)
    | ⟨0, _⟩ => permId
    | ⟨1, _⟩ => permInv5 g
    | ⟨2, _⟩ => permComp (permInv5 h) (permInv5 g)
  have hgi : IsA5 (permInv5 g) ∧ (∀ x, permInv5 g (g x) = x) ∧ (∀ x, g (permInv5 g x) = x) := by
    have hall : a5List.all (fun a => decide (permInv5 a ∈ a5List) &&
        perm5Eq (permComp (permInv5 a) a) permId && perm5Eq (permComp a (permInv5 a)) permId) = true := by decide
    have h1 := List.all_eq_true.mp hall g ((mem_a5List_iff _).mpr hg)
    simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
    exact ⟨(mem_a5List_iff _).mp h1.1.1, fun x => congrFun h1.1.2 x, fun x => congrFun h1.2 x⟩
  have hhi : IsA5 (permInv5 h) ∧ (∀ x, permInv5 h (h x) = x) ∧ (∀ x, h (permInv5 h x) = x) := by
    have hall : a5List.all (fun a => decide (permInv5 a ∈ a5List) &&
        perm5Eq (permComp (permInv5 a) a) permId && perm5Eq (permComp a (permInv5 a)) permId) = true := by decide
    have h1 := List.all_eq_true.mp hall h ((mem_a5List_iff _).mpr hh)
    simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
    exact ⟨(mem_a5List_iff _).mp h1.1.1, fun x => congrFun h1.1.2 x, fun x => congrFun h1.2 x⟩
  { cocycle := fun i j => permComp (vinv i) (v j)
    mem := fun i j => by
      have hv : ∀ k : Fin 3, IsA5 (v k) ∧ IsA5 (vinv k) := fun k => by
        rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => exact ⟨isA5_permId, isA5_permId⟩
        | 1 => exact ⟨hg, hgi.1⟩
        | 2 => exact ⟨isA5_comp g h hg hh, isA5_comp _ _ hhi.1 hgi.1⟩
      exact isA5_comp _ _ (hv i).2 (hv j).1
    diag := fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => rfl
      | 1 => exact funext hgi.2.1
      | 2 => funext x; simp [v, vinv, permComp, permId, hgi.2.1, hhi.2.1]
    comp := fun i j k => by
      have hvv : ∀ m : Fin 3, ∀ x, v m (vinv m x) = x := fun m x => by
        rcases m with ⟨mv, hmv⟩
        match mv with
        | 0 => rfl
        | 1 => exact hgi.2.2 x
        | 2 => simp [v, vinv, permComp, hgi.2.2, hhi.2.2]
      funext x
      change vinv i (v j (vinv j (v k x))) = vinv i (v k x)
      rw [hvv j] }

private def mkBA5Simplex3 (g h k : Fin 5 → Fin 5) (hg : IsA5 g) (hh : IsA5 h) (hk : IsA5 k) :
    BA5Simplex 3 :=
  let v : Fin 4 → (Fin 5 → Fin 5)
    | ⟨0, _⟩ => permId
    | ⟨1, _⟩ => g
    | ⟨2, _⟩ => permComp g h
    | ⟨3, _⟩ => permComp (permComp g h) k
  let vinv : Fin 4 → (Fin 5 → Fin 5)
    | ⟨0, _⟩ => permId
    | ⟨1, _⟩ => permInv5 g
    | ⟨2, _⟩ => permComp (permInv5 h) (permInv5 g)
    | ⟨3, _⟩ => permComp (permInv5 k) (permComp (permInv5 h) (permInv5 g))
  have hinv_ok : ∀ a, IsA5 a → IsA5 (permInv5 a) ∧
      (∀ x, permInv5 a (a x) = x) ∧ (∀ x, a (permInv5 a x) = x) := fun a ha => by
    have hall : a5List.all (fun u => decide (permInv5 u ∈ a5List) &&
        perm5Eq (permComp (permInv5 u) u) permId && perm5Eq (permComp u (permInv5 u)) permId) = true := by decide
    have h1 := List.all_eq_true.mp hall a ((mem_a5List_iff _).mpr ha)
    simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
    exact ⟨(mem_a5List_iff _).mp h1.1.1, fun x => congrFun h1.1.2 x, fun x => congrFun h1.2 x⟩
  have hgi := hinv_ok g hg
  have hhi := hinv_ok h hh
  have hki := hinv_ok k hk
  { cocycle := fun i j => permComp (vinv i) (v j)
    mem := fun i j => by
      have hv : ∀ m : Fin 4, IsA5 (v m) ∧ IsA5 (vinv m) := fun m => by
        rcases m with ⟨mv, hmv⟩
        match mv with
        | 0 => exact ⟨isA5_permId, isA5_permId⟩
        | 1 => exact ⟨hg, hgi.1⟩
        | 2 => exact ⟨isA5_comp g h hg hh, isA5_comp _ _ hhi.1 hgi.1⟩
        | 3 => exact ⟨isA5_comp _ _ (isA5_comp g h hg hh) hk,
                      isA5_comp _ _ hki.1 (isA5_comp _ _ hhi.1 hgi.1)⟩
      exact isA5_comp _ _ (hv i).2 (hv j).1
    diag := fun i => by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => rfl
      | 1 => exact funext hgi.2.1
      | 2 => funext x; simp [v, vinv, permComp, permId, hgi.2.1, hhi.2.1]
      | 3 => funext x; simp [v, vinv, permComp, permId, hgi.2.1, hhi.2.1, hki.2.1]
    comp := fun i j l => by
      have hvv : ∀ m : Fin 4, ∀ x, v m (vinv m x) = x := fun m x => by
        rcases m with ⟨mv, hmv⟩
        match mv with
        | 0 => rfl
        | 1 => exact hgi.2.2 x
        | 2 => simp [v, vinv, permComp, hgi.2.2, hhi.2.2]
        | 3 => simp [v, vinv, permComp, hgi.2.2, hhi.2.2, hki.2.2]
      funext x
      change vinv i (v j (vinv j (v l x))) = vinv i (v l x)
      rw [hvv j] }

private lemma ba5Simplex1_eq_of_01 {σ τ : BA5Simplex 1}
    (h : σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) :
    σ = τ := by
  cases σ with | mk sc sm sd scomp =>
  cases τ with | mk tc tm td tcomp =>
  dsimp at h
  congr 1; funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => rw [sd, td]
  | 1, 1 => rw [sd, td]
  | 0, 1 => exact h
  | 1, 0 =>
      -- sc 1 0 is the inverse of sc 0 1 = tc 0 1, hence equals tc 1 0
      funext x
      have h1 : sc ⟨1, by omega⟩ ⟨0, by omega⟩ (sc ⟨0, by omega⟩ ⟨1, by omega⟩ (tc ⟨1, by omega⟩ ⟨0, by omega⟩ x)) =
          tc ⟨1, by omega⟩ ⟨0, by omega⟩ x := by
        have := congrFun (scomp ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩) (tc ⟨1, by omega⟩ ⟨0, by omega⟩ x)
        rw [sd] at this; exact this
      have h2 : tc ⟨0, by omega⟩ ⟨1, by omega⟩ (tc ⟨1, by omega⟩ ⟨0, by omega⟩ x) = x := by
        have := congrFun (tcomp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) x
        rw [td] at this; exact this
      have h' : sc ⟨0, hjv⟩ ⟨1, hiv⟩ = tc ⟨0, hjv⟩ ⟨1, hiv⟩ := h
      rw [h', h2] at h1
      exact h1

private lemma ba5Simplex2_eq_of_01_12 {σ τ : BA5Simplex 2}
    (h01 : σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h12 : σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ = τ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩) :
    σ = τ := by
  have h02 : σ.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [← σ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩,
        ← τ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h01, h12]
  have hinv : ∀ (a b : Fin 3), σ.cocycle a b = τ.cocycle a b → σ.cocycle b a = τ.cocycle b a := by
    intro a b hab
    funext x
    have h1 := congrFun (σ.comp b a b) (τ.cocycle b a x)
    rw [σ.diag] at h1
    have h2 := congrFun (τ.comp a b a) x
    rw [τ.diag] at h2
    simp only [permComp, permId] at h1 h2
    rw [hab, h2] at h1
    exact h1
  cases σ with | mk sc sm sd scomp =>
  cases τ with | mk tc tm td tcomp =>
  congr 1; funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 => rw [sd, td]
  | 0, 1 => exact h01
  | 1, 2 => exact h12
  | 0, 2 => exact h02
  | 1, 0 => exact hinv ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  | 2, 1 => exact hinv ⟨1, by omega⟩ ⟨2, by omega⟩ h12
  | 2, 0 => exact hinv ⟨0, by omega⟩ ⟨2, by omega⟩ h02

private lemma h1_BA5 (c : classifyingA5.obj 1 → Int) (_ : IsNormCochain classifyingA5 1 c)
    (hcoc : coboundary classifyingA5 1 c = fun _ => 0) :
    ∃ b : classifyingA5.obj 0 → Int, IsNormCochain classifyingA5 0 b ∧
      coboundary classifyingA5 0 b = c := by
  have hinv_a5 : ∀ g, IsA5 g → IsA5 (permInv5 g) ∧
      (∀ i, permInv5 g (g i) = i) ∧ (∀ i, g (permInv5 g i) = i) := fun g hg => by
    have hall : a5List.all (fun a => decide (permInv5 a ∈ a5List) &&
        perm5Eq (permComp (permInv5 a) a) permId && perm5Eq (permComp a (permInv5 a)) permId) = true := by decide
    have h1 := List.all_eq_true.mp hall g ((mem_a5List_iff _).mpr hg)
    simp only [Bool.and_eq_true, decide_eq_true_eq, perm5Eq_iff] at h1
    exact ⟨(mem_a5List_iff _).mp h1.1.1, fun i => congrFun h1.1.2 i, fun i => congrFun h1.2 i⟩
  -- Show c = 0 using perfection of A₅!
  let φ : (Fin 5 → Fin 5) → Int := fun g =>
    if hg : IsA5 g then c (mkBA5Simplex1 g (permInv5 g) hg
      (hinv_a5 g hg).1 (hinv_a5 g hg).2.1 (hinv_a5 g hg).2.2)
    else 0
  have hφ_hom : ∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = φ x + φ y := by
    intro x y hx hy
    have h2 := congrFun hcoc (mkBA5Simplex2 x y hx hy)
    simp only [coboundary, finSum, altSign] at h2
    -- faces of mkBA5Simplex2 x y are y (d_0), x*y (d_1), x (d_2)
    have hd0 : classifyingA5.map (faceHom 1 ⟨0, by omega⟩) (mkBA5Simplex2 x y hx hy) =
        mkBA5Simplex1 y (permInv5 y) hy (hinv_a5 y hy).1 (hinv_a5 y hy).2.1 (hinv_a5 y hy).2.2 := by
      apply ba5Simplex1_eq_of_01
      funext t
      exact (hinv_a5 x hx).2.1 (y t)
    have hxy := isA5_comp x y hx hy
    have hd1 : classifyingA5.map (faceHom 1 ⟨1, by omega⟩) (mkBA5Simplex2 x y hx hy) =
        mkBA5Simplex1 (permComp x y) (permInv5 (permComp x y)) hxy
          (hinv_a5 _ hxy).1 (hinv_a5 _ hxy).2.1 (hinv_a5 _ hxy).2.2 := by
      apply ba5Simplex1_eq_of_01; rfl
    have hd2 : classifyingA5.map (faceHom 1 ⟨2, by omega⟩) (mkBA5Simplex2 x y hx hy) =
        mkBA5Simplex1 x (permInv5 x) hx (hinv_a5 x hx).1 (hinv_a5 x hx).2.1 (hinv_a5 x hx).2.2 := by
      apply ba5Simplex1_eq_of_01; rfl
    simp only [hd0, hd1, hd2] at h2
    simp at h2
    simp only [φ, hx, hy, hxy, ↓reduceDIte]
    omega
  have hφ0 := isA5_perfect Int 0 Int.add Int.add_assoc Int.add_comm Int.zero_add
    (fun a => ⟨-a, Int.add_right_neg a⟩) φ hφ_hom
  refine ⟨fun _ => 0, fun _ h => False.elim h, ?_⟩
  funext σ
  have h0 : coboundary classifyingA5 0 (fun _ => 0) σ = 0 := by simp [coboundary, finSum]
  rw [h0]
  have hσm := σ.mem ⟨0, by omega⟩ ⟨1, by omega⟩
  have hσ : σ = mkBA5Simplex1 (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)
      (permInv5 (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)) hσm
      (hinv_a5 _ hσm).1 (hinv_a5 _ hσm).2.1 (hinv_a5 _ hσm).2.2 :=
    ba5Simplex1_eq_of_01 rfl
  have hzero := hφ0 (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) hσm
  simp only [φ, hσm, ↓reduceDIte] at hzero
  rw [hσ]
  exact hzero.symm

private def listSum (L : List (Fin 5 → Fin 5)) (f : (Fin 5 → Fin 5) → Int) : Int :=
  L.foldr (fun x acc => f x + acc) 0

private lemma listSum_add (L : List (Fin 5 → Fin 5)) (f g : (Fin 5 → Fin 5) → Int) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [listSum, List.foldr_cons] at ih ⊢; omega

private lemma listSum_const (L : List (Fin 5 → Fin 5)) (c : Int) :
    listSum L (fun _ => c) = Int.ofNat L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons a t ih =>
      simp only [listSum, List.foldr_cons, List.length_cons] at ih ⊢
      rw [ih]
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega

private lemma listSum_perm {L₁ L₂ : List (Fin 5 → Fin 5)}
    (hnd1 : L₁.Nodup) (hnd2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂)
    (f : (Fin 5 → Fin 5) → Int) :
    listSum L₁ f = listSum L₂ f := by
  -- Prove by induction on L₁ using list erase
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons b t => exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a t ih =>
      have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
      have hsplit : ∀ (M : List (Fin 5 → Fin 5)), a ∈ M → M.Nodup →
          listSum M f = f a + listSum (M.erase a) f ∧
          (M.erase a).Nodup ∧ ∀ x, x ∈ M.erase a ↔ x ∈ M ∧ x ≠ a := by
        intro M haM hndM
        induction M with
        | nil => exact absurd haM List.not_mem_nil
        | cons b rest ihm =>
            rw [List.nodup_cons] at hndM
            by_cases hab : a = b
            · subst hab
              simp only [List.erase_cons_head, listSum, List.foldr_cons]
              refine ⟨trivial, hndM.2, fun x => ⟨fun hx => ⟨List.mem_cons_of_mem _ hx, fun h => hndM.1 (h ▸ hx)⟩,
                fun ⟨hx, hne⟩ => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact absurd rfl hne
                  · exact hx'⟩⟩
            · have ha_rest : a ∈ rest := by
                rcases List.mem_cons.mp haM with rfl | hr
                · exact absurd rfl hab
                · exact hr
              have hbeq : (b == a) = false := beq_false_of_ne (Ne.symm hab)
              have hcons : (b :: rest).erase a = b :: rest.erase a := by
                simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
              rw [hcons]
              have hr := ihm ha_rest hndM.2
              refine ⟨by change f b + listSum rest f = f a + (f b + listSum (rest.erase a) f); rw [hr.1]; omega,
                List.nodup_cons.mpr ⟨fun h => hndM.1 ((hr.2.2 b).mp h).1, hr.2.1⟩,
                fun x => ?_⟩
              simp only [List.mem_cons, hr.2.2]
              constructor
              · rintro (rfl | ⟨hx, hne⟩)
                · exact ⟨Or.inl rfl, Ne.symm hab⟩
                · exact ⟨Or.inr hx, hne⟩
              · rintro ⟨rfl | hx, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hne⟩
      have hs := hsplit L₂ ha2 hnd2
      rw [List.nodup_cons] at hnd1
      rw [hs.1]
      change f a + listSum t f = f a + listSum (L₂.erase a) f
      congr 1
      apply ih hnd1.2 hs.2.1
      intro x
      rw [hs.2.2, ← hiff x, List.mem_cons]
      constructor
      · intro hx; exact ⟨Or.inr hx, fun h => hnd1.1 (h ▸ hx)⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact absurd rfl hne
        · exact hx

private lemma listSum_mul_shift (h : Fin 5 → Fin 5) (hh : IsA5 h) (f : (Fin 5 → Fin 5) → Int) :
    listSum a5List (fun k => f (permComp h k)) = listSum a5List f := by
  -- Map a5List by permComp h
  have hmap_sum : ∀ L : List (Fin 5 → Fin 5),
      listSum (L.map (permComp h)) f = listSum L (fun k => f (permComp h k)) := by
    intro L; induction L with
    | nil => rfl
    | cons a t ih =>
        change f (permComp h a) + listSum (t.map (permComp h)) f =
          f (permComp h a) + listSum t (fun k => f (permComp h k))
        rw [ih]
  rw [← hmap_sum]
  rcases isA5_inv h hh with ⟨hinv, hhinv, hhl, hhr⟩
  have hinj : ∀ x y, permComp h x = permComp h y → x = y := fun x y hxy => by
    funext t
    have := congrArg hinv (congrFun hxy t)
    simp only [permComp, hhl] at this
    exact this
  have hnd : (a5List.map (permComp h)).Nodup := by
    have hgen : ∀ L : List (Fin 5 → Fin 5), L.Nodup → (L.map (permComp h)).Nodup := by
      intro L hL; induction L with
      | nil => exact List.nodup_nil
      | cons a t ih =>
          simp only [List.map_cons, List.nodup_cons] at hL ⊢
          refine ⟨fun hmem => ?_, ih hL.2⟩
          rcases List.mem_map.mp hmem with ⟨b, hb, hab⟩
          exact hL.1 (hinj b a hab ▸ hb)
    exact hgen a5List a5List_nodup
  apply listSum_perm hnd a5List_nodup
  intro x
  rw [List.mem_map, mem_a5List_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact isA5_comp h y hh ((mem_a5List_iff _).mp hy)
  · intro hx
    refine ⟨permComp hinv x, (mem_a5List_iff _).mpr (isA5_comp hinv x hhinv hx), ?_⟩
    funext t; simp [permComp, hhr]

private lemma h2_BA5 (c : classifyingA5.obj 2 → Int) (hc : IsNormCochain classifyingA5 2 c)
    (hcoc : coboundary classifyingA5 2 c = fun _ => 0) :
    ∃ b : classifyingA5.obj 1 → Int, IsNormCochain classifyingA5 1 b ∧
      coboundary classifyingA5 1 b = c := by
  classical
  let c2 : (Fin 5 → Fin 5) → (Fin 5 → Fin 5) → Int := fun g h =>
    if hg : IsA5 g then if hh : IsA5 h then c (mkBA5Simplex2 g h hg hh) else 0 else 0
  let S : (Fin 5 → Fin 5) → Int := fun g => listSum a5List (fun k => c2 g k)
  -- Key identity: S(h) - S(g*h) + S(g) = 60 * c2(g, h)
  have havg : ∀ g h, IsA5 g → IsA5 h → S h - S (permComp g h) + S g = 60 * c2 g h := by
    intro g h hg hh
    have hcoc_eq : ∀ k, IsA5 k →
        c2 h k - c2 (permComp g h) k + c2 g (permComp h k) = c2 g h := by
      intro k hk
      have h3 := congrFun hcoc (mkBA5Simplex3 g h k hg hh hk)
      simp only [coboundary, finSum, altSign] at h3
      have hinv_ok : ∀ a, IsA5 a → ∀ x, permInv5 a (a x) = x := fun a ha x => by
        have hall : a5List.all (fun u => perm5Eq (permComp (permInv5 u) u) permId) = true := by decide
        exact congrFun ((perm5Eq_iff _ _).mp (List.all_eq_true.mp hall a ((mem_a5List_iff _).mpr ha))) x
      have hd0 : classifyingA5.map (faceHom 2 ⟨0, by omega⟩) (mkBA5Simplex3 g h k hg hh hk) =
          mkBA5Simplex2 h k hh hk := by
        apply ba5Simplex2_eq_of_01_12
        · funext x; exact hinv_ok g hg (h x)
        · funext x
          change permInv5 h (permInv5 g (g (h (k x)))) = permInv5 h (h (k x))
          rw [hinv_ok g hg]
      have hd1 : classifyingA5.map (faceHom 2 ⟨1, by omega⟩) (mkBA5Simplex3 g h k hg hh hk) =
          mkBA5Simplex2 (permComp g h) k (isA5_comp g h hg hh) hk := by
        apply ba5Simplex2_eq_of_01_12
        · rfl
        · funext x
          change permInv5 h (permInv5 g (g (h (k x)))) = permInv5 (permComp g h) (g (h (k x)))
          rw [hinv_ok g hg, hinv_ok h hh]
          exact (hinv_ok (permComp g h) (isA5_comp g h hg hh) (k x)).symm
      have hd2 : classifyingA5.map (faceHom 2 ⟨2, by omega⟩) (mkBA5Simplex3 g h k hg hh hk) =
          mkBA5Simplex2 g (permComp h k) hg (isA5_comp h k hh hk) := by
        apply ba5Simplex2_eq_of_01_12
        · rfl
        · rfl
      have hd3 : classifyingA5.map (faceHom 2 ⟨3, by omega⟩) (mkBA5Simplex3 g h k hg hh hk) =
          mkBA5Simplex2 g h hg hh := by
        apply ba5Simplex2_eq_of_01_12 <;> rfl
      simp only [hd0, hd1, hd2, hd3] at h3
      simp at h3
      simp only [c2, hg, hh, hk, isA5_comp g h hg hh, isA5_comp h k hh hk, ↓reduceDIte]
      omega
    have hshift : S g = listSum a5List (fun k => c2 g (permComp h k)) :=
      (listSum_mul_shift h hh (fun k => c2 g k)).symm
    have hsum : listSum a5List (fun k => c2 h k - c2 (permComp g h) k + c2 g (permComp h k)) =
        listSum a5List (fun _ => c2 g h) := by
      have hgen : ∀ L : List (Fin 5 → Fin 5), (∀ k ∈ L, IsA5 k) →
          listSum L (fun k => c2 h k - c2 (permComp g h) k + c2 g (permComp h k)) =
          listSum L (fun _ => c2 g h) := by
        intro L hL; induction L with
        | nil => rfl
        | cons a t ih =>
            change (c2 h a - c2 (permComp g h) a + c2 g (permComp h a)) +
                listSum t (fun k => c2 h k - c2 (permComp g h) k + c2 g (permComp h k)) =
              c2 g h + listSum t (fun _ => c2 g h)
            rw [hcoc_eq a (hL a (List.mem_cons_self ..)), ih (fun k hk => hL k (List.mem_cons_of_mem _ hk))]
      exact hgen a5List (fun k hk => (mem_a5List_iff _).mp hk)
    rw [listSum_const, a5List_length] at hsum
    have hsplit : listSum a5List (fun k => c2 h k - c2 (permComp g h) k + c2 g (permComp h k)) =
        S h - S (permComp g h) + listSum a5List (fun k => c2 g (permComp h k)) := by
      have hneg : ∀ L f, listSum L (fun k => -f k) = -listSum L f := by
        intro L f; induction L with | nil => rfl | cons a t ih => simp only [listSum, List.foldr_cons] at ih ⊢; omega
      have h1 : listSum a5List (fun k => c2 h k - c2 (permComp g h) k + c2 g (permComp h k)) =
          listSum a5List (fun k => c2 h k + -c2 (permComp g h) k) +
          listSum a5List (fun k => c2 g (permComp h k)) := by
        rw [← listSum_add]; congr 1
      rw [h1, listSum_add, hneg]
      change S h + -S (permComp g h) + _ = S h - S (permComp g h) + _
      omega
    rw [hsplit, ← hshift] at hsum
    exact hsum
  -- Therefore g ↦ S(g) mod 60 is a homomorphism A₅ → Fin 60, hence 0 by perfection!
  have hmod : ∀ g, IsA5 g → S g % 60 = 0 := by
    let φ : (Fin 5 → Fin 5) → Fin 60 := fun g => ⟨(S g % 60).toNat, by omega⟩
    let add60 : Fin 60 → Fin 60 → Fin 60 := fun a b => ⟨(a.val + b.val) % 60, by omega⟩
    have hφ_hom : ∀ x y, IsA5 x → IsA5 y → φ (permComp x y) = add60 (φ x) (φ y) := by
      intro x y hx hy
      have ha := havg x y hx hy
      ext
      simp only [φ, add60]
      omega
    have htriv := isA5_perfect (Fin 60) ⟨0, by omega⟩ add60
      (fun a b c => by ext; simp [add60]; omega)
      (fun a b => by ext; simp [add60]; omega)
      (fun a => by ext; simp [add60])
      (fun a => ⟨⟨(60 - a.val) % 60, by omega⟩, by ext; simp [add60]⟩)
      φ hφ_hom
    intro g hg
    have h1 := congrArg Fin.val (htriv g hg)
    simp only [φ] at h1
    omega
  -- Define b(σ) = S(σ.cocycle 0 1) / 60
  let b : classifyingA5.obj 1 → Int := fun σ => S (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩) / 60
  have hb_norm : IsNormCochain classifyingA5 1 b := by
    rintro σ ⟨j, τ, rfl⟩
    have hdiag : (classifyingA5.map (degenHom 0 j) τ).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = permId := by
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.2
      simp only [classifyingA5, degenHom, hj0]
      exact τ.diag _
    simp only [b, hdiag]
    have hS0 : S permId = 0 := by
      have hgen : ∀ L : List (Fin 5 → Fin 5), (∀ k ∈ L, IsA5 k) →
          listSum L (fun k => c2 permId k) = 0 := by
        intro L hL; induction L with
        | nil => rfl
        | cons a t ih =>
            change c2 permId a + listSum t (fun k => c2 permId k) = 0
            have ha := hL a (List.mem_cons_self ..)
            have hdeg : IsDegenerate classifyingA5 2 (mkBA5Simplex2 permId a isA5_permId ha) := by
              have hinv_a := isA5_inv a ha
              rcases hinv_a with ⟨ainv, hainv, hal, har⟩
              refine ⟨⟨0, by omega⟩, mkBA5Simplex1 a ainv ha hainv hal har, ?_⟩
              apply ba5Simplex2_eq_of_01_12
              · rfl
              · have hpid : permInv5 permId = permId := by decide
                funext x
                change a x = permInv5 permId (a x)
                rw [hpid]; rfl
            have hc0 : c2 permId a = 0 := by
              simp only [c2, isA5_permId, ha, ↓reduceDIte]
              exact hc _ hdeg
            rw [hc0, ih (fun k hk => hL k (List.mem_cons_of_mem _ hk)), Int.zero_add]
      exact hgen a5List (fun k hk => (mem_a5List_iff _).mp hk)
    rw [hS0]; rfl
  refine ⟨b, hb_norm, ?_⟩
  funext σ
  let g := σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
  let h := σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩
  have hg : IsA5 g := σ.mem _ _
  have hh : IsA5 h := σ.mem _ _
  have hσ : σ = mkBA5Simplex2 g h hg hh := ba5Simplex2_eq_of_01_12 rfl (by
    funext x
    have hall : a5List.all (fun u => perm5Eq (permComp (permInv5 u) u) permId) = true := by decide
    exact (congrFun ((perm5Eq_iff _ _).mp (List.all_eq_true.mp hall g ((mem_a5List_iff _).mpr hg))) (h x)).symm)
  have ha := havg g h hg hh
  have hm1 := hmod g hg
  have hm2 := hmod h hh
  have hm3 := hmod (permComp g h) (isA5_comp g h hg hh)
  simp only [coboundary, finSum, altSign, b]
  have hf0 : (classifyingA5.map (faceHom 1 ⟨0, by omega⟩) σ).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = h := rfl
  have hf1 : (classifyingA5.map (faceHom 1 ⟨1, by omega⟩) σ).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = permComp g h :=
    (σ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).symm
  have hf2 : (classifyingA5.map (faceHom 1 ⟨2, by omega⟩) σ).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = g := rfl
  rw [hf0, hf1, hf2]
  have hc2_eq : c2 g h = c σ := by
    simp only [c2, hg, hh, ↓reduceDIte, ← hσ]
  rw [hc2_eq] at ha
  simp only [↓reduceIte, Int.one_mul, Int.zero_add]
  have h1mod : ¬ (1 % 2 = 0) := by omega
  simp only [h1mod, ↓reduceIte, Int.one_mul, Int.neg_mul]
  omega

private lemma normCochain_circle_zero (n : Nat) (hn : n ≥ 2) (c : circleSSet.obj n → Int)
    (hc : IsNormCochain circleSSet n c) : c = fun _ => 0 := by
  funext k
  cases n with
  | zero => omega
  | succ m =>
      have hm : m ≥ 1 := by omega
      apply hc k
      by_cases hk0 : k.val = 0
      · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
        apply Fin.ext; simp [circleSSet, circleMap, hk0]
      · by_cases hk1 : k.val = 1
        · have hm1 : 1 < m + 1 := by omega
          refine ⟨⟨1, hm1⟩, ⟨1, hm1⟩, ?_⟩
          have hcm : circleMap (degenHom m ⟨1, hm1⟩) ⟨1, hm1⟩ = k := by
            apply circleMap_eq_of_jump (degenHom m ⟨1, hm1⟩) ⟨1, hm1⟩ k (by dsimp; omega)
            · intro j hj
              have hj0 : j.val = 0 := by omega
              simp [degenHom, hj0]
            · simp [degenHom, hk1]
          exact hcm
        · have hklt : k.val - 1 < m + 1 := by have := k.2; omega
          refine ⟨⟨0, by omega⟩, ⟨k.val - 1, hklt⟩, ?_⟩
          have hcm : circleMap (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, hklt⟩ = k := by
            apply circleMap_eq_of_jump (degenHom m ⟨0, by omega⟩) ⟨k.val - 1, hklt⟩ k (by dsimp; omega)
            · intro j hj
              simp only [degenHom]
              by_cases hj0 : j.val ≤ 0 <;> simp [hj0] <;> omega
            · simp only [degenHom]
              have hnot : ¬ (k.val ≤ 0) := by omega
              simp [hnot]
          exact hcm

/-! ### 4. Strict dg-algebra quasi-isomorphism collapse in `Ho(dgAlg_ℤ)` -/

-- Linear section theorem for a submodule P of (α → Int) mapped linearly into (Fin k → Int)
private lemma exists_linear_section {α : Type}
    (P : (α → Int) → Prop)
    (hP0 : P (fun _ => 0))
    (hPadd : ∀ x y, P x → P y → P (fun a => x a + y a))
    (hPneg : ∀ x, P x → P (fun a => -x a))
    (hPsmul : ∀ c x, P x → P (fun a => c * x a))
    (k : Nat) (f : (α → Int) → (Fin k → Int))
    (hf0 : f (fun _ => 0) = fun _ => 0)
    (hfadd : ∀ x y, P x → P y → f (fun a => x a + y a) = fun i => f x i + f y i)
    (hfneg : ∀ x, P x → f (fun a => -x a) = fun i => -f x i)
    (hfsmul : ∀ c x, P x → f (fun a => c * x a) = fun i => c * f x i) :
    ∃ Q : (α → Int) → Prop,
      Q (fun _ => 0) ∧
      (∀ x y, Q x → Q y → Q (fun a => x a + y a)) ∧
      (∀ x, Q x → Q (fun a => -x a)) ∧
      (∀ c x, Q x → Q (fun a => c * x a)) ∧
      (∀ x, Q x → P x) ∧
      (∀ x, P x → ∃ y, Q y ∧ f y = f x) ∧
      (∀ x, Q x → f x = (fun _ => 0) → x = fun _ => 0) := by
  induction k generalizing P with
  | zero =>
      refine ⟨fun x => x = fun _ => 0, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy; subst hx; subst hy; funext a; rfl
      · intro x hx; subst hx; funext a; rfl
      · intro c x hx; subst hx; funext a; exact Int.mul_zero c
      · intro x hx; subst hx; exact hP0
      · intro x _; refine ⟨fun _ => 0, rfl, ?_⟩; funext i; exact Fin.elim0 i
      · intro x hx _; exact hx
  | succ k ih =>
      let f' : (α → Int) → (Fin k → Int) := fun x i => f x ⟨i.val, by omega⟩
      let last : (α → Int) → Int := fun x => f x ⟨k, by omega⟩
      by_cases hall : ∀ x, P x → last x = 0
      · -- Last coordinate is identically 0 on P: just apply IH to f'!
        rcases ih P hP0 hPadd hPneg hPsmul f'
          (by funext i; exact congrFun hf0 _)
          (fun x y hx hy => by funext i; exact congrFun (hfadd x y hx hy) _)
          (fun x hx => by funext i; exact congrFun (hfneg x hx) _)
          (fun c x hx => by funext i; exact congrFun (hfsmul c x hx) _) with
          ⟨Q, hQ0, hQadd, hQneg, hQsmul, hQP, hQsurj, hQinj⟩
        refine ⟨Q, hQ0, hQadd, hQneg, hQsmul, hQP, ?_, ?_⟩
        · intro x hx
          rcases hQsurj x hx with ⟨y, hQy, hfy⟩
          refine ⟨y, hQy, ?_⟩
          funext i
          by_cases hik : i.val < k
          · exact congrFun hfy ⟨i.val, hik⟩
          · have hi : i = ⟨k, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
            rw [hi]
            exact (hall y (hQP y hQy)).trans (hall x hx).symm
        · intro x hQx hfx
          exact hQinj x hQx (by funext i; exact congrFun hfx ⟨i.val, by omega⟩)
      · -- There is some x with P x and last x ≠ 0, hence some positive value in ℕ
        have hex_pos : ∃ d : Nat, d > 0 ∧ ∃ x, P x ∧ last x = (d : Int) := by
          have hex : ∃ x, P x ∧ last x ≠ 0 := by
            apply Classical.byContradiction
            intro hnone
            apply hall; intro x hx
            apply Classical.byContradiction
            intro hne; exact hnone ⟨x, hx, hne⟩
          rcases hex with ⟨x, hx, hne⟩
          by_cases hpos : 0 < last x
          · exact ⟨(last x).toNat, by omega, x, hx, by omega⟩
          · refine ⟨(-last x).toNat, by omega, fun a => -x a, hPneg x hx, ?_⟩
            have h1 : last (fun a => -x a) = -last x := congrFun (hfneg x hx) ⟨k, by omega⟩
            rw [h1]; omega
        -- Well-ordering on ℕ gives a minimal positive d
        have hmin : ∃ d : Nat, d > 0 ∧ (∃ x, P x ∧ last x = (d : Int)) ∧
            ∀ d' : Nat, d' > 0 → (∃ x, P x ∧ last x = (d' : Int)) → d ≤ d' := by
          rcases hex_pos with ⟨d₀, hd₀, hx₀⟩
          -- Strong induction on d₀
          have hwo : ∀ n : Nat, (n > 0 ∧ ∃ x, P x ∧ last x = (n : Int)) →
              ∃ d : Nat, d > 0 ∧ (∃ x, P x ∧ last x = (d : Int)) ∧
                ∀ d' : Nat, d' > 0 → (∃ x, P x ∧ last x = (d' : Int)) → d ≤ d' := by
            intro n
            induction n using Nat.strongRecOn with
            | ind n ih_n =>
                intro hn
                by_cases hle : ∀ d' : Nat, d' > 0 → (∃ x, P x ∧ last x = (d' : Int)) → n ≤ d'
                · exact ⟨n, hn.1, hn.2, hle⟩
                · have hex_lt : ∃ d' : Nat, d' < n ∧ d' > 0 ∧ ∃ x, P x ∧ last x = (d' : Int) := by
                    apply Classical.byContradiction
                    intro hnone
                    apply hle; intro d' hd' hxd'
                    apply Classical.byContradiction
                    intro hlt; exact hnone ⟨d', by omega, hd', hxd'⟩
                  rcases hex_lt with ⟨d', hd'lt, hd'pos, hxd'⟩
                  exact ih_n d' hd'lt ⟨hd'pos, hxd'⟩
          exact hwo d₀ ⟨hd₀, hx₀⟩
        rcases hmin with ⟨d, hd_pos, ⟨x₀, hx₀P, hx₀_last⟩, hd_min⟩
        have hd_div : ∀ x, P x → last x % (d : Int) = 0 := by
          intro x hx
          apply Classical.byContradiction
          intro hne
          let q := last x / (d : Int)
          let r := last x % (d : Int)
          let y : α → Int := fun a => x a + (-q) * x₀ a
          have hyP : P y := hPadd x _ hx (hPsmul (-q) x₀ hx₀P)
          have hylast : last y = r := by
            have h1 := congrFun (hfadd x (fun a => (-q) * x₀ a) hx (hPsmul (-q) x₀ hx₀P)) ⟨k, by omega⟩
            have h2 := congrFun (hfsmul (-q) x₀ hx₀P) ⟨k, by omega⟩
            change last y = r
            simp only [last] at h1 h2 hx₀_last ⊢
            rw [h1, h2, hx₀_last]
            have hdiv : (d : Int) * q + r = last x := by
              simp only [q, r, Int.emod_def]; omega
            have hfxk : f x ⟨k, by omega⟩ = last x := rfl
            rw [hfxk, Int.neg_mul, Int.mul_comm q]; omega
          have hr_pos : 0 < r := by
            have hd0 : (d : Int) ≠ 0 := by omega
            have hge : 0 ≤ r := Int.emod_nonneg (last x) hd0
            omega
          have hr_lt : r < (d : Int) := Int.emod_lt_of_pos (last x) (by omega)
          have hle := hd_min r.toNat (by omega) ⟨y, hyP, by rw [hylast]; omega⟩
          omega
        -- Apply IH to P' = {x | P x ∧ last x = 0}
        let P' : (α → Int) → Prop := fun x => P x ∧ last x = 0
        have hP'0 : P' (fun _ => 0) := ⟨hP0, congrFun hf0 ⟨k, by omega⟩⟩
        have hP'add : ∀ x y, P' x → P' y → P' (fun a => x a + y a) := fun x y hx hy =>
          ⟨hPadd x y hx.1 hy.1, by
            have := congrFun (hfadd x y hx.1 hy.1) ⟨k, by omega⟩
            have hx2 : f x ⟨k, by omega⟩ = 0 := hx.2
            have hy2 : f y ⟨k, by omega⟩ = 0 := hy.2
            change f (fun a => x a + y a) ⟨k, by omega⟩ = 0
            rw [this, hx2, hy2]; rfl⟩
        have hP'neg : ∀ x, P' x → P' (fun a => -x a) := fun x hx =>
          ⟨hPneg x hx.1, by
            have := congrFun (hfneg x hx.1) ⟨k, by omega⟩
            have hx2 : f x ⟨k, by omega⟩ = 0 := hx.2
            change f (fun a => -x a) ⟨k, by omega⟩ = 0
            rw [this, hx2]; rfl⟩
        have hP'smul : ∀ c x, P' x → P' (fun a => c * x a) := fun c x hx =>
          ⟨hPsmul c x hx.1, by
            have := congrFun (hfsmul c x hx.1) ⟨k, by omega⟩
            have hx2 : f x ⟨k, by omega⟩ = 0 := hx.2
            change f (fun a => c * x a) ⟨k, by omega⟩ = 0
            rw [this, hx2, Int.mul_zero]⟩
        rcases ih P' hP'0 hP'add hP'neg hP'smul f'
          (by funext i; exact congrFun hf0 _)
          (fun x y hx hy => by funext i; exact congrFun (hfadd x y hx.1 hy.1) _)
          (fun x hx => by funext i; exact congrFun (hfneg x hx.1) _)
          (fun c x hx => by funext i; exact congrFun (hfsmul c x hx.1) _) with
          ⟨Q', hQ'0, hQ'add, hQ'neg, hQ'smul, hQ'P', hQ'surj, hQ'inj⟩
        -- Define Q x := ∃ (c : Int) (y : α → Int), Q' y ∧ x = fun a => c * x₀ a + y a
        let Q : (α → Int) → Prop := fun x => ∃ (c : Int) (y : α → Int), Q' y ∧ x = fun a => c * x₀ a + y a
        refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨0, fun _ => 0, hQ'0, by funext a; simp⟩
        · rintro x₁ x₂ ⟨c₁, y₁, hy₁, rfl⟩ ⟨c₂, y₂, hy₂, rfl⟩
          refine ⟨c₁ + c₂, fun a => y₁ a + y₂ a, hQ'add y₁ y₂ hy₁ hy₂, ?_⟩
          funext a; dsimp; rw [Int.add_mul]; omega
        · rintro x ⟨c, y, hy, rfl⟩
          refine ⟨-c, fun a => -y a, hQ'neg y hy, ?_⟩
          funext a; dsimp; rw [Int.neg_mul]; omega
        · rintro s x ⟨c, y, hy, rfl⟩
          refine ⟨s * c, fun a => s * y a, hQ'smul s y hy, ?_⟩
          funext a; dsimp; rw [Int.mul_add, Int.mul_assoc]
        · rintro x ⟨c, y, hy, rfl⟩
          exact hPadd _ _ (hPsmul c x₀ hx₀P) (hQ'P' y hy).1
        · intro x hx
          let c := last x / (d : Int)
          let z : α → Int := fun a => x a + (-c) * x₀ a
          have hzP' : P' z := by
            refine ⟨hPadd x _ hx (hPsmul (-c) x₀ hx₀P), ?_⟩
            have h1 := congrFun (hfadd x (fun a => (-c) * x₀ a) hx (hPsmul (-c) x₀ hx₀P)) ⟨k, by omega⟩
            have h2 := congrFun (hfsmul (-c) x₀ hx₀P) ⟨k, by omega⟩
            change last z = 0
            simp only [last] at h1 h2 hx₀_last ⊢
            rw [h1, h2, hx₀_last]
            have hdiv : c * (d : Int) + last x % (d : Int) = last x := by
              simp only [c, Int.emod_def, Int.mul_comm]; omega
            have hmod := hd_div x hx
            simp only [c, last] at hdiv hmod ⊢
            rw [Int.neg_mul]; omega
          rcases hQ'surj z hzP' with ⟨y, hQy, hfy⟩
          refine ⟨fun a => c * x₀ a + y a, ⟨c, y, hQy, rfl⟩, ?_⟩
          have hadd_f := hfadd (fun a => c * x₀ a) y (hPsmul c x₀ hx₀P) (hQ'P' y hQy).1
          have hsmul_f := hfsmul c x₀ hx₀P
          have hz_f := hfadd x (fun a => (-c) * x₀ a) hx (hPsmul (-c) x₀ hx₀P)
          have hneg_f := hfsmul (-c) x₀ hx₀P
          funext i
          rw [congrFun hadd_f i, congrFun hsmul_f i]
          by_cases hik : i.val < k
          · have h1 := congrFun hfy ⟨i.val, hik⟩
            simp only [f'] at h1
            have h2 := congrFun hz_f ⟨i.val, by omega⟩
            have h3 := congrFun hneg_f ⟨i.val, by omega⟩
            have hi' : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
            rw [hi'] at h1 h2 h3
            rw [h1, h2, h3, Int.neg_mul]; omega
          · have hi : i = ⟨k, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
            rw [hi]
            have hy0 : f y ⟨k, by omega⟩ = 0 := (hQ'P' y hQy).2
            rw [hy0, Int.add_zero]
            change c * last x₀ = last x
            rw [hx₀_last]
            have hdiv : c * (d : Int) + last x % (d : Int) = last x := by
              simp only [c, Int.emod_def, Int.mul_comm]; omega
            have hmod := hd_div x hx
            omega
        · rintro x ⟨c, y, hy, rfl⟩ hfx
          have hadd_f := hfadd (fun a => c * x₀ a) y (hPsmul c x₀ hx₀P) (hQ'P' y hy).1
          have hsmul_f := hfsmul c x₀ hx₀P
          have hlast0 : f (fun a => c * x₀ a + y a) ⟨k, by omega⟩ = 0 := congrFun hfx ⟨k, by omega⟩
          have hy_last : f y ⟨k, by omega⟩ = 0 := (hQ'P' y hy).2
          rw [congrFun hadd_f ⟨k, by omega⟩, congrFun hsmul_f ⟨k, by omega⟩, hy_last,
              Int.add_zero] at hlast0
          have hc0 : c = 0 := by
            change c * last x₀ = 0 at hlast0
            rw [hx₀_last] at hlast0
            have hne : (d : Int) ≠ 0 := by omega
            rcases Int.mul_eq_zero.mp hlast0 with h | h
            · exact h
            · exact absurd h hne
          subst hc0
          have hy0 : y = fun _ => 0 := by
            apply hQ'inj y hy
            funext i
            have hi := congrFun hfx ⟨i.val, by omega⟩
            rw [congrFun hadd_f ⟨i.val, by omega⟩, congrFun hsmul_f ⟨i.val, by omega⟩,
                Int.zero_mul, Int.zero_add] at hi
            exact hi
          subst hy0
          funext a; simp

-- BA5Simplex 3 embeds injectively into Fin (60 * 60 * 60) via its 3 adjacent edges (01, 12, 23)
private def a5Index (g : Fin 5 → Fin 5) : Fin 60 :=
  match a5List.idxOf? g with
  | some idx => if h : idx < 60 then ⟨idx, h⟩ else ⟨0, by omega⟩
  | none => ⟨0, by omega⟩

private lemma a5List_get_a5Index (g : Fin 5 → Fin 5) (hg : IsA5 g) :
    a5List[(a5Index g).val]'(by rw [a5List_length]; exact (a5Index g).2) = g := by
  have hall : a5List.all (fun x =>
      perm5Eq (a5List[(a5Index x).val]'(by rw [a5List_length]; exact (a5Index x).2)) x) = true := by
    decide
  exact (perm5Eq_iff _ _).mp (List.all_eq_true.mp hall g ((mem_a5List_iff _).mpr hg))

private lemma a5Index_inj {g₁ g₂ : Fin 5 → Fin 5} (h1 : IsA5 g₁) (h2 : IsA5 g₂)
    (heq : a5Index g₁ = a5Index g₂) : g₁ = g₂ := by
  have := congrArg (fun idx : Fin 60 => a5List[idx.val]'(by rw [a5List_length]; exact idx.2)) heq
  rw [a5List_get_a5Index g₁ h1, a5List_get_a5Index g₂ h2] at this
  exact this

private def ba5Simplex3ToFin (σ : BA5Simplex 3) : Fin (60 * 60 * 60) :=
  let i1 := a5Index (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)
  let i2 := a5Index (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)
  let i3 := a5Index (σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)
  ⟨i1.val * 3600 + i2.val * 60 + i3.val, by omega⟩

private lemma ba5Simplex3ToFin_inj {σ τ : BA5Simplex 3}
    (h : ba5Simplex3ToFin σ = ba5Simplex3ToFin τ) : σ = τ := by
  have hval := congrArg Fin.val h
  simp only [ba5Simplex3ToFin] at hval
  have h01 : σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    a5Index_inj (σ.mem _ _) (τ.mem _ _) (Fin.ext (by omega))
  have h12 : σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ = τ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ :=
    a5Index_inj (σ.mem _ _) (τ.mem _ _) (Fin.ext (by omega))
  have h23 : σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩ = τ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩ :=
    a5Index_inj (σ.mem _ _) (τ.mem _ _) (Fin.ext (by omega))
  have h02 : σ.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ := by
    rw [← σ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩,
        ← τ.comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h01, h12]
  have h13 : σ.cocycle ⟨1, by omega⟩ ⟨3, by omega⟩ = τ.cocycle ⟨1, by omega⟩ ⟨3, by omega⟩ := by
    rw [← σ.comp ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩,
        ← τ.comp ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩, h12, h23]
  have h03 : σ.cocycle ⟨0, by omega⟩ ⟨3, by omega⟩ = τ.cocycle ⟨0, by omega⟩ ⟨3, by omega⟩ := by
    rw [← σ.comp ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩,
        ← τ.comp ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩, h02, h23]
  have hinv : ∀ (a b : Fin 4), σ.cocycle a b = τ.cocycle a b → σ.cocycle b a = τ.cocycle b a := by
    intro a b hab; funext x
    have h1 := congrFun (σ.comp b a b) (τ.cocycle b a x); rw [σ.diag] at h1
    have h2 := congrFun (τ.comp a b a) x; rw [τ.diag] at h2
    simp only [permComp, permId] at h1 h2; rw [hab, h2] at h1; exact h1
  cases σ with | mk sc sm sd scomp =>
  cases τ with | mk tc tm td tcomp =>
  congr 1; funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rw [sd, td]
  | 0, 1 => exact h01
  | 1, 2 => exact h12
  | 2, 3 => exact h23
  | 0, 2 => exact h02
  | 1, 3 => exact h13
  | 0, 3 => exact h03
  | 1, 0 => exact hinv ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  | 2, 1 => exact hinv ⟨1, by omega⟩ ⟨2, by omega⟩ h12
  | 3, 2 => exact hinv ⟨2, by omega⟩ ⟨3, by omega⟩ h23
  | 2, 0 => exact hinv ⟨0, by omega⟩ ⟨2, by omega⟩ h02
  | 3, 1 => exact hinv ⟨1, by omega⟩ ⟨3, by omega⟩ h13
  | 3, 0 => exact hinv ⟨0, by omega⟩ ⟨3, by omega⟩ h03

private def finToBA5Simplex3 (idx : Fin (60 * 60 * 60)) : BA5Simplex 3 :=
  let i1 := idx.val / 3600
  let i2 := (idx.val % 3600) / 60
  let i3 := idx.val % 60
  let g1 := a5List[i1]'(by rw [a5List_length]; omega)
  let g2 := a5List[i2]'(by rw [a5List_length]; omega)
  let g3 := a5List[i3]'(by rw [a5List_length]; omega)
  mkBA5Simplex3 g1 g2 g3
    ((mem_a5List_iff _).mp (List.getElem_mem ..))
    ((mem_a5List_iff _).mp (List.getElem_mem ..))
    ((mem_a5List_iff _).mp (List.getElem_mem ..))

private lemma finToBA5Simplex3_left_inv (σ : BA5Simplex 3) :
    finToBA5Simplex3 (ba5Simplex3ToFin σ) = σ := by
  apply ba5Simplex3ToFin_inj
  have hinv_ok : ∀ a, IsA5 a → ∀ x, permInv5 a (a x) = x := fun a ha x => by
    have hall : a5List.all (fun u => perm5Eq (permComp (permInv5 u) u) permId) = true := by decide
    exact congrFun ((perm5Eq_iff _ _).mp (List.all_eq_true.mp hall a ((mem_a5List_iff _).mpr ha))) x
  let i1 := a5Index (σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)
  let i2 := a5Index (σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)
  let i3 := a5Index (σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)
  have hd1 : (i1.val * 3600 + i2.val * 60 + i3.val) / 3600 = i1.val := by omega
  have hd2 : (i1.val * 3600 + i2.val * 60 + i3.val) % 3600 / 60 = i2.val := by omega
  have hd3 : (i1.val * 3600 + i2.val * 60 + i3.val) % 60 = i3.val := by omega
  have h01 : (finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ =
      σ.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    change a5List[(i1.val * 3600 + i2.val * 60 + i3.val) / 3600]'(by rw [a5List_length]; omega) = _
    simp only [hd1]
    exact a5List_get_a5Index _ (σ.mem _ _)
  have h12 : (finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ =
      σ.cocycle ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    let g1 := a5List[(i1.val * 3600 + i2.val * 60 + i3.val) / 3600]'(by rw [a5List_length]; omega)
    let g2 := a5List[(i1.val * 3600 + i2.val * 60 + i3.val) % 3600 / 60]'(by rw [a5List_length]; omega)
    funext x
    change permInv5 g1 (g1 (g2 x)) = _
    rw [hinv_ok g1 ((mem_a5List_iff _).mp (List.getElem_mem ..))]
    simp only [g2, hd2]
    exact congrFun (a5List_get_a5Index _ (σ.mem _ _)) x
  have h23 : (finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨2, by omega⟩ ⟨3, by omega⟩ =
      σ.cocycle ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    let g1 := a5List[(i1.val * 3600 + i2.val * 60 + i3.val) / 3600]'(by rw [a5List_length]; omega)
    let g2 := a5List[(i1.val * 3600 + i2.val * 60 + i3.val) % 3600 / 60]'(by rw [a5List_length]; omega)
    let g3 := a5List[(i1.val * 3600 + i2.val * 60 + i3.val) % 60]'(by rw [a5List_length]; omega)
    funext x
    change permInv5 g2 (permInv5 g1 (g1 (g2 (g3 x)))) = _
    rw [hinv_ok g1 ((mem_a5List_iff _).mp (List.getElem_mem ..)),
        hinv_ok g2 ((mem_a5List_iff _).mp (List.getElem_mem ..))]
    simp only [g3, hd3]
    exact congrFun (a5List_get_a5Index _ (σ.mem _ _)) x
  apply Fin.ext
  change (a5Index ((finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩)).val * 3600 +
      (a5Index ((finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨1, by omega⟩ ⟨2, by omega⟩)).val * 60 +
      (a5Index ((finToBA5Simplex3 (ba5Simplex3ToFin σ)).cocycle ⟨2, by omega⟩ ⟨3, by omega⟩)).val =
    i1.val * 3600 + i2.val * 60 + i3.val
  rw [h01, h12, h23]

private def sValid (Q : (classifyingA5.obj 2 → Int) → Prop) :
    (n : Nat) → (classifyingA5.obj n → Int) → Prop
  | 0, c => IsNormCochain classifyingA5 0 c
  | 1, c => c = fun _ => 0
  | 2, c => Q c
  | n + 3, c => IsNormCochain classifyingA5 (n + 3) c

private theorem part4 :
    ∃ (S : DGAlgData) (ι : DGAlgMap S (cochainDGAlgData classifyingA5)),
      IsDGAlg S ∧
      IsDGAlgHom S (cochainDGAlgData classifyingA5) ι ∧
      IsQuasiIso S (cochainDGAlgData classifyingA5) ι ∧
      ∀ g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ (n : Nat) (x : S.carrier n),
        S.valid n x →
        compDGAlgMap (cochainDGAlgMap (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)) ι n x =
        compDGAlgMap (cochainDGAlgMap (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂)) ι n x := by
  have hA := isDGAlg_cochain classifyingA5 isSSet_classifyingA5
  -- Get a submodule Q ⊆ N²(BA₅; ℤ) with d(Q) = d(N²) and Q ∩ Z² = 0!
  let f : (classifyingA5.obj 2 → Int) → (Fin (60 * 60 * 60) → Int) :=
    fun c idx => coboundary classifyingA5 2 c (finToBA5Simplex3 idx)
  rcases exists_linear_section (IsNormCochain classifyingA5 2)
    (hA.1 2) (hA.2.2.1 2) (hA.2.2.2.1 2) (hA.2.2.2.2.1 2)
    (60 * 60 * 60) f
    (by funext idx; simp [f, coboundary, finSum])
    (fun x y hx hy => by funext idx; exact congrFun (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2 x y hx hy) _)
    (fun x hx => by
      funext idx
      have h1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2 (-1) x hx
      have hneg : (fun a => -x a) = (cochainDGAlgData classifyingA5).smul 2 (-1) x := by
        funext a; simp [cochainDGAlgData]
      have h2 := congrFun h1 (finToBA5Simplex3 idx)
      simp only [cochainDGAlgData, Int.neg_mul, Int.one_mul] at h2
      exact h2)
    (fun c x hx => by funext idx; exact congrFun (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2 c x hx) _) with
    ⟨Q, hQ0, hQadd, hQneg, hQsmul, hQnorm, hQsurj, hQinj⟩
  -- Define S as the sub-dg-algebra of N*(BA₅; ℤ) with S⁰ = N⁰, S¹ = {0}, S² = Q, Sⁿ = Nⁿ (n ≥ 3)
  let S : DGAlgData :=
    { carrier := (cochainDGAlgData classifyingA5).carrier
      valid := sValid Q
      zero := (cochainDGAlgData classifyingA5).zero
      add := (cochainDGAlgData classifyingA5).add
      neg := (cochainDGAlgData classifyingA5).neg
      smul := (cochainDGAlgData classifyingA5).smul
      d := (cochainDGAlgData classifyingA5).d
      one := (cochainDGAlgData classifyingA5).one
      mul := (cochainDGAlgData classifyingA5).mul }
  let ι : DGAlgMap S (cochainDGAlgData classifyingA5) := fun _ x => x
  have hS_sub : ∀ n x, S.valid n x → IsNormCochain classifyingA5 n x := by
    intro n x hx
    match n with
    | 0 => exact hx
    | 1 => subst hx; exact hA.1 1
    | 2 => exact hQnorm x hx
    | _ + 3 => exact hx
  have hS_alg : IsDGAlg S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; match n with | 0 => exact hA.1 0 | 1 => rfl | 2 => exact hQ0 | n + 3 => exact hA.1 (n + 3)
    · exact hA.2.1
    · intro n x y hx hy
      match n with
      | 0 => exact hA.2.2.1 0 x y hx hy
      | 1 => subst hx; subst hy; funext σ; rfl
      | 2 => exact hQadd x y hx hy
      | n + 3 => exact hA.2.2.1 (n + 3) x y hx hy
    · intro n x hx
      match n with
      | 0 => exact hA.2.2.2.1 0 x hx
      | 1 => subst hx; funext σ; rfl
      | 2 => exact hQneg x hx
      | n + 3 => exact hA.2.2.2.1 (n + 3) x hx
    · intro n c x hx
      match n with
      | 0 => exact hA.2.2.2.2.1 0 c x hx
      | 1 => subst hx; funext σ; exact Int.mul_zero c
      | 2 => exact hQsmul c x hx
      | n + 3 => exact hA.2.2.2.2.1 (n + 3) c x hx
    · intro n x hx
      match n with
      | 0 =>
          -- d⁰ on BA₅ is 0 because BA₅ has only 1 vertex!
          rcases h0_BA5 x hx (by funext σ; simp [coboundary, finSum, altSign]; rw [ba5Simplex0_eq (classifyingA5.map _ _), ba5Simplex0_eq (classifyingA5.map _ _)]; omega) with ⟨k, rfl⟩
          funext σ; simp [S, cochainDGAlgData, coboundary, finSum, altSign]; omega
      | 1 =>
          subst hx
          have h0 : coboundary classifyingA5 1 (fun _ => 0) = fun _ => 0 := by
            funext σ; simp [coboundary, finSum]
          change Q (coboundary classifyingA5 1 (fun _ => 0))
          rw [h0]; exact hQ0
      | 2 => exact hA.2.2.2.2.2.1 2 x (hQnorm x hx)
      | n + 3 => exact hA.2.2.2.2.2.1 (n + 3) x hx
    · intro p q x y hx hy
      match p, q with
      | 0, 0 => exact hA.2.2.2.2.2.2.1 0 0 x y hx hy
      | 0, 1 => subst hy; funext σ; simp [S, cochainDGAlgData, cup]
      | 1, 0 => subst hx; funext σ; simp [S, cochainDGAlgData, cup]
      | 0, 2 =>
          rcases h0_BA5 x hx (by funext σ; simp [coboundary, finSum, altSign]; rw [ba5Simplex0_eq (classifyingA5.map _ _), ba5Simplex0_eq (classifyingA5.map _ _)]; omega) with ⟨k, rfl⟩
          have heq : cup classifyingA5 (fun _ => k) y = fun σ => k * y σ := by
            funext σ; simp only [cup]
            have hback : backHom 0 2 = idSimplexHom 2 := by apply simplexHom_ext; intro i; simp [backHom, idSimplexHom]
            rw [hback, isSSet_classifyingA5.1]
          change Q (cup classifyingA5 (fun _ => k) y)
          rw [heq]; exact hQsmul k y hy
      | 2, 0 =>
          rcases h0_BA5 y hy (by funext σ; simp [coboundary, finSum, altSign]; rw [ba5Simplex0_eq (classifyingA5.map _ _), ba5Simplex0_eq (classifyingA5.map _ _)]; omega) with ⟨k, rfl⟩
          have heq : cup classifyingA5 (p := 2) (q := 0) x (fun _ => k) = fun σ => k * x σ := by
            funext σ; simp only [cup]
            have hfront : frontHom 2 0 = idSimplexHom 2 := by apply simplexHom_ext; intro i; simp [frontHom, idSimplexHom]
            rw [hfront, isSSet_classifyingA5.1, Int.mul_comm]
          change Q (cup classifyingA5 (p := 2) (q := 0) x (fun _ => k))
          rw [heq]; exact hQsmul k x hx
      | 1, 1 =>
          subst hx
          have h0 : cup classifyingA5 (p := 1) (q := 1) (fun _ => 0) y = fun _ => 0 := by
            funext σ; simp [cup]
          change Q (cup classifyingA5 (p := 1) (q := 1) (fun _ => 0) y)
          rw [h0]; exact hQ0
      | 0, q + 3 => exact hA.2.2.2.2.2.2.1 0 (q + 3) x y hx hy
      | p + 3, 0 => exact hA.2.2.2.2.2.2.1 (p + 3) 0 x y hx hy
      | 1, q + 2 =>
          have hge3 : ∀ m ≥ 3, ∀ c, IsNormCochain classifyingA5 m c → S.valid m c := fun m hm c hc => by
            match m with | 0 | 1 | 2 => omega | _ + 3 => exact hc
          exact hge3 (1 + (q + 2)) (by omega) _ (hA.2.2.2.2.2.2.1 1 (q + 2) x y (hS_sub 1 x hx) (hS_sub (q + 2) y hy))
      | p + 2, 1 => exact hA.2.2.2.2.2.2.1 (p + 2) 1 x y (hS_sub (p + 2) x hx) (hS_sub 1 y hy)
      | p + 2, q + 2 =>
          have hge3 : ∀ m ≥ 3, ∀ c, IsNormCochain classifyingA5 m c → S.valid m c := fun m hm c hc => by
            match m with | 0 | 1 | 2 => omega | _ + 3 => exact hc
          exact hge3 (p + 2 + (q + 2)) (by omega) _ (hA.2.2.2.2.2.2.1 (p + 2) (q + 2) x y (hS_sub (p + 2) x hx) (hS_sub (q + 2) y hy))
    · intro n x y z hx hy hz; exact hA.2.2.2.2.2.2.2.1 n x y z (hS_sub n x hx) (hS_sub n y hy) (hS_sub n z hz)
    · intro n x y hx hy; exact hA.2.2.2.2.2.2.2.2.1 n x y (hS_sub n x hx) (hS_sub n y hy)
    · intro n x hx; exact hA.2.2.2.2.2.2.2.2.2.1 n x (hS_sub n x hx)
    · intro n x hx; exact hA.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub n x hx)
    · intro n x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub n x hx)
    · intro n a b x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.1 n a b x (hS_sub n x hx)
    · intro n a x y hx hy; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n a x y (hS_sub n x hx) (hS_sub n y hy)
    · intro n a b x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n a b x (hS_sub n x hx)
    · intro n x y hx hy; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n x y (hS_sub n x hx) (hS_sub n y hy)
    · intro n c x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n c x (hS_sub n x hx)
    · intro n x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 n x (hS_sub n x hx)
    · exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro p q x y z hx hy hz; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q x y z (hS_sub p x hx) (hS_sub p y hy) (hS_sub q z hz)
    · intro p q x y z hx hy hz; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q x y z (hS_sub p x hx) (hS_sub q y hy) (hS_sub q z hz)
    · intro p x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p x (hS_sub p x hx)
    · intro p x hx; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p x (hS_sub p x hx)
    · intro p q r x y z hx hy hz; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p q r x y z (hS_sub p x hx) (hS_sub q y hy) (hS_sub r z hz)
    · intro p q x y hx hy; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p q x y (hS_sub p x hx) (hS_sub q y hy)
  have hι_hom : IsDGAlgHom S (cochainDGAlgData classifyingA5) ι :=
    ⟨hS_sub, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  have hι_qiso : IsQuasiIso S (cochainDGAlgData classifyingA5) ι := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x _ _ h0; exact h0
    · intro y hy hdy; exact ⟨y, hy, hdy, rfl⟩
    · intro n x hx hdx ⟨y, hy, hdy⟩
      match n with
      | 0 =>
          -- x : S¹ is 0
          subst hx
          exact ⟨fun _ => 0, hA.1 0, by funext σ; simp [S, cochainDGAlgData, coboundary, finSum]⟩
      | 1 =>
          -- x : S² = Q with d x = 0 => f x = 0 => x = 0!
          have hfx : f x = fun _ => 0 := by funext idx; exact congrFun hdx _
          have hx0 : x = fun _ => 0 := hQinj x hx hfx
          subst hx0
          exact ⟨fun _ => 0, rfl, by funext σ; simp [S, cochainDGAlgData, coboundary, finSum]⟩
      | 2 =>
          -- y ∈ N² with d y = x => ∃ z ∈ Q with f z = f y, hence d z = d y = x!
          rcases hQsurj y hy with ⟨z, hQz, hfz⟩
          refine ⟨z, hQz, ?_⟩
          funext σ
          have h1 := congrFun hfz (ba5Simplex3ToFin σ)
          simp only [f] at h1
          have hinv_σ : finToBA5Simplex3 (ba5Simplex3ToFin σ) = σ := finToBA5Simplex3_left_inv σ
          rw [hinv_σ] at h1
          exact h1.trans (congrFun hdy σ)
      | n + 3 =>
          exact ⟨y, hy, hdy⟩
    · intro n y hy hdy
      match n with
      | 0 =>
          rcases h1_BA5 y hy hdy with ⟨b, hb, hdb⟩
          exact ⟨fun _ => 0, b, rfl, hb, by funext σ; simp [S, cochainDGAlgData, coboundary, finSum],
            by funext σ; change 0 + coboundary classifyingA5 0 b σ = y σ; rw [Int.zero_add, hdb]⟩
      | 1 =>
          rcases h2_BA5 y hy hdy with ⟨b, hb, hdb⟩
          exact ⟨fun _ => 0, b, hQ0, hb, by funext σ; simp [S, cochainDGAlgData, coboundary, finSum],
            by funext σ; change 0 + coboundary classifyingA5 1 b σ = y σ; rw [Int.zero_add, hdb]⟩
      | n + 2 =>
          exact ⟨y, fun _ => 0, hy, hA.1 (n + 2), hdy,
            by funext σ; change y σ + coboundary classifyingA5 (n + 2) (fun _ => 0) σ = y σ;
               simp only [coboundary, Int.mul_zero, finSum_zero, Int.add_zero]⟩
  refine ⟨S, ι, hS_alg, hι_hom, hι_qiso, ?_⟩
  intro g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ n x hx
  match n with
  | 0 =>
      funext k
      change x (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ 0 k) = x (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ 0 k)
      rw [ba5Simplex0_eq (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁ 0 k),
          ba5Simplex0_eq (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂ 0 k)]
  | 1 =>
      subst hx; rfl
  | n + 2 =>
      have h1 := normCochain_circle_zero (n + 2) (by omega)
        (compDGAlgMap (cochainDGAlgMap (loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)) ι (n + 2) x)
        ((isDGAlgHom_cochainMap _ (isSSetMap_loopMap g₁ g₁inv hg₁ hg₁inv hl₁ hr₁)).1 (n + 2) x (hS_sub (n + 2) x hx))
      have h2 := normCochain_circle_zero (n + 2) (by omega)
        (compDGAlgMap (cochainDGAlgMap (loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂)) ι (n + 2) x)
        ((isDGAlgHom_cochainMap _ (isSSetMap_loopMap g₂ g₂inv hg₂ hg₂inv hl₂ hr₂)).1 (n + 2) x (hS_sub (n + 2) x hx))
      exact h1.trans h2.symm

/-! ### 5. General `E_∞`-operadic collapse on cellular replacements -/

private lemma evalCellular_valid {O : OperadSig} {Gen : (n : Nat) → n ≥ 2 → Type}
    (A : OperadAlg O) (valGen : ∀ n (hn : n ≥ 2), Gen n hn → A.base.carrier n)
    (hA : IsDGAlg A.base) (hval : ∀ n hn g, A.base.valid n (valGen n hn g)) :
    ∀ {n : Nat} (e : CellularExpr O Gen n), A.base.valid n (evalCellular A valGen e)
  | _, .zero n => hA.1 n
  | _, .one => hA.2.1
  | _, .gen n hn g => hval n hn g
  | _, .add n e₁ e₂ => hA.2.2.1 n _ _ (evalCellular_valid A valGen hA hval e₁) (evalCellular_valid A valGen hA hval e₂)
  | _, .neg n e => hA.2.2.2.1 n _ (evalCellular_valid A valGen hA hval e)
  | _, .smul n c e => hA.2.2.2.2.1 n c _ (evalCellular_valid A valGen hA hval e)
  | _, .diff n e => hA.2.2.2.2.2.1 n _ (evalCellular_valid A valGen hA hval e)
  | _, .applyOp _ _ op degs args =>
      A.act_valid op degs _ (fun i => evalCellular_valid A valGen hA hval (args i))

private theorem part5 (O : OperadSig) (B : OperadAlg O) (hB : B.base = cochainDGAlgData circleSSet)
    (Gen : (n : Nat) → n ≥ 2 → Type) (A : OperadAlg O)
    (valGen : ∀ n (hn : n ≥ 2), Gen n hn → A.base.carrier n)
    (hA : IsDGAlg A.base)
    (hval : ∀ n hn g, A.base.valid n (valGen n hn g))
    (hgen : ∀ n (x : A.base.carrier n), A.base.valid n x →
      ∃ e : CellularExpr O Gen n, evalCellular A valGen e = x)
    (φ ψ : OperadHom O A B) (n : Nat) (x : A.base.carrier n) (hx : A.base.valid n x) :
    φ.toFun n x = ψ.toFun n x := by
  have hBzero : ∀ (m : Nat), m ≥ 2 → ∀ y : B.base.carrier m, B.base.valid m y → y = B.base.zero m := by
    intro m hm y hy
    cases B with | mk base act act_valid act_zero =>
    dsimp at hB; subst hB
    exact normCochain_circle_zero m hm y hy
  have hind : ∀ {m : Nat} (e : CellularExpr O Gen m),
      φ.toFun m (evalCellular A valGen e) = ψ.toFun m (evalCellular A valGen e) := by
    intro m e
    induction e with
    | zero m => rw [evalCellular, φ.map_zero, ψ.map_zero]
    | one => rw [evalCellular, φ.map_one, ψ.map_one]
    | gen m hm g =>
        have h1 := hBzero m hm (φ.toFun m (valGen m hm g)) (φ.map_valid m _ (hval m hm g))
        have h2 := hBzero m hm (ψ.toFun m (valGen m hm g)) (ψ.map_valid m _ (hval m hm g))
        exact h1.trans h2.symm
    | add m e₁ e₂ ih₁ ih₂ =>
        have hv₁ := evalCellular_valid A valGen hA hval e₁
        have hv₂ := evalCellular_valid A valGen hA hval e₂
        rw [evalCellular, φ.map_add m _ _ hv₁ hv₂, ψ.map_add m _ _ hv₁ hv₂, ih₁, ih₂]
    | neg m e ih =>
        have hv := evalCellular_valid A valGen hA hval e
        rw [evalCellular, φ.map_neg m _ hv, ψ.map_neg m _ hv, ih]
    | smul m c e ih =>
        have hv := evalCellular_valid A valGen hA hval e
        rw [evalCellular, φ.map_smul m c _ hv, ψ.map_smul m c _ hv, ih]
    | diff m e ih =>
        have hv := evalCellular_valid A valGen hA hval e
        rw [evalCellular, φ.map_d m _ hv, ψ.map_d m _ hv, ih]
    | applyOp k r op degs args ih =>
        have hv : ∀ i, A.base.valid (degs i) (evalCellular A valGen (args i)) :=
          fun i => evalCellular_valid A valGen hA hval (args i)
        rw [evalCellular, φ.map_act op degs _ hv, ψ.map_act op degs _ hv]
        congr 1; funext i; exact ih i
  rcases hgen n x hx with ⟨e, rfl⟩
  exact hind e

end OMA_mo_357176_Proof

theorem OMA.solution : type_of% @OMA.S_mo_357176.main :=
  ⟨OMA_mo_357176_Proof.part1.1,
   OMA_mo_357176_Proof.part1.2,
   OMA_mo_357176_Proof.isSSet_classifyingA5,
   OMA_mo_357176_Proof.isSSet_circleSSet,
   OMA_mo_357176_Proof.isSSetMap_loopMap,
   OMA_mo_357176_Proof.loopMap_homotopy_iff,
   OMA_mo_357176_Proof.fiveReps_nonconj,
   OMA_mo_357176_Proof.isDGAlg_cochain OMA.S_mo_357176.classifyingA5 OMA_mo_357176_Proof.isSSet_classifyingA5,
   OMA_mo_357176_Proof.isDGAlg_cochain OMA.S_mo_357176.circleSSet OMA_mo_357176_Proof.isSSet_circleSSet,
   fun g ginv hg hginv hl hr =>
     OMA_mo_357176_Proof.isDGAlgHom_cochainMap _ (OMA_mo_357176_Proof.isSSetMap_loopMap g ginv hg hginv hl hr),
   OMA_mo_357176_Proof.h0_BA5,
   OMA_mo_357176_Proof.h1_BA5,
   OMA_mo_357176_Proof.h2_BA5,
   OMA_mo_357176_Proof.normCochain_circle_zero,
   OMA_mo_357176_Proof.part4,
   OMA_mo_357176_Proof.part5⟩
