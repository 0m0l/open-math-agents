import OMAStatements.S_mo_238580

open OMA.S_mo_238580

private def code : List (Fin 2) → ℕ
  | [] => 1
  | a :: u => 2 * code u + a.val

private lemma code_pos : ∀ u, 1 ≤ code u
  | [] => le_rfl
  | _ :: u => by have := code_pos u; simp [code]; omega

private lemma code_inj : ∀ {u v}, code u = code v → u = v
  | [], [], _ => rfl
  | [], _ :: v, h => by have := code_pos v; simp [code] at h; omega
  | _ :: u, [], h => by have := code_pos u; simp [code] at h; omega
  | a :: u, b :: v, h => by
    simp [code] at h
    exact congrArg₂ List.cons (Fin.ext (by omega)) (code_inj (by omega))

private def nbrs : List (Fin 2) → List (List (Fin 2))
  | [] => [[0], [1]]
  | a :: u => (nbrs u).map (a :: ·) ++ [0 :: a :: u, 1 :: a :: u, u, 0 :: u, 1 :: u]

private lemma mem_nbrs : ∀ {u v}, v ∈ nbrs u ↔ OneEdit u v
  | [], v => by
    simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false, OneEdit]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨[], [], 0, rfl, rfl⟩
      · exact Or.inl ⟨[], [], 1, rfl, rfl⟩
    · rintro (⟨a, b, c, h1, rfl⟩ | ⟨a, b, c, h1, _⟩ | ⟨a, b, c, d, h1, _⟩)
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h1.symm
        fin_cases c <;> simp
      · cases a <;> simp at h1
      · cases a <;> simp at h1
  | a :: u, v => by
    simp only [nbrs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      mem_nbrs]
    constructor
    · rintro (⟨w, hw, rfl⟩ | h | h | h | h | h)
      · rcases hw with ⟨p, q, c, rfl, rfl⟩ | ⟨p, q, c, rfl, rfl⟩ | ⟨p, q, c, d, rfl, rfl⟩
        · exact Or.inl ⟨a :: p, q, c, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨a :: p, q, c, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨a :: p, q, c, d, rfl, rfl⟩)
      · exact h ▸ Or.inl ⟨[], a :: u, 0, rfl, rfl⟩
      · exact h ▸ Or.inl ⟨[], a :: u, 1, rfl, rfl⟩
      · subst h; exact Or.inr (Or.inl ⟨[], _, a, rfl, rfl⟩)
      · exact h ▸ Or.inr (Or.inr ⟨[], u, a, 0, rfl, rfl⟩)
      · exact h ▸ Or.inr (Or.inr ⟨[], u, a, 1, rfl, rfl⟩)
    · rintro (⟨p, q, c, h1, rfl⟩ | ⟨p, q, c, h1, rfl⟩ | ⟨p, q, c, d, h1, rfl⟩)
      · cases p with
        | nil => subst h1; fin_cases c <;> simp
        | cons _ p' =>
          rcases List.cons.inj h1 with ⟨rfl, rfl⟩
          exact Or.inl ⟨p' ++ c :: q, Or.inl ⟨p', q, c, rfl, rfl⟩, rfl⟩
      · cases p with
        | nil => rcases List.cons.inj h1 with ⟨rfl, rfl⟩; simp
        | cons _ p' =>
          rcases List.cons.inj h1 with ⟨rfl, rfl⟩
          exact Or.inl ⟨p' ++ q, Or.inr (Or.inl ⟨p', q, c, rfl, rfl⟩), rfl⟩
      · cases p with
        | nil => rcases List.cons.inj h1 with ⟨rfl, rfl⟩; fin_cases d <;> simp
        | cons _ p' =>
          rcases List.cons.inj h1 with ⟨rfl, rfl⟩
          exact Or.inl ⟨p' ++ d :: q, Or.inr (Or.inr ⟨p', q, c, d, rfl, rfl⟩), rfl⟩

private def dedup : List (List (Fin 2)) → ℕ → List (List (Fin 2))
  | [], _ => []
  | x :: xs, s => if s.testBit (code x) then dedup xs s else x :: dedup xs (s ||| 2 ^ code x)

private lemma mem_dedup : ∀ l s v, v ∈ dedup l s ↔ v ∈ l ∧ s.testBit (code v) = false
  | [], _, _ => by simp [dedup]
  | x :: xs, s, v => by
    cases hx : s.testBit (code x)
    · simp only [dedup, hx, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedup,
        Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not]
      constructor
      · rintro (rfl | ⟨h1, h2, _⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · by_cases hxv : code x = code v
          · exact Or.inl (code_inj hxv).symm
          · exact Or.inr ⟨h1, h2, hxv⟩
    · simp only [dedup, hx, ↓reduceIte, mem_dedup, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun hv => by subst hv; simp [hx] at h2), h2⟩⟩

private lemma nodup_dedup : ∀ l s, (dedup l s).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, s => by
    simp only [dedup]
    split_ifs
    · exact nodup_dedup xs s
    · refine List.nodup_cons.2 ⟨fun h => ?_, nodup_dedup xs _⟩
      have := (mem_dedup xs _ x).1 h
      simp [Nat.testBit_or] at this

private def ball (U : List (Fin 2)) : ℕ → List (List (Fin 2))
  | 0 => [U]
  | j + 1 => dedup (ball U j ++ (ball U j).flatMap nbrs) 0

private lemma snoc : ∀ m {u v : List (Fin 2)},
    EditsIn (m + 1) u v ↔ ∃ w, EditsIn m u w ∧ OneEdit w v
  | 0, _, _ => ⟨fun ⟨_, h1, h2⟩ => ⟨_, rfl, h2 ▸ h1⟩, fun ⟨_, h1, h2⟩ => ⟨_, h1 ▸ h2, rfl⟩⟩
  | m + 1, _, _ =>
    ⟨fun ⟨w, h1, h2⟩ => let ⟨w', h3, h4⟩ := (snoc m).1 h2; ⟨w', ⟨w, h1, h3⟩, h4⟩,
     fun ⟨w', ⟨w, h1, h3⟩, h4⟩ => ⟨w, h1, (snoc m).2 ⟨w', h3, h4⟩⟩⟩

private lemma mem_ball (U : List (Fin 2)) : ∀ j v, v ∈ ball U j ↔ ∃ m ≤ j, EditsIn m U v
  | 0, v => by
    simp only [ball, List.mem_singleton]
    exact ⟨fun h => ⟨0, le_rfl, h.symm⟩,
      fun ⟨m, hm, h⟩ => by cases m with | zero => exact h.symm | succ => omega⟩
  | j + 1, v => by
    simp only [ball, mem_dedup, Nat.zero_testBit, and_true, List.mem_append, List.mem_flatMap,
      mem_ball U j, mem_nbrs]
    constructor
    · rintro (⟨m, hm, h⟩ | ⟨w, ⟨m, hm, h1⟩, h2⟩)
      · exact ⟨m, by omega, h⟩
      · exact ⟨m + 1, by omega, (snoc m).2 ⟨w, h1, h2⟩⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact Or.inl ⟨m, by omega, h⟩
      · obtain ⟨w, h1, h2⟩ := (snoc j).1 h
        exact Or.inr ⟨w, ⟨j, le_rfl, h1⟩, h2⟩

private lemma toNil : ∀ x : List (Fin 2), EditsIn x.length x []
  | [] => rfl
  | c :: x => ⟨x, Or.inr (Or.inl ⟨[], x, c, rfl, rfl⟩), toNil x⟩

private lemma fromNil : ∀ y : List (Fin 2), EditsIn y.length [] y
  | [] => rfl
  | c :: y => (snoc y.length).2 ⟨y, fromNil y, Or.inl ⟨[], y, c, rfl, rfl⟩⟩

private lemma edits_trans : ∀ m {x y z : List (Fin 2)},
    EditsIn m x y → ∀ k, EditsIn k y z → EditsIn (m + k) x z
  | 0, _, _, _, h1, _, h2 => by simpa [EditsIn] using h1 ▸ h2
  | m + 1, _, _, _, ⟨w, h1, h2⟩, k, h3 => by
    rw [Nat.succ_add]; exact ⟨w, h1, edits_trans m h2 k h3⟩

private lemma encard_N (U : List (Fin 2)) : (N 3 U).encard = ((ball U 3).length : ℕ∞) := by
  have hset : N 3 U = ↑((ball U 3).toFinset) := by
    ext v
    simp only [N, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, mem_ball]
    exact ⟨fun h => ⟨lev U v, h, Nat.sInf_mem (s := {m | EditsIn m U v}) ⟨U.length + v.length,
        edits_trans U.length (toNil U) v.length (fromNil v)⟩⟩,
      fun ⟨m, hm, he⟩ => (Nat.sInf_le he).trans hm⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (show (ball U 3).Nodup from nodup_dedup _ _)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238580.main) := by
  intro h
  have h1 := h 2 (by norm_num) 7 3 [0, 1, 0, 1, 1, 0, 1] rfl
  have hp : periodic 2 (by norm_num) 7 = [0, 1, 0, 1, 0, 1, 0] := by decide
  have hc1 : (ball [0, 1, 0, 1, 0, 1, 0] 3).length = 775 := by decide +kernel
  have hc2 : (ball [0, 1, 0, 1, 1, 0, 1] 3).length = 779 := by decide +kernel
  rw [hp, encard_N, encard_N, hc1, hc2] at h1
  norm_num at h1
