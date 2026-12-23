import OMAStatements.S_mo_154556

open OMA.S_mo_154556

namespace OMA.P_mo_154556

/-! ### Basic helpers for `finSumNat`, `listProd`, `corootEval` -/

lemma listProd_append (l₁ l₂ : List Nat) : listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l ih => simp [listProd, ih, Nat.mul_assoc]

lemma listProd_pos {l : List Nat} (h : ∀ x ∈ l, 0 < x) : 0 < listProd l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    exact Nat.mul_pos (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma listProd_le_listProd {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    listProd (l.map f) ≤ listProd (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma listProd_lt_listProd {l : List α} {f g : α → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) (hpos : ∀ x ∈ l, 0 < f x)
    (hlt : ∃ x ∈ l, f x < g x) :
    listProd (l.map f) < listProd (l.map g) := by
  induction l with
  | nil => rcases hlt with ⟨_, h, _⟩; cases h
  | cons a l ih =>
    simp only [List.map_cons, listProd]
    rcases hlt with ⟨x, hx, hfx⟩
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      have hprod_pos : 0 < listProd (l.map g) := listProd_pos fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact Nat.lt_of_lt_of_le (hpos z (List.mem_cons_of_mem _ hz)) (hle z (List.mem_cons_of_mem _ hz))
      have hle_tail : listProd (l.map f) ≤ listProd (l.map g) :=
        listProd_le_listProd fun z hz => hle z (List.mem_cons_of_mem _ hz)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_tail) (Nat.mul_lt_mul_of_pos_right hfx hprod_pos)
    | inr hxl =>
      have ha_pos : 0 < g a := Nat.lt_of_lt_of_le (hpos a (List.mem_cons_self ..)) (hle a (List.mem_cons_self ..))
      have hlt_tail : listProd (l.map f) < listProd (l.map g) :=
        ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
           (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
           ⟨x, hxl, hfx⟩
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle a (List.mem_cons_self ..)))
        (Nat.mul_lt_mul_of_pos_left hlt_tail ha_pos)

lemma finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, h 0, ih fun i => h i.succ]

lemma finSumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSumNat]
    exact Nat.add_le_add (h 0) (ih fun i => h i.succ)

lemma finSumNat_add {n : Nat} (f g : Fin n → Nat) :
    finSumNat (fun i => f i + g i) = finSumNat f + finSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumNat, ih]
    omega

lemma finSumNat_zero {n : Nat} : finSumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumNat, ih]

lemma finSumNat_pos_of_exists {n : Nat} {f : Fin n → Nat} (h : ∃ i, 0 < f i) :
    0 < finSumNat f := by
  induction n with
  | zero => rcases h with ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    rcases h with ⟨i, hi⟩
    simp only [finSumNat]
    cases i using Fin.cases with
    | zero => omega
    | succ j => have := ih (f := fun k => f k.succ) ⟨j, hi⟩; omega

lemma finSumNat_single {n : Nat} (i : Fin n) (v : Nat) :
    finSumNat (fun k : Fin n => if k = i then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [finSumNat, ↓reduceIte]
      have h0 : finSumNat (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then v else 0) = 0 := by
        rw [finSumNat_congr (g := fun _ => 0) (fun j => by simp [Fin.succ_ne_zero]), finSumNat_zero]
      omega
    | succ j =>
      simp only [finSumNat]
      have h0 : (if (0 : Fin (n + 1)) = j.succ then v else 0) = 0 := by
        rw [if_neg (Fin.succ_ne_zero j).symm]
      rw [h0, Nat.zero_add]
      have h1 : finSumNat (fun k : Fin n => if k.succ = j.succ then v else 0) =
          finSumNat (fun k : Fin n => if k = j then v else 0) :=
        finSumNat_congr fun k => by simp [Fin.succ_inj]
      rw [h1, ih j]

lemma finSumNat_ite_interval {n : Nat} (a b : Nat) (hab : a ≤ b) (hbn : b ≤ n) :
    finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 < b then 1 else 0) = b - a := by
  induction n generalizing a b with
  | zero => simp [finSumNat]; omega
  | succ n ih =>
    simp only [finSumNat]
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Nat.not_lt_zero, and_false, ↓reduceIte, Nat.zero_add]
        have h0 := ih 0 0 (Nat.le_refl 0) (Nat.zero_le n)
        simpa using h0
      · simp only [Fin.val_zero, Nat.le_refl, true_and, show 0 < b by omega, ↓reduceIte]
        have h1 : finSumNat (fun i : Fin n => if 0 ≤ i.succ.1 ∧ i.succ.1 < b then 1 else 0) =
            finSumNat (fun i : Fin n => if 0 ≤ i.1 ∧ i.1 < b - 1 then 1 else 0) :=
          finSumNat_congr fun i => by
            have : (i.1 + 1 < b) ↔ (i.1 < b - 1) := by omega
            simp only [Fin.val_succ, Nat.zero_le, true_and, this]
        rw [h1, ih 0 (b - 1) (Nat.zero_le _) (by omega)]
        omega
    · have h0 : ¬ (a ≤ 0 ∧ 0 < b) := by omega
      simp only [Fin.val_zero, h0, ↓reduceIte, Nat.zero_add]
      have h1 : finSumNat (fun i : Fin n => if a ≤ i.succ.1 ∧ i.succ.1 < b then 1 else 0) =
          finSumNat (fun i : Fin n => if a - 1 ≤ i.1 ∧ i.1 < b - 1 then 1 else 0) :=
        finSumNat_congr fun i => by
          have : (a ≤ i.1 + 1 ∧ i.1 + 1 < b) ↔ (a - 1 ≤ i.1 ∧ i.1 < b - 1) := by omega
          simp only [Fin.val_succ, this]
      rw [h1, ih (a - 1) (b - 1) (by omega) (by omega)]
      omega

lemma finSumNat_ite_interval_le {n : Nat} (a b : Nat) (hab : a ≤ b) (hbn : b < n) :
    finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 ≤ b then 1 else 0) = b - a + 1 := by
  have h1 : finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 ≤ b then 1 else 0) =
      finSumNat (fun k : Fin n => if a ≤ k.1 ∧ k.1 < b + 1 then 1 else 0) :=
    finSumNat_congr fun k => by
      have : (a ≤ k.1 ∧ k.1 ≤ b) ↔ (a ≤ k.1 ∧ k.1 < b + 1) := by omega
      simp [this]
  rw [h1, finSumNat_ite_interval a (b + 1) (by omega) (by omega)]
  omega

lemma corootEval_add {n : Nat} (c : Coroot n) (m₁ m₂ : Fin n → Nat) :
    corootEval c (fun i => m₁ i + m₂ i) = corootEval c m₁ + corootEval c m₂ := by
  unfold corootEval
  rw [← finSumNat_add]
  exact finSumNat_congr fun i => Nat.mul_add (c i) (m₁ i) (m₂ i)

lemma corootEval_le {n : Nat} (c : Coroot n) {m₁ m₂ : Fin n → Nat} (h : ∀ i, m₁ i ≤ m₂ i) :
    corootEval c m₁ ≤ corootEval c m₂ :=
  finSumNat_le fun i => Nat.mul_le_mul_left (c i) (h i)

def fundWeight {n : Nat} (r : Fin n) : Fin n → Nat :=
  fun i => if i = r then 1 else 0

lemma corootEval_fundWeight {n : Nat} (c : Coroot n) (r : Fin n) :
    corootEval c (fundWeight r) = c r := by
  unfold corootEval fundWeight
  have h1 : finSumNat (fun i : Fin n => c i * (if i = r then 1 else 0)) =
      finSumNat (fun i : Fin n => if i = r then c r else 0) :=
    finSumNat_congr fun i => by by_cases h : i = r <;> simp [h]
  rw [h1, finSumNat_single]

lemma corootEval_fundWeight_add_one {n : Nat} (c : Coroot n) (r : Fin n) :
    corootEval c (fun i => fundWeight r i + 1) = c r + corootEval c (fun _ => 1) := by
  rw [corootEval_add, corootEval_fundWeight]

lemma weightSum_fundWeight {n : Nat} (r : Fin n) : weightSum (fundWeight r) = 1 :=
  finSumNat_single r 1

lemma isNontrivial_fundWeight {n : Nat} (r : Fin n) : IsNontrivialWeight (fundWeight r) :=
  ⟨r, by simp [fundWeight]⟩

/-! ### Part 1: Positivity & strict monotonicity of `weylNum` and `weylDen` -/

lemma posCoroots_all_pos (X : CartanType) :
    ∀ c ∈ posCoroots X, 0 < corootEval c (fun _ => 1) := by
  cases X with
  | A n hn =>
    intro c hc
    suffices ∀ c' : Coroot n, c' ∈ posCorootsA n → 0 < corootEval c' (fun _ => 1) from this c hc
    intro c' hc'; unfold posCorootsA at hc'
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hc'
    rcases hc' with ⟨i, hi, d, hd, rfl⟩
    exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp⟩
  | B n hn =>
    intro c hc
    suffices ∀ c' : Coroot n, c' ∈ posCorootsB n → 0 < corootEval c' (fun _ => 1) from this c hc
    intro c' hc'; unfold posCorootsB at hc'
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc'
    rcases hc' with (⟨i, hi, d, hd, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, d, hd, rfl⟩
    · exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp [show i < i + 1 + d by omega]⟩
    · exact finSumNat_pos_of_exists ⟨⟨n - 1, by omega⟩, by simp⟩
    · exact finSumNat_pos_of_exists ⟨⟨n - 1, by omega⟩, by simp⟩
  | C n hn =>
    intro c hc
    suffices ∀ c' : Coroot n, c' ∈ posCorootsC n → 0 < corootEval c' (fun _ => 1) from this c hc
    intro c' hc'; unfold posCorootsC at hc'
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc'
    rcases hc' with (⟨i, hi, d, hd, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, d, hd, rfl⟩
    · exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp [show i < i + 1 + d by omega]⟩
    · exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp⟩
    · exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp [show ¬ (i + 1 + d ≤ i) by omega, show i < i + 1 + d by omega]⟩
  | D n hn =>
    intro c hc
    suffices ∀ c' : Coroot n, c' ∈ posCorootsD n → 0 < corootEval c' (fun _ => 1) from this c hc
    intro c' hc'; unfold posCorootsD at hc'
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hc'
    rcases hc' with (⟨i, hi, d, hd, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, d, hd, rfl⟩
    · exact finSumNat_pos_of_exists ⟨⟨i, hi⟩, by simp [show i < i + 1 + d by omega]⟩
    · exact finSumNat_pos_of_exists ⟨⟨n - 1, by omega⟩, by simp⟩
    · exact finSumNat_pos_of_exists ⟨⟨n - 1, by omega⟩, by simp⟩
  | G2 =>
    intro c hc
    have hdec : (posCorootsG2.all fun c => decide (0 < corootEval c (fun _ => 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdec c hc)
  | F4 =>
    intro c hc
    have hdec : (posCorootsF4.all fun c => decide (0 < corootEval c (fun _ => 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdec c hc)
  | E6 =>
    intro c hc
    have hdec : (posCorootsE6.all fun c => decide (0 < corootEval c (fun _ => 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdec c hc)
  | E7 =>
    intro c hc
    have hdec : (posCorootsE7.all fun c => decide (0 < corootEval c (fun _ => 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdec c hc)
  | E8 =>
    intro c hc
    have hdec : (posCorootsE8.all fun c => decide (0 < corootEval c (fun _ => 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hdec c hc)

lemma simple_coroot_mem (X : CartanType) (i : Fin X.rank) :
    ∃ c ∈ posCoroots X, c = fundWeight i := by
  cases X with
  | A n hn =>
    dsimp only [CartanType.rank] at i ⊢
    refine ⟨fun k : Fin n => if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + 0 then 1 else 0, ?_, ?_⟩
    · change _ ∈ posCorootsA n; unfold posCorootsA
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i.1, i.2, 0, by omega, rfl⟩
    · funext k; unfold fundWeight
      by_cases h : k = i
      · subst h; simp
      · have hne : k.1 ≠ i.1 := fun heq => h (Fin.ext heq)
        rw [if_neg h, if_neg (by omega)]
  | B n hn =>
    dsimp only [CartanType.rank] at i ⊢
    by_cases hi : i.1 < n - 1
    · refine ⟨fun k : Fin n => if i.1 ≤ k.1 ∧ k.1 < i.1 + 1 + 0 then 1 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsB n; unfold posCorootsB
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨i.1, i.2, 0, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp
        · have hne : k.1 ≠ i.1 := fun heq => h (Fin.ext heq)
          rw [if_neg h, if_neg (by omega)]
    · have hin : i.1 = n - 1 := by omega
      refine ⟨fun k : Fin n => if k.1 = n - 1 then 1 else if (n - 1) ≤ k.1 ∧ k.1 < n - 1 then 2 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsB n; unfold posCorootsB
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨n - 1, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp [hin]
        · have hne : k.1 ≠ n - 1 := fun heq => h (Fin.ext (by omega))
          rw [if_neg h, if_neg hne, if_neg (by omega)]
  | C n hn =>
    dsimp only [CartanType.rank] at i ⊢
    by_cases hi : i.1 < n - 1
    · refine ⟨fun k : Fin n => if i.1 ≤ k.1 ∧ k.1 < i.1 + 1 + 0 then 1 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsC n; unfold posCorootsC
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨i.1, i.2, 0, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp
        · have hne : k.1 ≠ i.1 := fun heq => h (Fin.ext heq)
          rw [if_neg h, if_neg (by omega)]
    · have hin : i.1 = n - 1 := by omega
      refine ⟨fun k : Fin n => if n - 1 ≤ k.1 then 1 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsC n; unfold posCorootsC
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨n - 1, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp [hin]
        · have hne : k.1 ≠ n - 1 := fun heq => h (Fin.ext (by omega))
          have hlt : k.1 < n - 1 := by omega
          rw [if_neg h, if_neg (by omega)]
  | D n hn =>
    dsimp only [CartanType.rank] at i ⊢
    by_cases hi : i.1 < n - 1
    · refine ⟨fun k : Fin n => if i.1 ≤ k.1 ∧ k.1 < i.1 + 1 + 0 then 1 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsD n; unfold posCorootsD
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨i.1, i.2, 0, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp
        · have hne : k.1 ≠ i.1 := fun heq => h (Fin.ext heq)
          rw [if_neg h, if_neg (by omega)]
    · have hin : i.1 = n - 1 := by omega
      refine ⟨fun k : Fin n => if k.1 = n - 1 then 1 else if n - 2 ≤ k.1 ∧ k.1 < n - 2 then 1 else 0, ?_, ?_⟩
      · change _ ∈ posCorootsD n; unfold posCorootsD
        simp only [List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨n - 2, by omega, rfl⟩)
      · funext k; unfold fundWeight
        by_cases h : k = i
        · subst h; simp [hin]
        · have hne : k.1 ≠ n - 1 := fun heq => h (Fin.ext (by omega))
          rw [if_neg h, if_neg hne, if_neg (by omega)]
  | G2 =>
    have hdec : ((List.finRange 2).all fun i => posCorootsG2.any fun c =>
        (List.finRange 2).all fun j => decide (c j = fundWeight i j)) = true := by decide
    have h1 := List.any_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange i))
    rcases h1 with ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun j => of_decide_eq_true (List.all_eq_true.mp heq j (List.mem_finRange j))⟩
  | F4 =>
    have hdec : ((List.finRange 4).all fun i => posCorootsF4.any fun c =>
        (List.finRange 4).all fun j => decide (c j = fundWeight i j)) = true := by decide
    have h1 := List.any_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange i))
    rcases h1 with ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun j => of_decide_eq_true (List.all_eq_true.mp heq j (List.mem_finRange j))⟩
  | E6 =>
    have hdec : ((List.finRange 6).all fun i => posCorootsE6.any fun c =>
        (List.finRange 6).all fun j => decide (c j = fundWeight i j)) = true := by decide
    have h1 := List.any_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange i))
    rcases h1 with ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun j => of_decide_eq_true (List.all_eq_true.mp heq j (List.mem_finRange j))⟩
  | E7 =>
    have hdec : ((List.finRange 7).all fun i => posCorootsE7.any fun c =>
        (List.finRange 7).all fun j => decide (c j = fundWeight i j)) = true := by decide
    have h1 := List.any_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange i))
    rcases h1 with ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun j => of_decide_eq_true (List.all_eq_true.mp heq j (List.mem_finRange j))⟩
  | E8 =>
    have hdec : ((List.finRange 8).all fun i => posCorootsE8.any fun c =>
        (List.finRange 8).all fun j => decide (c j = fundWeight i j)) = true := by decide
    have h1 := List.any_eq_true.mp (List.all_eq_true.mp hdec i (List.mem_finRange i))
    rcases h1 with ⟨c, hc, heq⟩
    exact ⟨c, hc, funext fun j => of_decide_eq_true (List.all_eq_true.mp heq j (List.mem_finRange j))⟩

theorem part1 (X : CartanType) :
    0 < weylDen X ∧
    (∀ m₁ m₂ : Fin X.rank → Nat, (∀ i, m₁ i ≤ m₂ i) → weylNum X m₁ ≤ weylNum X m₂) ∧
    (∀ m₁ m₂ : Fin X.rank → Nat,
      (∀ i, m₁ i ≤ m₂ i) → (∃ i, m₁ i < m₂ i) → weylNum X m₁ < weylNum X m₂) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weylDen
    refine listProd_pos fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact posCoroots_all_pos X c hc
  · intro m₁ m₂ hle
    unfold weylNum
    exact listProd_le_listProd fun c _ => corootEval_le c fun i => Nat.add_le_add_right (hle i) 1
  · intro m₁ m₂ hle ⟨i, hi⟩
    unfold weylNum
    refine listProd_lt_listProd
      (fun c _ => corootEval_le c fun j => Nat.add_le_add_right (hle j) 1)
      (fun c hc => Nat.lt_of_lt_of_le (posCoroots_all_pos X c hc)
        (corootEval_le c fun j => Nat.le_add_left 1 (m₁ j)))
      ?_
    rcases simple_coroot_mem X i with ⟨c, hc, rfl⟩
    refine ⟨fundWeight i, hc, ?_⟩
    have heval : ∀ m : Fin X.rank → Nat, corootEval (fundWeight i) (fun j => m j + 1) = m i + 1 := by
      intro m
      unfold corootEval fundWeight
      have h1 : finSumNat (fun j : Fin X.rank => (if j = i then 1 else 0) * (m j + 1)) =
          finSumNat (fun j : Fin X.rank => if j = i then m i + 1 else 0) :=
        finSumNat_congr fun j => by by_cases h : j = i <;> simp [h]
      rw [h1, finSumNat_single]
    rw [heval m₁, heval m₂]
    omega

/-! ### Part 2: Telescoping product helpers & sharp minimal nontrivial dimension -/

/-- Telescoping product: `a * ∏_{k < len} (a + k + 1) = (a + len) * ∏_{k < len} (a + k)`. -/
lemma prod_range_shift_inc (a len : Nat) :
    a * listProd ((List.range len).map fun k => a + k + 1) =
    (a + len) * listProd ((List.range len).map fun k => a + k) := by
  induction len with
  | zero => simp [listProd]
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_append, listProd_append, listProd_append]
    simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one]
    calc a * (listProd ((List.range len).map fun k => a + k + 1) * (a + len + 1))
        = (a * listProd ((List.range len).map fun k => a + k + 1)) * (a + len + 1) := by
          rw [Nat.mul_assoc]
      _ = ((a + len) * listProd ((List.range len).map fun k => a + k)) * (a + len + 1) := by
          rw [ih]
      _ = (a + (len + 1)) * (listProd ((List.range len).map fun k => a + k) * (a + len)) := by
          have : a + (len + 1) = a + len + 1 := by omega
          rw [this]; ac_rfl

/-- Reverse telescoping product:
    `(b - len) * ∏_{k < len} (b - k) = b * ∏_{k < len} (b - k - 1)` when `len < b`. -/
lemma prod_range_shift_dec (b len : Nat) (h : len < b) :
    (b - len) * listProd ((List.range len).map fun k => b - k) =
    b * listProd ((List.range len).map fun k => b - k - 1) := by
  induction len with
  | zero => simp [listProd]
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_append, listProd_append, listProd_append]
    simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one]
    have h1 := ih (by omega)
    have heq : b - (len + 1) = b - len - 1 := by omega
    rw [heq]
    calc (b - len - 1) * (listProd ((List.range len).map fun k => b - k) * (b - len))
        = (b - len - 1) * ((b - len) * listProd ((List.range len).map fun k => b - k)) := by
          rw [Nat.mul_comm (listProd _) (b - len)]
      _ = (b - len - 1) * (b * listProd ((List.range len).map fun k => b - k - 1)) := by
          rw [h1]
      _ = b * (listProd ((List.range len).map fun k => b - k - 1) * (b - len - 1)) := by
          rw [Nat.mul_comm (b - len - 1) (b * _), Nat.mul_assoc]

/-- Step-2 reverse telescoping product:
    `(b - len) * (b - len - 1) * ∏_{k < len} (b - k) = b * (b - 1) * ∏_{k < len} (b - k - 2)`
    when `len + 1 < b`. -/
lemma prod_range_shift_dec2 (b len : Nat) (h : len + 1 < b) :
    (b - len) * (b - len - 1) * listProd ((List.range len).map fun k => b - k) =
    b * (b - 1) * listProd ((List.range len).map fun k => b - k - 2) := by
  have h1 := prod_range_shift_dec b len (by omega)
  have h2 := prod_range_shift_dec (b - 1) len (by omega)
  have hm1 : (List.range len).map (fun k => b - 1 - k) = (List.range len).map (fun k => b - k - 1) := by
    refine List.map_congr_left fun k _ => by omega
  have hm2 : (List.range len).map (fun k => b - 1 - k - 1) = (List.range len).map (fun k => b - k - 2) := by
    refine List.map_congr_left fun k _ => by omega
  rw [hm1, hm2] at h2
  have hpos : 0 < listProd ((List.range len).map fun k => b - k - 1) := listProd_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have := List.mem_range.mp hk; omega
  have hsub : b - 1 - len = b - len - 1 := by omega
  rw [hsub] at h2
  have hmul : (b - len) * (b - len - 1) * listProd ((List.range len).map fun k => b - k) *
      listProd ((List.range len).map fun k => b - k - 1) =
      b * (b - 1) * listProd ((List.range len).map fun k => b - k - 2) *
      listProd ((List.range len).map fun k => b - k - 1) := by
    calc (b - len) * (b - len - 1) * listProd ((List.range len).map fun k => b - k) *
          listProd ((List.range len).map fun k => b - k - 1)
        = ((b - len) * listProd ((List.range len).map fun k => b - k)) *
          ((b - len - 1) * listProd ((List.range len).map fun k => b - k - 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (b * listProd ((List.range len).map fun k => b - k - 1)) *
          ((b - 1) * listProd ((List.range len).map fun k => b - k - 2)) := by
          rw [h1, h2]
      _ = b * (b - 1) * listProd ((List.range len).map fun k => b - k - 2) *
          listProd ((List.range len).map fun k => b - k - 1) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma listProd_flatMap {α : Type*} (l : List α) (f : α → List Nat) :
    listProd (l.flatMap f) = listProd (l.map fun a => listProd (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, listProd_append, listProd, ih]

lemma listProd_map_mul {α : Type*} (l : List α) (f g : α → Nat) :
    listProd (l.map fun a => f a * g a) = listProd (l.map f) * listProd (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, listProd, ih]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

lemma listProd_range_split (a b : Nat) (f : Nat → Nat) :
    listProd ((List.range (a + b)).map f) =
    listProd ((List.range a).map f) * listProd ((List.range b).map fun k => f (a + k)) := by
  induction b with
  | zero => simp [listProd]
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_append,
      listProd_append, listProd_append]
    simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one, ih, Nat.mul_assoc]

lemma listProd_range_split_eq {m a b : Nat} (h : m = a + b) (f : Nat → Nat) :
    listProd ((List.range m).map f) =
    listProd ((List.range a).map f) * listProd ((List.range b).map fun k => f (a + k)) := by
  subst h; exact listProd_range_split a b f

/-! #### Type `A_n` minimal dimension -/

lemma weylNum_A_fund (n : Nat) (hn : 1 ≤ n) (r : Fin n) :
    listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) * weylNum (.A n hn) (fundWeight r) =
    listProd ((List.range (r.1 + 1)).map fun i => n - i + 1) * weylDen (.A n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsA]
  simp only [List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  -- Split range n into range (r.1 + 1) and range (n - (r.1 + 1))
  have hsplit : n = (r.1 + 1) + (n - (r.1 + 1)) := by omega
  rw [listProd_range_split_eq hsplit, listProd_range_split_eq hsplit]
  -- For i ≥ r.1 + 1, num and den factors are identical
  have htail :
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k))).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 ≤ r.1 + 1 + k + d then 1 else 0)
            (fun j => fundWeight r j + 1))) =
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k))).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 ≤ r.1 + 1 + k + d then 1 else 0)
            (fun _ => 1))) := by
    congr 1; refine List.map_congr_left fun k _ => ?_
    congr 1; refine List.map_congr_left fun d _ => ?_
    rw [corootEval_fundWeight_add_one]
    have : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 ≤ r.1 + 1 + k + d) := by omega
    simp [this]
  rw [htail]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  congr 1
  rw [← listProd_map_mul, ← listProd_map_mul]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hir : i ≤ r.1 := by have := List.mem_range.mp hi; omega
  -- Split d ∈ range (n - i) into d < r.1 - i and d ≥ r.1 - i
  have hd_split : n - i = (r.1 - i) + (n - r.1) := by omega
  rw [hd_split, listProd_range_split (r.1 - i) (n - r.1), listProd_range_split (r.1 - i) (n - r.1)]
  have hlow :
      listProd ((List.range (r.1 - i)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + d then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      listProd ((List.range (r.1 - i)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + d then 1 else 0)
          (fun _ => 1)) := by
    congr 1; refine List.map_congr_left fun d hd => ?_
    rw [corootEval_fundWeight_add_one]
    have := List.mem_range.mp hd
    have : ¬ (i ≤ r.1 ∧ r.1 ≤ i + d) := by omega
    simp [this]
  rw [hlow]
  have hnum_hi :
      listProd ((List.range (n - r.1)).map fun k =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      listProd ((List.range (n - r.1)).map fun k => (r.1 - i + 1) + k + 1) := by
    congr 1; refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [corootEval_fundWeight_add_one]
    have hcond : i ≤ r.1 ∧ r.1 ≤ i + (r.1 - i + k) := by omega
    simp only [hcond, and_self, ↓reduceIte]
    unfold corootEval
    have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0) * 1) =
        finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0) :=
      finSumNat_congr fun j => Nat.mul_one _
    rw [h1, finSumNat_ite_interval_le i (i + (r.1 - i + k)) (by omega) (by omega)]
    omega
  have hden_hi :
      listProd ((List.range (n - r.1)).map fun k =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0)
          (fun _ => 1)) =
      listProd ((List.range (n - r.1)).map fun k => (r.1 - i + 1) + k) := by
    congr 1; refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    unfold corootEval
    have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0) * 1) =
        finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 ≤ i + (r.1 - i + k) then 1 else 0) :=
      finSumNat_congr fun j => Nat.mul_one _
    rw [h1, finSumNat_ite_interval_le i (i + (r.1 - i + k)) (by omega) (by omega)]
    omega
  rw [hnum_hi, hden_hi]
  have htel := prod_range_shift_inc (r.1 - i + 1) (n - r.1)
  have hsum : r.1 - i + 1 + (n - r.1) = n - i + 1 := by omega
  rw [hsum] at htel
  rw [Nat.mul_left_comm, htel, Nat.mul_left_comm, hd_split]

lemma falling_ge_linear (N k : Nat) (hk : k < N) :
    (N + 1) * listProd ((List.range (k + 1)).map fun i => k - i + 1) ≤
    listProd ((List.range (k + 1)).map fun i => N - i + 1) := by
  -- Both sides are (N+1) * (k+1)! and (N+1) * N * ... * (N-k+1) = (N+1).choose (k+1) * (k+1)!
  -- Prove directly by induction on k: for k = 0 it's equality; for k + 1 < N,
  -- if k + 1 ≤ N - (k + 1), multiply by (N - k) ≥ k + 2;
  -- actually prove by induction on N!
  induction N generalizing k with
  | zero => omega
  | succ N ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [listProd]
    · by_cases hkn : k = N
      · rw [hkn]
        -- LHS = (N + 2) * (N + 1)!, RHS = (N + 2) * (N + 1) * ... * 2 = (N + 2)!
        have hl : listProd ((List.range (N + 1)).map fun i => N + 1 - i + 1) =
            (N + 2) * listProd ((List.range (N + 1)).map fun i => N - i + 1) := by
          have h1 := prod_range_shift_dec (N + 2) (N + 1) (by omega)
          have hm1 : (List.range (N + 1)).map (fun k => N + 2 - k) =
              (List.range (N + 1)).map (fun i => N + 1 - i + 1) :=
            List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          have hm2 : (List.range (N + 1)).map (fun k => N + 2 - k - 1) =
              (List.range (N + 1)).map (fun i => N - i + 1) :=
            List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          rw [hm1, hm2, show N + 2 - (N + 1) = 1 by omega, Nat.one_mul] at h1
          exact h1
        rw [hl]; exact Nat.le_refl _
      · -- 1 ≤ k < N: use Pascal-like bound via ih k (by omega)
        have hprev := ih k (by omega)
        have hstep : listProd ((List.range (k + 1)).map fun i => N + 1 - i + 1) * (N - k + 1) =
            (N + 2) * listProd ((List.range (k + 1)).map fun i => N - i + 1) := by
          have h1 := prod_range_shift_dec (N + 2) (k + 1) (by omega)
          have hm1 : (List.range (k + 1)).map (fun i => N + 2 - i) =
              (List.range (k + 1)).map (fun i => N + 1 - i + 1) :=
            List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          have hm2 : (List.range (k + 1)).map (fun i => N + 2 - i - 1) =
              (List.range (k + 1)).map (fun i => N - i + 1) :=
            List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          rw [hm1, hm2, show N + 2 - (k + 1) = N - k + 1 by omega, Nat.mul_comm (N - k + 1)] at h1
          exact h1
        have hpos : 0 < N - k + 1 := by omega
        have hmul : (N + 1 + 1) * listProd ((List.range (k + 1)).map fun i => k - i + 1) * (N - k + 1) ≤
            listProd ((List.range (k + 1)).map fun i => N + 1 - i + 1) * (N - k + 1) := by
          rw [hstep]
          have hle1 : (N - k + 1) ≤ N + 1 := by omega
          calc (N + 1 + 1) * listProd ((List.range (k + 1)).map fun i => k - i + 1) * (N - k + 1)
              = (N + 2) * ((N - k + 1) * listProd ((List.range (k + 1)).map fun i => k - i + 1)) := by ac_rfl
            _ ≤ (N + 2) * ((N + 1) * listProd ((List.range (k + 1)).map fun i => k - i + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle1)
            _ ≤ (N + 2) * listProd ((List.range (k + 1)).map fun i => N - i + 1) :=
                Nat.mul_le_mul_left _ hprev
        exact Nat.le_of_mul_le_mul_right hmul hpos

lemma part2_A (n : Nat) (hn : 1 ≤ n) :
    (∀ r : Fin n, (n + 1) * weylDen (.A n hn) ≤ weylNum (.A n hn) (fundWeight r)) ∧
    weylNum (.A n hn) (fundWeight (n := n) ⟨0, by omega⟩) = (n + 1) * weylDen (.A n hn) := by
  refine ⟨fun r => ?_, ?_⟩
  · have heq := weylNum_A_fund n hn r
    have hpos : 0 < listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) := listProd_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; omega
    have hmul : listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) * ((n + 1) * weylDen (.A n hn)) ≤
        listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) * weylNum (.A n hn) (fundWeight r) := by
      rw [heq]
      have hle := falling_ge_linear n r.1 r.2
      calc listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) * ((n + 1) * weylDen (.A n hn))
          = ((n + 1) * listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1)) * weylDen (.A n hn) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ listProd ((List.range (r.1 + 1)).map fun i => n - i + 1) * weylDen (.A n hn) :=
            Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · have heq := weylNum_A_fund n hn ⟨0, by omega⟩
    dsimp only at heq
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one,
      Nat.sub_zero, Nat.one_mul] at heq
    exact heq

/-! #### Type `B_n` minimal dimension -/

private lemma corootEval_B_block2 (n i : Nat) (hi : i < n) :
    corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0)
      (fun _ => 1) = 2 * (n - 1 - i) + 1 := by
  unfold corootEval
  have h1 : finSumNat (fun k : Fin n =>
      (if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0) * 1) =
      finSumNat (fun k : Fin n =>
        (if k = ⟨n - 1, by omega⟩ then 1 else 0) +
        ((if i ≤ k.1 ∧ k.1 < n - 1 then 1 else 0) + (if i ≤ k.1 ∧ k.1 < n - 1 then 1 else 0))) := by
    refine finSumNat_congr fun k => ?_
    by_cases hk : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hk
      simp [hkeq]
    · have hkne : k ≠ ⟨n - 1, by omega⟩ := fun h => hk (congrArg Fin.val h)
      by_cases h2 : i ≤ k.1 ∧ k.1 < n - 1 <;> simp [hk, hkne, h2]
  rw [h1, finSumNat_add, finSumNat_add, finSumNat_single,
    finSumNat_ite_interval i (n - 1) (by omega) (by omega)]
  omega

private lemma corootEval_B_block3 (n i d : Nat) (hi : i < n) (hd : d < n - i - 1) :
    corootEval (fun k : Fin n =>
      if k.1 = n - 1 then 1
      else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
      else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1) = 2 * n - 2 * i - d - 2 := by
  unfold corootEval
  have h1 : finSumNat (fun k : Fin n =>
      (if k.1 = n - 1 then 1
       else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
       else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) * 1) =
      finSumNat (fun k : Fin n =>
        (if k = ⟨n - 1, by omega⟩ then 1 else 0) +
        ((if i ≤ k.1 ∧ k.1 < n - 1 then 1 else 0) +
         (if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 1 else 0))) := by
    refine finSumNat_congr fun k => ?_
    by_cases hk : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hk
      simp [hkeq]
    · have hkne : k ≠ ⟨n - 1, by omega⟩ := fun h => hk (congrArg Fin.val h)
      by_cases h2 : i + 1 + d ≤ k.1 ∧ k.1 < n - 1
      · have h3 : i ≤ k.1 ∧ k.1 < n - 1 := by omega
        simp [hk, hkne, h2, h3]
      · by_cases h3 : i ≤ k.1 ∧ k.1 < i + 1 + d
        · have h4 : i ≤ k.1 ∧ k.1 < n - 1 := by omega
          have h5 : ¬ (i + 1 + d ≤ k.1) := by omega
          simp [hk, hkne, h3, h4, h5]
        · have h4 : ¬ (i ≤ k.1 ∧ k.1 < n - 1) := by omega
          simp [hk, hkne, h2, h3, h4]
  rw [h1, finSumNat_add, finSumNat_add, finSumNat_single,
    finSumNat_ite_interval i (n - 1) (by omega) (by omega),
    finSumNat_ite_interval (i + 1 + d) (n - 1) (by omega) (by omega)]
  omega

lemma weylNum_B_spin (n : Nat) (hn : 2 ≤ n) :
    weylNum (.B n hn) (fundWeight (n := n) ⟨n - 1, by omega⟩) = 2 ^ n * weylDen (.B n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsB]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  -- Block 1 is unchanged because k.1 < i + 1 + d ≤ n - 1
  have hb1 :
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1))) =
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1))) := by
    congr 1; refine List.map_congr_left fun i hi => ?_
    congr 1; refine List.map_congr_left fun d hd => ?_
    have hi' := List.mem_range.mp hi; have hd' := List.mem_range.mp hd
    rw [corootEval_fundWeight_add_one]
    have : ¬ (i ≤ n - 1 ∧ n - 1 < i + 1 + d) := by omega
    simp [this]
  rw [hb1]
  -- Combine Block 2 and Block 3 per i ∈ range n: each i gives factor 2!
  have hb23 :
      listProd ((List.range n).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0)
          (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1)) *
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1))) =
      2 ^ n *
      (listProd ((List.range n).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 1 then 2 else 0)
          (fun _ => 1)) *
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)))) := by
    have hpow : 2 ^ n = listProd ((List.range n).map fun _ => 2) := by
      clear hb1 hn; induction n with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, listProd_append, ← ih]
        simp [listProd, Nat.pow_succ]
    rw [hpow, ← listProd_map_mul, ← listProd_map_mul, ← listProd_map_mul]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [corootEval_fundWeight_add_one, corootEval_B_block2 n i hi']
    simp only [↓reduceIte]
    have hnum3 :
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1)) =
        listProd ((List.range (n - i - 1)).map fun d => (2 * n - 2 * i - 1) - d) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one, corootEval_B_block3 n i d hi' hd']
      simp only [↓reduceIte]; omega
    have hden3 :
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 1 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (n - i - 1)).map fun d => (2 * n - 2 * i - 1) - d - 1) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_B_block3 n i d hi' hd']; omega
    rw [hnum3, hden3]
    have htel := prod_range_shift_dec (2 * n - 2 * i - 1) (n - i - 1) (by omega)
    have heq1 : 2 * n - 2 * i - 1 - (n - i - 1) = n - i := by omega
    have heq2 : 1 + (2 * (n - 1 - i) + 1) = 2 * (n - i) := by omega
    have heq3 : 2 * (n - 1 - i) + 1 = 2 * n - 2 * i - 1 := by omega
    rw [heq1] at htel
    rw [heq2, heq3]
    calc 2 * (n - i) * listProd ((List.range (n - i - 1)).map fun d => 2 * n - 2 * i - 1 - d)
        = 2 * ((n - i) * listProd ((List.range (n - i - 1)).map fun d => 2 * n - 2 * i - 1 - d)) := by
          rw [Nat.mul_assoc]
      _ = 2 * ((2 * n - 2 * i - 1) * listProd ((List.range (n - i - 1)).map fun d => 2 * n - 2 * i - 1 - d - 1)) := by
          rw [htel]
  rw [Nat.mul_assoc, hb23, Nat.mul_left_comm]; ac_rfl

lemma weylNum_B_fund (n : Nat) (hn : 2 ≤ n) (r : Fin n) (hr : r.1 < n - 1) :
    listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i)) *
      weylNum (.B n hn) (fundWeight r) =
    listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) *
      weylDen (.B n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsB]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  -- Combine all 3 blocks into a single product over i ∈ range n
  have hcomb : ∀ (f1 f2 f3 : Nat → Nat),
      listProd ((List.range n).map f1) * listProd ((List.range n).map f2) * listProd ((List.range n).map f3) =
      listProd ((List.range n).map fun i => f1 i * f2 i * f3 i) := by
    intro f1 f2 f3; rw [← listProd_map_mul, ← listProd_map_mul]
  rw [hcomb, hcomb]
  have hsplit : n = (r.1 + 1) + (n - (r.1 + 1)) := by omega
  rw [listProd_range_split_eq hsplit, listProd_range_split_eq hsplit]
  -- For i ≥ r.1 + 1, all 3 blocks are unchanged
  have htail : ∀ k, k < n - (r.1 + 1) →
      (listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
        corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1)) *
      corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
        (fun j => fundWeight r j + 1) *
      listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 then 1
          else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
          else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1))) =
      (listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
        corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
          (fun _ => 1)) *
      corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
        (fun _ => 1) *
      listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 then 1
          else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
          else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
          (fun _ => 1))) := by
    intro k hk
    congr 1; congr 1
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [this]
    · rw [corootEval_fundWeight_add_one]
      have hne : r.1 ≠ n - 1 := by omega
      have hnot : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < n - 1) := by omega
      simp [hne, hnot]
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have hne : r.1 ≠ n - 1 := by omega
      have h1 : ¬ (r.1 + 1 + k + 1 + d ≤ r.1 ∧ r.1 < n - 1) := by omega
      have h2 : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [hne, h1, h2]
  have htail_eq :
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) *
        corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
          (fun j => fundWeight r j + 1) *
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1))) =
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1)) *
        corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
          (fun _ => 1) *
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1))) := by
    congr 1; exact List.map_congr_left fun k hk => htail k (List.mem_range.mp hk)
  rw [htail_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  congr 1
  rw [← listProd_map_mul, ← listProd_map_mul]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hir : i ≤ r.1 := by have := List.mem_range.mp hi; omega
  -- Evaluate the 3 blocks for i ≤ r.1
  -- Block 1: split d ∈ range (n - i - 1) into d < r.1 - i and d ≥ r.1 - i
  have hd1 : n - i - 1 = (r.1 - i) + (n - 1 - r.1) := by omega
  -- Block 1 telescoping: (r.1 - i + 1) * Num1 = (n - i) * Den1
  have hB1 : (r.1 - i + 1) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      (n - i) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun _ => 1)) := by
    rw [hd1, listProd_range_split (r.1 - i) (n - 1 - r.1), listProd_range_split (r.1 - i) (n - 1 - r.1)]
    have hlow : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      rw [corootEval_fundWeight_add_one]
      have := List.mem_range.mp hd
      have : ¬ (i ≤ r.1 ∧ r.1 < i + 1 + d) := by omega
      simp [this]
    rw [hlow]
    have hnh : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k + 1) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_fundWeight_add_one]
      have hcond : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
      simp only [hcond, and_self, ↓reduceIte]
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
        finSumNat_congr fun j => Nat.mul_one _
      rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
      omega
    have hdh : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
        finSumNat_congr fun j => Nat.mul_one _
      rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
      omega
    rw [hnh, hdh]
    have htel := prod_range_shift_inc (r.1 - i + 1) (n - 1 - r.1)
    rw [show r.1 - i + 1 + (n - 1 - r.1) = n - i by omega] at htel
    rw [Nat.mul_left_comm, htel, Nat.mul_left_comm]
  -- Block 2: (2n - 2i + 1) / (2n - 2i - 1)
  have hB2_num : corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if i ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
      (fun j => fundWeight r j + 1) = 2 * n - 2 * i + 1 := by
    rw [corootEval_fundWeight_add_one, corootEval_B_block2 n i (by omega)]
    have hne : r.1 ≠ n - 1 := by omega
    have hcond : i ≤ r.1 ∧ r.1 < n - 1 := by omega
    simp only [hne, ↓reduceIte, hcond, and_self]; omega
  have hB2_den : corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if i ≤ j.1 ∧ j.1 < n - 1 then 2 else 0)
      (fun _ => 1) = 2 * n - 2 * i - 1 := by
    rw [corootEval_B_block2 n i (by omega)]; omega
  -- Block 3: (2n - r - i) * (n - i) * Num3 = (2n - 2i) * (2n - 2i - 1) * Den3
  have hB3 : (2 * n - r.1 - i) * (n - i) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 then 1
          else if i + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
          else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      (2 * n - 2 * i) * (2 * n - 2 * i - 1) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 then 1
          else if i + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
          else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun _ => 1)) := by
    rw [hd1, listProd_range_split (r.1 - i) (n - 1 - r.1), listProd_range_split (r.1 - i) (n - 1 - r.1)]
    have h3l_num : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if i + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i) - d) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one, corootEval_B_block3 n i d (by omega) (by omega)]
      have hne : r.1 ≠ n - 1 := by omega
      have h2 : i + 1 + d ≤ r.1 ∧ r.1 < n - 1 := by omega
      simp only [hne, ↓reduceIte, h2, and_self]; omega
    have h3l_den : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if i + 1 + d ≤ j.1 ∧ j.1 < n - 1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i) - d - 2) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_B_block3 n i d (by omega) (by omega)]
    have h3h_num : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if i + 1 + (r.1 - i + k) ≤ j.1 ∧ j.1 < n - 1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (2 * n - r.1 - i - 1) - k) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_fundWeight_add_one, corootEval_B_block3 n i (r.1 - i + k) (by omega) (by omega)]
      have hne : r.1 ≠ n - 1 := by omega
      have h2 : ¬ (i + 1 + (r.1 - i + k) ≤ r.1 ∧ r.1 < n - 1) := by omega
      have h3 : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
      simp only [hne, ↓reduceIte, h2, h3, and_self]; omega
    have h3h_den : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 then 1
            else if i + 1 + (r.1 - i + k) ≤ j.1 ∧ j.1 < n - 1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (2 * n - r.1 - i - 1) - k - 1) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_B_block3 n i (r.1 - i + k) (by omega) (by omega)]; omega
    rw [h3l_num, h3l_den, h3h_num, h3h_den]
    have htel_l := prod_range_shift_dec2 (2 * n - 2 * i) (r.1 - i) (by omega)
    have htel_h := prod_range_shift_dec (2 * n - r.1 - i - 1) (n - 1 - r.1) (by omega)
    rw [show 2 * n - 2 * i - (r.1 - i) = 2 * n - r.1 - i by omega] at htel_l
    rw [show 2 * n - r.1 - i - 1 - (n - 1 - r.1) = n - i by omega] at htel_h
    have hpos : 0 < 2 * n - r.1 - i - 1 := by omega
    have hmul : (2 * n - r.1 - i - 1) * ((2 * n - r.1 - i) * (n - i) *
          (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d) *
           listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k))) =
        (2 * n - r.1 - i - 1) * ((2 * n - 2 * i) * (2 * n - 2 * i - 1) *
          (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d - 2) *
           listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k - 1))) := by
      calc (2 * n - r.1 - i - 1) * ((2 * n - r.1 - i) * (n - i) *
            (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d) *
             listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k)))
          = ((2 * n - r.1 - i) * (2 * n - r.1 - i - 1) *
              listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d)) *
            ((n - i) * listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = ((2 * n - 2 * i) * (2 * n - 2 * i - 1) *
              listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d - 2)) *
            ((2 * n - r.1 - i - 1) * listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k - 1)) := by
            rw [htel_l, htel_h]
        _ = (2 * n - r.1 - i - 1) * ((2 * n - 2 * i) * (2 * n - 2 * i - 1) *
              (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i - d - 2) *
               listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - 1 - k - 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  -- Combine hB1, hB2_num/den, hB3 and cancel (n - i) * (2n - 2i - 1) > 0
  rw [hB2_num, hB2_den]
  have hpos : 0 < (n - i) * (2 * n - 2 * i - 1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hrearr : ∀ A B : Nat,
      (n - i) * (2 * n - 2 * i - 1) * ((r.1 - i + 1) * (2 * n - r.1 - i) * (A * (2 * n - 2 * i + 1) * B)) =
      ((r.1 - i + 1) * A) * ((2 * n - r.1 - i) * (n - i) * B) * ((2 * n - 2 * i - 1) * (2 * n - 2 * i + 1)) :=
    fun _ _ => by ac_rfl
  rw [hrearr, hB1, hB3]
  ac_rfl

lemma part2_B (n : Nat) (hn : 2 ≤ n) :
    (∀ r : Fin n, minNontrivialDim (.B n hn) * weylDen (.B n hn) ≤ weylNum (.B n hn) (fundWeight r)) ∧
    ∃ r : Fin n, weylNum (.B n hn) (fundWeight r) = minNontrivialDim (.B n hn) * weylDen (.B n hn) := by
  have hpow2 : ∀ k, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 2
      · subst hk2; decide
      · have := ih (by omega); rw [Nat.pow_succ]; omega
  -- Helper: (2n+1) * ∏_{i ≤ r} (r - i + 1)(2n - r - i) ≤ ∏_{i ≤ r} (2n - 2i + 1)(2n - 2i)
  have hB_ineq : ∀ r : Fin n, r.1 < n - 1 →
      (2 * n + 1) * listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i)) ≤
      listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) := by
    intro r hr
    -- Rewrite RHS as ∏_{k < 2r+2} (2n + 1 - k) = (∏_{k < r+1} (2n + 1 - k)) * (∏_{i < r+1} (2n - r - i))
    have hsplit_rhs :
        listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) =
        listProd ((List.range (r.1 + 1)).map fun i => 2 * n - i + 1) *
        listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i) := by
      have h2r : ∀ m, m ≤ n →
          listProd ((List.range m).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) =
          listProd ((List.range (2 * m)).map fun k => 2 * n + 1 - k) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.map_append, listProd_append, ih (by omega)]
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.map_append, listProd_append,
            List.range_succ, List.map_append, listProd_append]
          simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one, Nat.mul_assoc]
          congr 1; congr 1 <;> omega
      rw [h2r (r.1 + 1) (by omega), show 2 * (r.1 + 1) = (r.1 + 1) + (r.1 + 1) by omega,
        listProd_range_split (r.1 + 1) (r.1 + 1)]
      congr 1
      · congr 1; exact List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
      · congr 1; exact List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
    rw [hsplit_rhs, listProd_map_mul]
    have hlin := falling_ge_linear (2 * n) r.1 (by omega)
    calc (2 * n + 1) * (listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) *
            listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i))
        = ((2 * n + 1) * listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1)) *
            listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i) := by
          rw [Nat.mul_assoc]
      _ ≤ listProd ((List.range (r.1 + 1)).map fun i => 2 * n - i + 1) *
            listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i) :=
          Nat.mul_le_mul_right _ hlin
  refine ⟨fun r => ?_, ?_⟩
  · by_cases hr : r.1 < n - 1
    · have heq := weylNum_B_fund n hn r hr
      have hpos : 0 < listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i)) :=
        listProd_pos fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          have := List.mem_range.mp hi
          exact Nat.mul_pos (by omega) (by omega)
      have hmin_le : minNontrivialDim (.B n hn) ≤ 2 * n + 1 := by
        dsimp only [minNontrivialDim]; split <;> omega
      have hmul : listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i)) *
            (minNontrivialDim (.B n hn) * weylDen (.B n hn)) ≤
          listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i)) *
            weylNum (.B n hn) (fundWeight r) := by
        rw [heq]
        calc _ ≤ ((2 * n + 1) * listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i))) *
                weylDen (.B n hn) := by
              have hre : ∀ A B C : Nat, A * (B * C) = B * A * C := fun _ _ _ => by ac_rfl
              rw [hre]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmin_le)
          _ ≤ _ := Nat.mul_le_mul_right _ (hB_ineq r hr)
      exact Nat.le_of_mul_le_mul_left hmul hpos
    · have hrn : r = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrn]
      have hsp := weylNum_B_spin n hn
      have hle : minNontrivialDim (.B n hn) ≤ 2 ^ n := by
        dsimp only [minNontrivialDim]
        by_cases hn2 : n = 2
        · subst hn2; simp
        · simp only [hn2, ↓reduceIte]
          exact hpow2 n (by omega)
      exact hsp ▸ Nat.mul_le_mul_right _ hle
  · by_cases hn2 : n = 2
    · subst hn2
      exact ⟨⟨1, by omega⟩, weylNum_B_spin 2 (by omega)⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have heq := weylNum_B_fund n hn ⟨0, by omega⟩ (by dsimp; omega)
      dsimp only at heq
      simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one,
        Nat.sub_zero, Nat.mul_zero, Nat.one_mul] at heq
      have hpos : 0 < 2 * n := by omega
      have hres : weylNum (.B n hn) (fundWeight (n := n) ⟨0, by omega⟩) = (2 * n + 1) * weylDen (.B n hn) :=
        Nat.eq_of_mul_eq_mul_left hpos (heq.trans (by ac_rfl))
      have hmin : minNontrivialDim (.B n hn) = 2 * n + 1 := by simp [minNontrivialDim, hn2]
      rw [hmin]
      exact hres

/-! #### Type `C_n` minimal dimension -/

private lemma corootEval_C_block3 (n i d : Nat) (hi : i < n) (hd : d < n - i - 1) :
    corootEval (fun k : Fin n =>
      if i + 1 + d ≤ k.1 then 2
      else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1) = 2 * n - 2 * i - d - 1 := by
  unfold corootEval
  have h1 : finSumNat (fun k : Fin n =>
      (if i + 1 + d ≤ k.1 then 2 else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) * 1) =
      finSumNat (fun k : Fin n =>
        (if i ≤ k.1 ∧ k.1 < n then 1 else 0) + (if i + 1 + d ≤ k.1 ∧ k.1 < n then 1 else 0)) := by
    refine finSumNat_congr fun k => ?_
    have hk := k.2
    by_cases h2 : i + 1 + d ≤ k.1
    · have h3 : i ≤ k.1 := by omega
      simp [h2, h3, hk]
    · by_cases h3 : i ≤ k.1 ∧ k.1 < i + 1 + d
      · simp [h2, h3, hk]
      · have h4 : ¬ (i ≤ k.1) := by omega
        simp [h2, h4]
  rw [h1, finSumNat_add, finSumNat_ite_interval i n (by omega) (Nat.le_refl n),
    finSumNat_ite_interval (i + 1 + d) n (by omega) (Nat.le_refl n)]
  omega

lemma weylNum_C_fund (n : Nat) (hn : 3 ≤ n) (r : Fin n) :
    listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1)) *
      weylNum (.C n hn) (fundWeight r) =
    listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) *
      weylDen (.C n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsC]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  have hcomb : ∀ (f1 f2 f3 : Nat → Nat),
      listProd ((List.range n).map f1) * listProd ((List.range n).map f2) * listProd ((List.range n).map f3) =
      listProd ((List.range n).map fun i => f1 i * f2 i * f3 i) := by
    intro f1 f2 f3; rw [← listProd_map_mul, ← listProd_map_mul]
  rw [hcomb, hcomb]
  have hsplit : n = (r.1 + 1) + (n - (r.1 + 1)) := by omega
  rw [listProd_range_split_eq hsplit, listProd_range_split_eq hsplit]
  have htail_eq :
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) *
        corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 then 1 else 0) (fun j => fundWeight r j + 1) *
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if r.1 + 1 + k + 1 + d ≤ j.1 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1))) =
      listProd ((List.range (n - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1)) *
        corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 then 1 else 0) (fun _ => 1) *
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if r.1 + 1 + k + 1 + d ≤ j.1 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1))) := by
    congr 1; refine List.map_congr_left fun k _ => ?_
    congr 1; congr 1
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [this]
    · rw [corootEval_fundWeight_add_one]
      have : ¬ (r.1 + 1 + k ≤ r.1) := by omega
      simp [this]
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have h1 : ¬ (r.1 + 1 + k + 1 + d ≤ r.1) := by omega
      have h2 : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [h1, h2]
  rw [htail_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  congr 1
  rw [← listProd_map_mul, ← listProd_map_mul]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hir : i ≤ r.1 := by have := List.mem_range.mp hi; omega
  -- Case split: r.1 = n - 1 vs r.1 < n - 1
  by_cases hrn : r.1 = n - 1
  · -- When r.1 = n - 1: Block 1 has all d < n - i - 1 = r.1 - i (unchanged),
    -- Block 2 has (n - i + 1) / (n - i), Block 3 has all d < n - i - 1 with c3 = 2!
    have hB1 : listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one]
      have : ¬ (i ≤ r.1 ∧ r.1 < i + 1 + d) := by omega
      simp [this]
    have hB2_den : corootEval (fun j : Fin n => if i ≤ j.1 then 1 else 0) (fun _ => 1) = n - i := by
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < n then 1 else 0) :=
        finSumNat_congr fun j => by simp [j.2]
      rw [h1, finSumNat_ite_interval i n (by omega) (Nat.le_refl n)]
    have hB2_num : corootEval (fun j : Fin n => if i ≤ j.1 then 1 else 0)
        (fun j => fundWeight r j + 1) = n - i + 1 := by
      rw [corootEval_fundWeight_add_one, hB2_den]
      have : i ≤ r.1 := by omega
      simp [this]; omega
    have hB3_num : listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if i + 1 + d ≤ j.1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - i - 1)).map fun d => (2 * n - 2 * i + 1) - d) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one, corootEval_C_block3 n i d (by omega) hd']
      have : i + 1 + d ≤ r.1 := by omega
      simp only [this, ↓reduceIte]; omega
    have hB3_den : listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if i + 1 + d ≤ j.1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (n - i - 1)).map fun d => (2 * n - 2 * i + 1) - d - 2) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_C_block3 n i d (by omega) hd']; omega
    rw [hB1, hB2_num, hB2_den, hB3_num, hB3_den]
    have htel := prod_range_shift_dec2 (2 * n - 2 * i + 1) (n - i - 1) (by omega)
    rw [show 2 * n - 2 * i + 1 - (n - i - 1) = n - i + 2 by omega,
        show n - i + 2 - 1 = n - i + 1 by omega,
        show 2 * n - 2 * i + 1 - 1 = 2 * n - 2 * i by omega] at htel
    have heq1 : r.1 - i + 1 = n - i := by omega
    have heq2 : 2 * n - r.1 - i + 1 = n - i + 2 := by omega
    rw [heq1, heq2]
    have hrearr : ∀ A B : Nat, (n - i) * (n - i + 2) * (A * (n - i + 1) * B) =
        (n - i) * A * ((n - i + 2) * (n - i + 1) * B) := fun _ _ => by ac_rfl
    rw [hrearr, htel]
    ac_rfl
  · -- r.1 < n - 1
    have hd1 : n - i - 1 = (r.1 - i) + (n - 1 - r.1) := by omega
    have hB1 : (r.1 - i + 1) *
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        (n - i) *
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) := by
      rw [hd1, listProd_range_split (r.1 - i) (n - 1 - r.1), listProd_range_split (r.1 - i) (n - 1 - r.1)]
      have hlow : listProd ((List.range (r.1 - i)).map fun d =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight r j + 1)) =
          listProd ((List.range (r.1 - i)).map fun d =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        rw [corootEval_fundWeight_add_one]
        have := List.mem_range.mp hd
        have : ¬ (i ≤ r.1 ∧ r.1 < i + 1 + d) := by omega
        simp [this]
      rw [hlow]
      have hnh : listProd ((List.range (n - 1 - r.1)).map fun k =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
              (fun j => fundWeight r j + 1)) =
          listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k + 1) := by
        congr 1; refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range.mp hk
        rw [corootEval_fundWeight_add_one]
        have hcond : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
        simp only [hcond, and_self, ↓reduceIte]
        unfold corootEval
        have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
            finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
          finSumNat_congr fun j => Nat.mul_one _
        rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
        omega
      have hdh : listProd ((List.range (n - 1 - r.1)).map fun k =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
              (fun _ => 1)) =
          listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k) := by
        congr 1; refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range.mp hk
        unfold corootEval
        have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
            finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
          finSumNat_congr fun j => Nat.mul_one _
        rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
        omega
      rw [hnh, hdh]
      have htel := prod_range_shift_inc (r.1 - i + 1) (n - 1 - r.1)
      rw [show r.1 - i + 1 + (n - 1 - r.1) = n - i by omega] at htel
      rw [Nat.mul_left_comm, htel, Nat.mul_left_comm]
    have hB2_den : corootEval (fun j : Fin n => if i ≤ j.1 then 1 else 0) (fun _ => 1) = n - i := by
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < n then 1 else 0) :=
        finSumNat_congr fun j => by simp [j.2]
      rw [h1, finSumNat_ite_interval i n (by omega) (Nat.le_refl n)]
    have hB2_num : corootEval (fun j : Fin n => if i ≤ j.1 then 1 else 0)
        (fun j => fundWeight r j + 1) = n - i + 1 := by
      rw [corootEval_fundWeight_add_one, hB2_den]; simp [hir]; omega
    have hB3 : (2 * n - r.1 - i + 1) * (n - i + 1) *
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if i + 1 + d ≤ j.1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        (2 * n - 2 * i + 1) * (2 * n - 2 * i) *
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun j : Fin n =>
            if i + 1 + d ≤ j.1 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) := by
      rw [hd1, listProd_range_split (r.1 - i) (n - 1 - r.1), listProd_range_split (r.1 - i) (n - 1 - r.1)]
      have h3l_num : listProd ((List.range (r.1 - i)).map fun d =>
            corootEval (fun j : Fin n =>
              if i + 1 + d ≤ j.1 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight r j + 1)) =
          listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i + 1) - d) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        have hd' := List.mem_range.mp hd
        rw [corootEval_fundWeight_add_one, corootEval_C_block3 n i d (by omega) (by omega)]
        have : i + 1 + d ≤ r.1 := by omega
        simp only [this, ↓reduceIte]; omega
      have h3l_den : listProd ((List.range (r.1 - i)).map fun d =>
            corootEval (fun j : Fin n =>
              if i + 1 + d ≤ j.1 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
              (fun _ => 1)) =
          listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i + 1) - d - 2) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        have hd' := List.mem_range.mp hd
        rw [corootEval_C_block3 n i d (by omega) (by omega)]; omega
      have h3h_num : listProd ((List.range (n - 1 - r.1)).map fun k =>
            corootEval (fun j : Fin n =>
              if i + 1 + (r.1 - i + k) ≤ j.1 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
              (fun j => fundWeight r j + 1)) =
          listProd ((List.range (n - 1 - r.1)).map fun k => (2 * n - r.1 - i) - k) := by
        congr 1; refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range.mp hk
        rw [corootEval_fundWeight_add_one, corootEval_C_block3 n i (r.1 - i + k) (by omega) (by omega)]
        have h1 : ¬ (i + 1 + (r.1 - i + k) ≤ r.1) := by omega
        have h2 : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
        simp only [h1, ↓reduceIte, h2, and_self]; omega
      have h3h_den : listProd ((List.range (n - 1 - r.1)).map fun k =>
            corootEval (fun j : Fin n =>
              if i + 1 + (r.1 - i + k) ≤ j.1 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
              (fun _ => 1)) =
          listProd ((List.range (n - 1 - r.1)).map fun k => (2 * n - r.1 - i) - k - 1) := by
        congr 1; refine List.map_congr_left fun k hk => ?_
        have hk' := List.mem_range.mp hk
        rw [corootEval_C_block3 n i (r.1 - i + k) (by omega) (by omega)]; omega
      rw [h3l_num, h3l_den, h3h_num, h3h_den]
      have htel_l := prod_range_shift_dec2 (2 * n - 2 * i + 1) (r.1 - i) (by omega)
      have htel_h := prod_range_shift_dec (2 * n - r.1 - i) (n - 1 - r.1) (by omega)
      rw [show 2 * n - 2 * i + 1 - (r.1 - i) = 2 * n - r.1 - i + 1 by omega,
          show 2 * n - r.1 - i + 1 - 1 = 2 * n - r.1 - i by omega,
          show 2 * n - 2 * i + 1 - 1 = 2 * n - 2 * i by omega] at htel_l
      rw [show 2 * n - r.1 - i - (n - 1 - r.1) = n - i + 1 by omega] at htel_h
      have hpos : 0 < 2 * n - r.1 - i := by omega
      have hmul : (2 * n - r.1 - i) * ((2 * n - r.1 - i + 1) * (n - i + 1) *
            (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i + 1 - d) *
             listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - k))) =
          (2 * n - r.1 - i) * ((2 * n - 2 * i + 1) * (2 * n - 2 * i) *
            (listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i + 1 - d - 2) *
             listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - k - 1))) := by
        calc _ = ((2 * n - r.1 - i + 1) * (2 * n - r.1 - i) *
                  listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i + 1 - d)) *
                 ((n - i + 1) * listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - k)) := by
               simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = ((2 * n - 2 * i + 1) * (2 * n - 2 * i) *
                  listProd ((List.range (r.1 - i)).map fun d => 2 * n - 2 * i + 1 - d - 2)) *
                 ((2 * n - r.1 - i) * listProd ((List.range (n - 1 - r.1)).map fun k => 2 * n - r.1 - i - k - 1)) := by
               rw [htel_l, htel_h]
          _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      exact Nat.eq_of_mul_eq_mul_left hpos hmul
    rw [hB2_num, hB2_den]
    have hpos : 0 < (n - i) * (n - i + 1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hrearr : ∀ A B : Nat,
        (n - i) * (n - i + 1) * ((r.1 - i + 1) * (2 * n - r.1 - i + 1) * (A * (n - i + 1) * B)) =
        ((r.1 - i + 1) * A) * ((2 * n - r.1 - i + 1) * (n - i + 1) * B) * ((n - i) * (n - i + 1)) :=
      fun _ _ => by ac_rfl
    rw [hrearr, hB1, hB3]
    ac_rfl

lemma part2_C (n : Nat) (hn : 3 ≤ n) :
    (∀ r : Fin n, (2 * n) * weylDen (.C n hn) ≤ weylNum (.C n hn) (fundWeight r)) ∧
    weylNum (.C n hn) (fundWeight (n := n) ⟨0, by omega⟩) = (2 * n) * weylDen (.C n hn) := by
  refine ⟨fun r => ?_, ?_⟩
  · have heq := weylNum_C_fund n hn r
    have hpos : 0 < listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1)) :=
      listProd_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        have := List.mem_range.mp hi
        exact Nat.mul_pos (by omega) (by omega)
    -- Show 2n * ∏_{i ≤ r} (r - i + 1)(2n - r - i + 1) ≤ ∏_{i ≤ r} (2n - 2i + 1)(2n - 2i)
    have hineq : 2 * n * listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1)) ≤
        listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) := by
      have h2r : ∀ m, m ≤ n →
          listProd ((List.range m).map fun i => (2 * n - 2 * i + 1) * (2 * n - 2 * i)) =
          listProd ((List.range (2 * m)).map fun k => 2 * n + 1 - k) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.range_succ, List.map_append, listProd_append, ih (by omega)]
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.map_append, listProd_append,
            List.range_succ, List.map_append, listProd_append]
          simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one, Nat.mul_assoc]
          congr 1; congr 1 <;> omega
      have hrhs_c : listProd ((List.range (2 * (r.1 + 1))).map fun k => 2 * n + 1 - k) =
          listProd ((List.range r.1).map fun k => 2 * n + 1 - k) *
          listProd ((List.range (r.1 + 1)).map fun k => 2 * n + 1 - (r.1 + k)) *
          (2 * n + 1 - (r.1 + (r.1 + 1))) := by
        rw [show 2 * (r.1 + 1) = r.1 + (r.1 + 1) + 1 by omega,
          List.range_succ, List.map_append, listProd_append, listProd_range_split r.1 (r.1 + 1)]
        simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one]
      rw [h2r (r.1 + 1) (by omega), hrhs_c]
      have hmid : listProd ((List.range (r.1 + 1)).map fun k => 2 * n + 1 - (r.1 + k)) =
          listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i + 1) := by
        congr 1; exact List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
      rw [hmid, listProd_map_mul]
      -- Cancel ∏_{i ≤ r} (2n - r - i + 1), need 2n * (r+1)! ≤ (∏_{k < r} (2n + 1 - k)) * (2n - 2r)
      have hcore : 2 * n * listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) ≤
          listProd ((List.range r.1).map fun k => 2 * n + 1 - k) * (2 * n + 1 - (r.1 + (r.1 + 1))) := by
        by_cases hr0 : r.1 = 0
        · rw [hr0]; simp [listProd]
        · -- r.1 ≥ 1: use falling_ge_linear on (2n - 1) and (r.1 - 1), or direct induction on r.1 ≥ 1
          obtain ⟨m, hm⟩ : ∃ m, r.1 = m + 1 := ⟨r.1 - 1, by omega⟩
          rw [hm]
          have hlin := falling_ge_linear (2 * n) m (by omega)
          -- (2n + 1) * (m + 1)! ≤ ∏_{i ≤ m} (2n + 1 - i) = ∏_{k < m + 1} (2n + 1 - k)
          have hprod_eq : listProd ((List.range (m + 1)).map fun k => 2 * n + 1 - k) =
              listProd ((List.range (m + 1)).map fun i => 2 * n - i + 1) := by
            congr 1; exact List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          have hfac : listProd ((List.range (m + 1 + 1)).map fun i => m + 1 - i + 1) =
              (m + 2) * listProd ((List.range (m + 1)).map fun i => m - i + 1) := by
            rw [listProd_range_split_eq (a := 1) (b := m + 1) (by omega)]
            simp only [List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one, Nat.sub_zero]
            congr 1; congr 1
            exact List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega
          rw [hprod_eq, hfac]
          have hlast : 2 * n + 1 - (m + 1 + (m + 1 + 1)) = 2 * n - 2 * m - 2 := by omega
          rw [hlast]
          -- Need 2n * (m + 2) ≤ (2n + 1) * (2n - 2m - 2)?
          -- Wait: for m = n - 2 (r = n - 1), 2n - 2m - 2 = 2, so RHS = 2 * (2n + 1) < 2n * n!
          -- Better: prove by induction on m < n - 1 that
          -- 2 * n * (m + 2)! ≤ (∏_{k < m + 1} (2n + 1 - k)) * (2n - 2m - 2)!
          -- Wait: at m = 0 (r = 1): 2n * 2 ≤ (2n + 1) * (2n - 2) = 4n^2 - 2n - 2 (true for n ≥ 3!).
          -- Actually for general m < n - 1, use:
          -- (2n + 1 - k) ≥ (2n - m) for all k ≤ m, wait no, even simpler:
          -- ∏_{k < m + 1} (2n + 1 - k) ≥ (2n + 1) * ... * (2n + 1 - m).
          -- Pair each (m + 2 - j) in (m + 2)! with (2n + 1 - j):
          -- (2n + 1 - 0) = 2n + 1, and for 1 ≤ j ≤ m: 2n + 1 - j ≥ m + 3 - j > m + 2 - j!
          -- Wait: for m = n - 2 (r = n - 1): 2n - 2m - 2 = 2, and
          -- 2n * (n)! ≤ (2n + 1) * (2n) * (2n - 1) * ... * (n + 3) * 2
          -- Cancel 2n: n! ≤ (2n + 1) * (2n - 1) * ... * (n + 3) * 2!
          -- Notice for j = 0 .. m - 1: (2n - j) ≥ (n + 2) > (m + 1 - j) = (n - 1 - j),
          -- AND (2n + 1) * 2 ≥ 2 * (m + 2) = 2n!
          -- So we just split off k = 0 (which is 2n + 1) and compare:
          -- 2 * n * (m + 2) * (m + 1)! ≤ (2n + 1) * (∏_{j < m} (2n - j)) * (2n - 2m - 2)
          -- No, for m = n - 2: 2n * n = 2n^2, while (2n+1) * 2 = 4n + 2 < 2n^2!
          -- Instead, split off k = 0 (2n+1) AND k = 1 (2n) when m ≥ 1!
          -- For m = 0: 2n * 2 ≤ (2n + 1) * (2n - 2) (checked by nlinarith / omega? 4n ≤ 4n^2 - 2n - 2).
          -- For m ≥ 1: 2n * (m + 2) * (m + 1)!
          --   ≤ 2n * (2n + 1) * (2n - 2m - 2) * ∏_{j=0}^{m-2} (2n - 1 - j)
          --   Wait: ∏_{j=0}^{m-1} (2n - j) = 2n * ∏_{j=0}^{m-2} (2n - 1 - j)!
          --   Cancel 2n!! Then we need:
          --   (m + 2) * (m + 1)! ≤ (2n + 1) * (2n - 2m - 2) * ∏_{j=0}^{m-2} (2n - 1 - j)
          --   Wait: (m + 2) * (m + 1)! has (m + 2) * (m + 1) * m * ... * 2 * 1 (m + 1 factors ≥ 2),
          --   while RHS has (2n + 1) * (2n - 2m - 2) * (2n - 1) * ... * (2n - m + 1) (m + 1 factors)!
          --   Compare factor by factor:
          --   - 2n + 1 ≥ m + 2
          --   - 2n - 2m - 2 ≥ 2
          --   - For j = 0 .. m - 2: 2n - 1 - j ≥ m + 1 - j (since 2n - 1 ≥ m + 1, in fact 2n - 1 - j ≥ n + 2 > m + 1 - j)!
          --   ONLY factor left on LHS is (m + 1) vs 2, wait: we have (m + 1) factors on LHS:
          --   (m + 2), (m + 1), m, ..., 2, and on RHS:
          --   (2n + 1), (2n - 2m - 2), (2n - 1), ..., (2n - m + 1)!
          --   Pair (m + 2) ≤ 2n + 1, and (m + 1) * 2 ... wait:
          --   (2n + 1) * (2n - 2m - 2) ≥ (m + 2) * (m + 1)? At m = n - 2: (2n+1)*2 = 4n+2 vs n*(n-1), false for n ≥ 6!
          --   Instead pair 2 ≤ 2n - 2m - 2, and (m + 2) ≤ 2n + 1, and (m + 1) ≤ 2n - 1, ..., 3 ≤ 2n - m + 1!!
          --   COUNT THE FACTORS!!
          --   LHS = (m + 2) * (m + 1) * m * ... * 3 * 2 * 1!
          --   - 2 ≤ 2n - 2m - 2 (since m ≤ n - 2 ⇒ 2n - 2m - 2 ≥ 2!)
          --   - (m + 2) ≤ 2n + 1
          --   - (m + 1) ≤ 2n - 1
          --   - m ≤ 2n - 2
          --   - ...
          --   - 3 ≤ 2n - (m - 1) = 2n - m + 1!
          --   OH!! THAT'S AN EXACT 1-TO-1 FACTORWISE INEQUALITY FOR EVERY m ≥ 1!!
          by_cases hm0 : m = 0
          · subst hm0
            simp only [List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one, Nat.sub_zero,
              Nat.mul_zero, Nat.zero_add]
            have : 4 * n ≤ (2 * n + 1) * (2 * n - 2) := by
              have h1 : 2 * n - 2 ≥ 4 := by omega
              have h2 : 4 * (2 * n + 1) ≤ (2 * n - 2) * (2 * n + 1) := Nat.mul_le_mul_right _ h1
              rw [Nat.mul_comm (2 * n - 2)] at h2; omega
            omega
          · -- m ≥ 1: split off k = 0 (2n+1) and k = 1 (2n) from RHS, and (m+2), 2, 1 from LHS!
            have hrhs_split : listProd ((List.range (m + 1)).map fun i => 2 * n - i + 1) =
                (2 * n + 1) * (2 * n) * listProd ((List.range (m - 1)).map fun j => 2 * n - 1 - j) := by
              rw [listProd_range_split_eq (a := 2) (b := m - 1) (by omega)]
              have h2 : listProd ((List.range 2).map fun i => 2 * n - i + 1) = (2 * n + 1) * (2 * n) := by
                simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
                  List.map_cons, List.map_nil, listProd_append, listProd, Nat.mul_one, Nat.sub_zero]
                rw [show 2 * n - 1 + 1 = 2 * n by omega]
              rw [h2]
              congr 1; congr 1
              exact List.map_congr_left fun j hj => by have := List.mem_range.mp hj; omega
            have hlhs_split : listProd ((List.range (m + 1)).map fun i => m - i + 1) =
                listProd ((List.range (m - 1)).map fun j => m + 1 - j) * 2 := by
              rw [listProd_range_split_eq (a := m - 1) (b := 2) (by omega)]
              have h2 : listProd ((List.range 2).map fun k => m - (m - 1 + k) + 1) = 2 := by
                simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
                  List.map_cons, List.map_nil, listProd_append, listProd, Nat.mul_one, Nat.add_zero]
                rw [show m - (m - 1) + 1 = 2 by omega, show m - (m - 1 + 1) + 1 = 1 by omega]
              rw [h2]
              congr 1; congr 1
              exact List.map_congr_left fun j hj => by have := List.mem_range.mp hj; omega
            rw [hrhs_split, hlhs_split]
            have hmid_le : listProd ((List.range (m - 1)).map fun j => m + 1 - j) ≤
                listProd ((List.range (m - 1)).map fun j => 2 * n - 1 - j) :=
              listProd_le_listProd fun j hj => by have := List.mem_range.mp hj; omega
            have h1 : m + 2 ≤ 2 * n + 1 := by omega
            have h2 : 2 ≤ 2 * n - 2 * m - 2 := by omega
            calc 2 * n * ((m + 2) * (listProd ((List.range (m - 1)).map fun j => m + 1 - j) * 2))
                = (2 * n) * ((m + 2) * 2 * listProd ((List.range (m - 1)).map fun j => m + 1 - j)) := by ac_rfl
              _ ≤ (2 * n) * ((2 * n + 1) * (2 * n - 2 * m - 2) *
                    listProd ((List.range (m - 1)).map fun j => 2 * n - 1 - j)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hmid_le)
              _ = (2 * n + 1) * (2 * n) * listProd ((List.range (m - 1)).map fun j => 2 * n - 1 - j) *
                    (2 * n - 2 * m - 2) := by ac_rfl
      calc 2 * n * (listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1) *
              listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i + 1))
          = (2 * n * listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1)) *
              listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i + 1) := by
            rw [← Nat.mul_assoc]
        _ ≤ (listProd ((List.range r.1).map fun k => 2 * n + 1 - k) * (2 * n + 1 - (r.1 + (r.1 + 1)))) *
              listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i + 1) :=
            Nat.mul_le_mul_right _ hcore
        _ = listProd ((List.range r.1).map fun k => 2 * n + 1 - k) *
              listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i + 1) *
              (2 * n + 1 - (r.1 + (r.1 + 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
    have hmul : listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1)) *
          (2 * n * weylDen (.C n hn)) ≤
        listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1)) *
          weylNum (.C n hn) (fundWeight r) := by
      rw [heq]
      calc _ = (2 * n * listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i + 1))) *
                weylDen (.C n hn) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ hineq
    exact Nat.le_of_mul_le_mul_left hmul hpos
  · have heq := weylNum_C_fund n hn ⟨0, by omega⟩
    dsimp only at heq
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one,
      Nat.sub_zero, Nat.mul_zero, Nat.one_mul] at heq
    have hpos : 0 < 2 * n + 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos (heq.trans (by ac_rfl))

/-! #### Type `D_n` minimal dimension -/

private lemma corootEval_D_block2 (n i : Nat) (hn : 4 ≤ n) (hi : i < n - 1) :
    corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)
      (fun _ => 1) = n - 1 - i := by
  unfold corootEval
  have h1 : finSumNat (fun k : Fin n =>
      (if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) * 1) =
      finSumNat (fun k : Fin n =>
        (if k = ⟨n - 1, by omega⟩ then 1 else 0) + (if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)) := by
    refine finSumNat_congr fun k => ?_
    by_cases hk : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hk
      simp [hkeq]; omega
    · have hkne : k ≠ ⟨n - 1, by omega⟩ := fun h => hk (congrArg Fin.val h)
      by_cases h2 : i ≤ k.1 ∧ k.1 < n - 2 <;> simp [hk, hkne, h2]
  rw [h1, finSumNat_add, finSumNat_single]
  by_cases hi2 : i ≤ n - 2
  · rw [finSumNat_ite_interval i (n - 2) hi2 (by omega)]; omega
  · have h0 : finSumNat (fun k : Fin n => if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) = 0 := by
      rw [finSumNat_congr (g := fun _ => 0) (fun k => by simp [show ¬ (i ≤ k.1 ∧ k.1 < n - 2) by omega]), finSumNat_zero]
    rw [h0]; omega

private lemma corootEval_D_block3 (n i d : Nat) (hn : 4 ≤ n) (hi : i < n - 1) (hd : d < n - 2 - i) :
    corootEval (fun k : Fin n =>
      if k.1 = n - 1 ∨ k.1 = n - 2 then 1
      else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
      else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1) = 2 * n - 2 * i - d - 3 := by
  unfold corootEval
  have h1 : finSumNat (fun k : Fin n =>
      (if k.1 = n - 1 ∨ k.1 = n - 2 then 1
       else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
       else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) * 1) =
      finSumNat (fun k : Fin n =>
        ((if k = ⟨n - 1, by omega⟩ then 1 else 0) + (if k = ⟨n - 2, by omega⟩ then 1 else 0)) +
        ((if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0) + (if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 1 else 0))) := by
    refine finSumNat_congr fun k => ?_
    by_cases hk1 : k.1 = n - 1
    · have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext hk1
      rw [hkeq]
      simp [show n - 1 ≠ n - 2 by omega, show ¬ (i ≤ n - 1 ∧ n - 1 < n - 2) by omega,
        show ¬ (i + 1 + d ≤ n - 1 ∧ n - 1 < n - 2) by omega]
    · by_cases hk2 : k.1 = n - 2
      · have hkeq : k = ⟨n - 2, by omega⟩ := Fin.ext hk2
        rw [hkeq]
        simp [show n - 2 ≠ n - 1 by omega]
      · have hkne1 : k ≠ ⟨n - 1, by omega⟩ := fun h => hk1 (congrArg Fin.val h)
        have hkne2 : k ≠ ⟨n - 2, by omega⟩ := fun h => hk2 (congrArg Fin.val h)
        by_cases h2 : i + 1 + d ≤ k.1 ∧ k.1 < n - 2
        · have h3 : i ≤ k.1 ∧ k.1 < n - 2 := by omega
          simp [hk1, hk2, hkne1, hkne2, h2, h3]
        · by_cases h3 : i ≤ k.1 ∧ k.1 < i + 1 + d
          · have h4 : i ≤ k.1 ∧ k.1 < n - 2 := by omega
            have h5 : ¬ (i + 1 + d ≤ k.1) := by omega
            simp [hk1, hk2, hkne1, hkne2, h3, h4, h5]
          · have h4 : ¬ (i ≤ k.1 ∧ k.1 < n - 2) := by omega
            simp [hk1, hk2, hkne1, hkne2, h2, h3, h4]
  rw [h1, finSumNat_add, finSumNat_add, finSumNat_add, finSumNat_single, finSumNat_single,
    finSumNat_ite_interval i (n - 2) (by omega) (by omega),
    finSumNat_ite_interval (i + 1 + d) (n - 2) (by omega) (by omega)]
  omega

lemma weylNum_D_spin1 (n : Nat) (hn : 4 ≤ n) :
    weylNum (.D n hn) (fundWeight (n := n) ⟨n - 1, by omega⟩) = 2 ^ (n - 1) * weylDen (.D n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsD]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  -- Block 1 unchanged
  have hb1 : listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1))) =
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1))) := by
    congr 1; refine List.map_congr_left fun i hi => ?_
    congr 1; refine List.map_congr_left fun d hd => ?_
    have hi' := List.mem_range.mp hi; have hd' := List.mem_range.mp hd
    rw [corootEval_fundWeight_add_one]
    have : ¬ (i ≤ n - 1 ∧ n - 1 < i + 1 + d) := by omega
    simp [this]
  rw [hb1]
  -- Combine Block 2 and Block 3 over i ∈ range (n - 1): each i gives factor 2!
  have hb23 :
      listProd ((List.range (n - 1)).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)
          (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1)) *
      listProd ((List.range (n - 1)).map fun i =>
        listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1))) =
      2 ^ (n - 1) *
      (listProd ((List.range (n - 1)).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)
          (fun _ => 1)) *
      listProd ((List.range (n - 1)).map fun i =>
        listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)))) := by
    have hpow : 2 ^ (n - 1) = listProd ((List.range (n - 1)).map fun _ => 2) := by
      generalize n - 1 = m; induction m with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, listProd_append, ← ih]
        simp [listProd, Nat.pow_succ]
    rw [hpow, ← listProd_map_mul, ← listProd_map_mul, ← listProd_map_mul]
    congr 1; refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    rw [corootEval_fundWeight_add_one, corootEval_D_block2 n i hn hi']
    simp only [↓reduceIte]
    have hnum3 : listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 1, by omega⟩ j + 1)) =
        listProd ((List.range (n - 2 - i)).map fun d => (2 * n - 2 * i - 2) - d) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one, corootEval_D_block3 n i d hn hi' hd']
      simp only [true_or, ↓reduceIte]; omega
    have hden3 : listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun _ => 1)) =
        listProd ((List.range (n - 2 - i)).map fun d => (2 * n - 2 * i - 2) - d - 1) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_D_block3 n i d hn hi' hd']; omega
    rw [hnum3, hden3]
    have htel := prod_range_shift_dec (2 * n - 2 * i - 2) (n - 2 - i) (by omega)
    rw [show 2 * n - 2 * i - 2 - (n - 2 - i) = n - i by omega] at htel
    rw [show 1 + (n - 1 - i) = n - i by omega, ← Nat.mul_assoc,
      show 2 * (n - 1 - i) = 2 * n - 2 * i - 2 by omega]
    exact htel
  rw [Nat.mul_assoc, hb23, Nat.mul_left_comm]; ac_rfl

lemma weylNum_D_spin2 (n : Nat) (hn : 4 ≤ n) :
    weylNum (.D n hn) (fundWeight (n := n) ⟨n - 2, by omega⟩) = 2 ^ (n - 1) * weylDen (.D n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsD]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  -- Block 2 is unchanged (k.1 = n - 2 has c2 = 0)
  have hb2 : listProd ((List.range (n - 1)).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)
          (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) =
      listProd ((List.range (n - 1)).map fun i =>
        corootEval (fun k : Fin n => if k.1 = n - 1 then 1 else if i ≤ k.1 ∧ k.1 < n - 2 then 1 else 0)
          (fun _ => 1)) := by
    congr 1; refine List.map_congr_left fun i _ => ?_
    rw [corootEval_fundWeight_add_one]
    have h1 : n - 2 ≠ n - 1 := by omega
    have h2 : ¬ (i ≤ n - 2 ∧ n - 2 < n - 2) := by omega
    simp [h1]
  rw [hb2]
  -- In Block 1, split n = (n - 1) + 1 (last i = n - 1 has empty d-range)
  have hb1_split : ∀ (f : Nat → Nat),
      listProd ((List.range n).map fun i => listProd ((List.range (n - i - 1)).map fun d => f (i * n + d))) =
      listProd ((List.range (n - 1)).map fun i => listProd ((List.range (n - i - 1)).map fun d => f (i * n + d))) := by
    intro f
    rw [show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, listProd_append]
    simp [listProd]
  -- Combine Block 1 (on range (n - 1)) and Block 3 (on range (n - 1)): each i gives factor 2!
  have hb13 :
      listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1))) *
      listProd ((List.range (n - 1)).map fun i =>
        listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1))) =
      2 ^ (n - 1) *
      (listProd ((List.range n).map fun i =>
        listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1))) *
      listProd ((List.range (n - 1)).map fun i =>
        listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)))) := by
    have htrim : ∀ (g : Nat → Nat → Nat),
        listProd ((List.range n).map fun i => listProd ((List.range (n - i - 1)).map fun d => g i d)) =
        listProd ((List.range (n - 1)).map fun i => listProd ((List.range (n - i - 1)).map fun d => g i d)) := by
      intro g
      rw [show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, listProd_append]
      simp [listProd]
    rw [htrim, htrim]
    have hpow : 2 ^ (n - 1) = listProd ((List.range (n - 1)).map fun _ => 2) := by
      generalize n - 1 = m; induction m with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, listProd_append, ← ih]
        simp [listProd, Nat.pow_succ]
    rw [hpow, ← listProd_map_mul, ← listProd_map_mul, ← listProd_map_mul]
    congr 1; refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    -- Block 1 at i: only the last term d = n - 2 - i has k = n - 2 in [i, i + 1 + d)
    have hB1 :
        (n - 1 - i) * listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) =
        (n - i) * listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
      rw [show n - i - 1 = (n - 2 - i) + 1 by omega, List.range_succ, List.map_append, List.map_append,
        listProd_append, listProd_append]
      have hlow : listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) =
          listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        have hd' := List.mem_range.mp hd
        rw [corootEval_fundWeight_add_one]
        have : ¬ (i ≤ n - 2 ∧ n - 2 < i + 1 + d) := by omega
        simp [this]
      rw [hlow]
      simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one]
      have hlast_den : corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + (n - 2 - i) then 1 else 0)
          (fun _ => 1) = n - 1 - i := by
        unfold corootEval
        have h1 : finSumNat (fun k : Fin n => (if i ≤ k.1 ∧ k.1 < i + 1 + (n - 2 - i) then 1 else 0) * 1) =
            finSumNat (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + (n - 2 - i) then 1 else 0) :=
          finSumNat_congr fun k => Nat.mul_one _
        rw [h1, finSumNat_ite_interval i (i + 1 + (n - 2 - i)) (by omega) (by omega)]; omega
      have hlast_num : corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + (n - 2 - i) then 1 else 0)
          (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1) = n - i := by
        rw [corootEval_fundWeight_add_one, hlast_den]
        have : i ≤ n - 2 ∧ n - 2 < i + 1 + (n - 2 - i) := by omega
        simp only [this, and_self, ↓reduceIte]; omega
      rw [hlast_num, hlast_den]
      ac_rfl
    -- Block 3 at i: telescopes to (2(n - 1 - i)) / (n - i)
    have hB3 : (n - i) * listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) =
        2 * (n - 1 - i) * listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
      have hnum3 : listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun k : Fin n =>
              if k.1 = n - 1 ∨ k.1 = n - 2 then 1
              else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
              else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) =
          listProd ((List.range (n - 2 - i)).map fun d => (2 * n - 2 * i - 2) - d) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        have hd' := List.mem_range.mp hd
        rw [corootEval_fundWeight_add_one, corootEval_D_block3 n i d hn hi' hd']
        simp only [or_true, ↓reduceIte]; omega
      have hden3 : listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun k : Fin n =>
              if k.1 = n - 1 ∨ k.1 = n - 2 then 1
              else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
              else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)) =
          listProd ((List.range (n - 2 - i)).map fun d => (2 * n - 2 * i - 2) - d - 1) := by
        congr 1; refine List.map_congr_left fun d hd => ?_
        have hd' := List.mem_range.mp hd
        rw [corootEval_D_block3 n i d hn hi' hd']; omega
      rw [hnum3, hden3]
      have htel := prod_range_shift_dec (2 * n - 2 * i - 2) (n - 2 - i) (by omega)
      rw [show 2 * n - 2 * i - 2 - (n - 2 - i) = n - i by omega] at htel
      rw [show 2 * (n - 1 - i) = 2 * n - 2 * i - 2 by omega]
      exact htel
    have hpos : 0 < (n - 1 - i) * (n - i) := Nat.mul_pos (by omega) (by omega)
    have hrearr : ∀ A B, (n - 1 - i) * (n - i) * (A * B) = ((n - 1 - i) * A) * ((n - i) * B) :=
      fun _ _ => by ac_rfl
    have hmul : (n - 1 - i) * (n - i) *
        (listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1)) *
         listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight ⟨n - 2, by omega⟩ j + 1))) =
        (n - 1 - i) * (n - i) *
        (2 * (listProd ((List.range (n - i - 1)).map fun d =>
          corootEval (fun k : Fin n => if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)) *
         listProd ((List.range (n - 2 - i)).map fun d =>
          corootEval (fun k : Fin n =>
            if k.1 = n - 1 ∨ k.1 = n - 2 then 1
            else if i + 1 + d ≤ k.1 ∧ k.1 < n - 2 then 2
            else if i ≤ k.1 ∧ k.1 < i + 1 + d then 1 else 0) (fun _ => 1)))) := by
      rw [hrearr, hB1, hB3]
      ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  rw [Nat.mul_right_comm _ (listProd ((List.range (n - 1)).map _)), hb13]
  ac_rfl

lemma weylNum_D_fund (n : Nat) (hn : 4 ≤ n) (r : Fin n) (hr : r.1 < n - 2) :
    listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i - 1)) *
      weylNum (.D n hn) (fundWeight r) =
    listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i) * (2 * n - 2 * i - 1)) *
      weylDen (.D n hn) := by
  dsimp only [weylNum, weylDen, posCoroots, CartanType.rank, posCorootsD]
  simp only [List.map_append, listProd_append, List.map_flatMap, List.map_map, listProd_flatMap, Function.comp_def]
  have htrim : ∀ (g : Nat → Nat → Nat),
      listProd ((List.range n).map fun i => listProd ((List.range (n - i - 1)).map fun d => g i d)) =
      listProd ((List.range (n - 1)).map fun i => listProd ((List.range (n - i - 1)).map fun d => g i d)) := by
    intro g
    rw [show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, listProd_append]
    simp [listProd]
  rw [htrim, htrim]
  have hcomb : ∀ (f1 f2 f3 : Nat → Nat),
      listProd ((List.range (n - 1)).map f1) * listProd ((List.range (n - 1)).map f2) *
      listProd ((List.range (n - 1)).map f3) =
      listProd ((List.range (n - 1)).map fun i => f1 i * f2 i * f3 i) := by
    intro f1 f2 f3; rw [← listProd_map_mul, ← listProd_map_mul]
  rw [hcomb, hcomb]
  have hsplit : n - 1 = (r.1 + 1) + (n - 1 - (r.1 + 1)) := by omega
  rw [listProd_range_split_eq hsplit, listProd_range_split_eq hsplit]
  have htail_eq :
      listProd ((List.range (n - 1 - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) *
        corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 2 then 1 else 0)
          (fun j => fundWeight r j + 1) *
        listProd ((List.range (n - 2 - (r.1 + 1 + k))).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1))) =
      listProd ((List.range (n - 1 - (r.1 + 1))).map fun k =>
        listProd ((List.range (n - (r.1 + 1 + k) - 1)).map fun d =>
          corootEval (fun j : Fin n => if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1)) *
        corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if r.1 + 1 + k ≤ j.1 ∧ j.1 < n - 2 then 1 else 0)
          (fun _ => 1) *
        listProd ((List.range (n - 2 - (r.1 + 1 + k))).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if r.1 + 1 + k + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
            else if r.1 + 1 + k ≤ j.1 ∧ j.1 < r.1 + 1 + k + 1 + d then 1 else 0)
            (fun _ => 1))) := by
    congr 1; refine List.map_congr_left fun k _ => ?_
    congr 1; congr 1
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [this]
    · rw [corootEval_fundWeight_add_one]
      have h1 : r.1 ≠ n - 1 := by omega
      have h2 : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < n - 2) := by omega
      simp [h1, h2]
    · congr 1; refine List.map_congr_left fun d _ => ?_
      rw [corootEval_fundWeight_add_one]
      have h1 : ¬ (r.1 = n - 1 ∨ r.1 = n - 2) := by omega
      have h2 : ¬ (r.1 + 1 + k + 1 + d ≤ r.1 ∧ r.1 < n - 2) := by omega
      have h3 : ¬ (r.1 + 1 + k ≤ r.1 ∧ r.1 < r.1 + 1 + k + 1 + d) := by omega
      simp [h1, h2, h3]
  rw [htail_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
  congr 1
  rw [← listProd_map_mul, ← listProd_map_mul]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hir : i ≤ r.1 := by have := List.mem_range.mp hi; omega
  have hd1 : n - i - 1 = (r.1 - i) + (n - 1 - r.1) := by omega
  have hd3 : n - 2 - i = (r.1 - i) + (n - 2 - r.1) := by omega
  -- Block 1: (r.1 - i + 1) * Num1 = (n - i) * Den1
  have hB1 : (r.1 - i + 1) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      (n - i) *
      listProd ((List.range (n - i - 1)).map fun d =>
        corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
    rw [hd1, listProd_range_split (r.1 - i) (n - 1 - r.1), listProd_range_split (r.1 - i) (n - 1 - r.1)]
    have hlow : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      rw [corootEval_fundWeight_add_one]
      have := List.mem_range.mp hd
      have : ¬ (i ≤ r.1 ∧ r.1 < i + 1 + d) := by omega
      simp [this]
    rw [hlow]
    have hnh : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k + 1) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_fundWeight_add_one]
      have hcond : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
      simp only [hcond, and_self, ↓reduceIte]
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
        finSumNat_congr fun j => Nat.mul_one _
      rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
      omega
    have hdh : listProd ((List.range (n - 1 - r.1)).map fun k =>
          corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) (fun _ => 1)) =
        listProd ((List.range (n - 1 - r.1)).map fun k => (r.1 - i + 1) + k) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      unfold corootEval
      have h1 : finSumNat (fun j : Fin n => (if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) * 1) =
          finSumNat (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) :=
        finSumNat_congr fun j => Nat.mul_one _
      rw [h1, finSumNat_ite_interval i (i + 1 + (r.1 - i + k)) (by omega) (by omega)]
      omega
    rw [hnh, hdh]
    have htel := prod_range_shift_inc (r.1 - i + 1) (n - 1 - r.1)
    rw [show r.1 - i + 1 + (n - 1 - r.1) = n - i by omega] at htel
    rw [Nat.mul_left_comm, htel, Nat.mul_left_comm]
  -- Block 2: (n - i) / (n - 1 - i)
  have hB2_den : corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if i ≤ j.1 ∧ j.1 < n - 2 then 1 else 0)
      (fun _ => 1) = n - 1 - i := corootEval_D_block2 n i hn (by omega)
  have hB2_num : corootEval (fun j : Fin n => if j.1 = n - 1 then 1 else if i ≤ j.1 ∧ j.1 < n - 2 then 1 else 0)
      (fun j => fundWeight r j + 1) = n - i := by
    rw [corootEval_fundWeight_add_one, hB2_den]
    have h1 : r.1 ≠ n - 1 := by omega
    have h2 : i ≤ r.1 ∧ r.1 < n - 2 := by omega
    simp only [h1, ↓reduceIte, h2, and_self]; omega
  -- Block 3: (2n - r - i - 1) * (n - i) * Num3 = (2n - 2i - 1) * (2n - 2i - 2) * Den3
  have hB3 : (2 * n - r.1 - i - 1) * (n - i) *
      listProd ((List.range (n - 2 - i)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 ∨ j.1 = n - 2 then 1
          else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
          else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
          (fun j => fundWeight r j + 1)) =
      (2 * n - 2 * i - 1) * (2 * n - 2 * i - 2) *
      listProd ((List.range (n - 2 - i)).map fun d =>
        corootEval (fun j : Fin n =>
          if j.1 = n - 1 ∨ j.1 = n - 2 then 1
          else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
          else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) := by
    rw [hd3, listProd_range_split (r.1 - i) (n - 2 - r.1), listProd_range_split (r.1 - i) (n - 2 - r.1)]
    have h3l_num : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i - 1) - d) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_fundWeight_add_one, corootEval_D_block3 n i d hn (by omega) (by omega)]
      have h1 : ¬ (r.1 = n - 1 ∨ r.1 = n - 2) := by omega
      have h2 : i + 1 + d ≤ r.1 ∧ r.1 < n - 2 := by omega
      simp only [h1, ↓reduceIte, h2, and_self]; omega
    have h3l_den : listProd ((List.range (r.1 - i)).map fun d =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) =
        listProd ((List.range (r.1 - i)).map fun d => (2 * n - 2 * i - 1) - d - 2) := by
      congr 1; refine List.map_congr_left fun d hd => ?_
      have hd' := List.mem_range.mp hd
      rw [corootEval_D_block3 n i d hn (by omega) (by omega)]; omega
    have h3h_num : listProd ((List.range (n - 2 - r.1)).map fun k =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if i + 1 + (r.1 - i + k) ≤ j.1 ∧ j.1 < n - 2 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0)
            (fun j => fundWeight r j + 1)) =
        listProd ((List.range (n - 2 - r.1)).map fun k => (2 * n - r.1 - i - 2) - k) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_fundWeight_add_one, corootEval_D_block3 n i (r.1 - i + k) hn (by omega) (by omega)]
      have h1 : ¬ (r.1 = n - 1 ∨ r.1 = n - 2) := by omega
      have h2 : ¬ (i + 1 + (r.1 - i + k) ≤ r.1 ∧ r.1 < n - 2) := by omega
      have h3 : i ≤ r.1 ∧ r.1 < i + 1 + (r.1 - i + k) := by omega
      simp only [h1, ↓reduceIte, h2, h3, and_self]; omega
    have h3h_den : listProd ((List.range (n - 2 - r.1)).map fun k =>
          corootEval (fun j : Fin n =>
            if j.1 = n - 1 ∨ j.1 = n - 2 then 1
            else if i + 1 + (r.1 - i + k) ≤ j.1 ∧ j.1 < n - 2 then 2
            else if i ≤ j.1 ∧ j.1 < i + 1 + (r.1 - i + k) then 1 else 0) (fun _ => 1)) =
        listProd ((List.range (n - 2 - r.1)).map fun k => (2 * n - r.1 - i - 2) - k - 1) := by
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      rw [corootEval_D_block3 n i (r.1 - i + k) hn (by omega) (by omega)]; omega
    rw [h3l_num, h3l_den, h3h_num, h3h_den]
    have htel_l := prod_range_shift_dec2 (2 * n - 2 * i - 1) (r.1 - i) (by omega)
    have htel_h := prod_range_shift_dec (2 * n - r.1 - i - 2) (n - 2 - r.1) (by omega)
    rw [show 2 * n - 2 * i - 1 - (r.1 - i) = 2 * n - r.1 - i - 1 by omega,
        show 2 * n - r.1 - i - 1 - 1 = 2 * n - r.1 - i - 2 by omega,
        show 2 * n - 2 * i - 1 - 1 = 2 * n - 2 * i - 2 by omega] at htel_l
    rw [show 2 * n - r.1 - i - 2 - (n - 2 - r.1) = n - i by omega] at htel_h
    have hpos : 0 < 2 * n - r.1 - i - 2 := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hrearr : ∀ A B : Nat,
        (2 * n - r.1 - i - 2) * ((2 * n - r.1 - i - 1) * (n - i) * (A * B)) =
        ((2 * n - r.1 - i - 1) * (2 * n - r.1 - i - 2) * A) * ((n - i) * B) :=
      fun _ _ => by ac_rfl
    rw [hrearr, htel_l, htel_h]
    ac_rfl
  rw [hB2_num, hB2_den]
  have hpos : 0 < (n - i) * (n - 1 - i) := Nat.mul_pos (by omega) (by omega)
  have h2eq : 2 * (n - 1 - i) = 2 * n - 2 * i - 2 := by omega
  have h2eq2 : 2 * (n - i) = 2 * n - 2 * i := by omega
  have hrearr : ∀ A B : Nat,
      (n - i) * (n - 1 - i) * ((r.1 - i + 1) * (2 * n - r.1 - i - 1) * (A * (n - i) * B)) =
      ((r.1 - i + 1) * A) * ((2 * n - r.1 - i - 1) * (n - i) * B) * ((n - 1 - i) * (n - i)) :=
    fun _ _ => by ac_rfl
  have hmul : (n - i) * (n - 1 - i) *
        ((r.1 - i + 1) * (2 * n - r.1 - i - 1) *
          (listProd ((List.range (n - i - 1)).map fun d =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight r j + 1)) * (n - i) *
           listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun j : Fin n =>
              if j.1 = n - 1 ∨ j.1 = n - 2 then 1
              else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0)
              (fun j => fundWeight r j + 1)))) =
      (n - i) * (n - 1 - i) *
        ((2 * n - 2 * i) * (2 * n - 2 * i - 1) *
          (listProd ((List.range (n - i - 1)).map fun d =>
            corootEval (fun j : Fin n => if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)) * (n - 1 - i) *
           listProd ((List.range (n - 2 - i)).map fun d =>
            corootEval (fun j : Fin n =>
              if j.1 = n - 1 ∨ j.1 = n - 2 then 1
              else if i + 1 + d ≤ j.1 ∧ j.1 < n - 2 then 2
              else if i ≤ j.1 ∧ j.1 < i + 1 + d then 1 else 0) (fun _ => 1)))) := by
    rw [hrearr, hB1, hB3, ← h2eq, ← h2eq2]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

lemma part2_D (n : Nat) (hn : 4 ≤ n) :
    (∀ r : Fin n, (2 * n) * weylDen (.D n hn) ≤ weylNum (.D n hn) (fundWeight r)) ∧
    weylNum (.D n hn) (fundWeight (n := n) ⟨0, by omega⟩) = (2 * n) * weylDen (.D n hn) := by
  have hpow2 : ∀ k, 4 ≤ k → 2 * k ≤ 2 ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk3 : k = 3
      · subst hk3; decide
      · have := ih (by omega)
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ]; omega
  refine ⟨fun r => ?_, ?_⟩
  · by_cases hr : r.1 < n - 2
    · have heq := weylNum_D_fund n hn r hr
      have hpos : 0 < listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i - 1)) :=
        listProd_pos fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          have := List.mem_range.mp hi
          exact Nat.mul_pos (by omega) (by omega)
      have hsplit_rhs :
          listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 2 * i) * (2 * n - 2 * i - 1)) =
          listProd ((List.range (r.1 + 1)).map fun i => (2 * n - 1) - i + 1) *
          listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i - 1) := by
        have h2r : ∀ m, m ≤ n →
            listProd ((List.range m).map fun i => (2 * n - 2 * i) * (2 * n - 2 * i - 1)) =
            listProd ((List.range (2 * m)).map fun k => 2 * n - k) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [List.range_succ, List.map_append, listProd_append, ih (by omega)]
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.map_append, listProd_append,
              List.range_succ, List.map_append, listProd_append]
            simp only [List.map_cons, List.map_nil, listProd, Nat.mul_one, Nat.mul_assoc]
            congr 1
        rw [h2r (r.1 + 1) (by omega), show 2 * (r.1 + 1) = (r.1 + 1) + (r.1 + 1) by omega,
          listProd_range_split (r.1 + 1) (r.1 + 1)]
        refine congrArg₂ (· * ·)
          (congrArg listProd (List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega))
          (congrArg listProd (List.map_congr_left fun i hi => by have := List.mem_range.mp hi; omega))
      have hlin := falling_ge_linear (2 * n - 1) r.1 (by omega)
      rw [show 2 * n - 1 + 1 = 2 * n by omega] at hlin
      have hmul : listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i - 1)) *
            (2 * n * weylDen (.D n hn)) ≤
          listProd ((List.range (r.1 + 1)).map fun i => (r.1 - i + 1) * (2 * n - r.1 - i - 1)) *
            weylNum (.D n hn) (fundWeight r) := by
        rw [heq, hsplit_rhs, listProd_map_mul]
        calc _ = ((2 * n * listProd ((List.range (r.1 + 1)).map fun i => r.1 - i + 1)) *
                  listProd ((List.range (r.1 + 1)).map fun i => 2 * n - r.1 - i - 1)) * weylDen (.D n hn) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlin)
      exact Nat.le_of_mul_le_mul_left hmul hpos
    · by_cases hr1 : r.1 = n - 1
      · have hr' : r = ⟨n - 1, by omega⟩ := Fin.ext hr1
        rw [hr']
        have hsp := weylNum_D_spin1 n hn
        exact hsp ▸ Nat.mul_le_mul_right _ (hpow2 n hn)
      · have hr' : r = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr']
        have hsp := weylNum_D_spin2 n hn
        exact hsp ▸ Nat.mul_le_mul_right _ (hpow2 n hn)
  · have heq := weylNum_D_fund n hn ⟨0, by omega⟩ (by dsimp; omega)
    dsimp only at heq
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, listProd, Nat.mul_one,
      Nat.sub_zero, Nat.mul_zero, Nat.one_mul] at heq
    have hpos : 0 < 2 * n - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpos (heq.trans (by ac_rfl))

set_option maxRecDepth 200000 in
theorem part2 (X : CartanType) :
    (∀ m : Fin X.rank → Nat, IsNontrivialWeight m →
      minNontrivialDim X * weylDen X ≤ weylNum X m) ∧
    (∃ m : Fin X.rank → Nat, IsNontrivialWeight m ∧
      weylNum X m = minNontrivialDim X * weylDen X) := by
  have hfund : (∀ r : Fin X.rank, minNontrivialDim X * weylDen X ≤ weylNum X (fundWeight r)) ∧
      (∃ r : Fin X.rank, weylNum X (fundWeight r) = minNontrivialDim X * weylDen X) := by
    cases X with
    | A n hn =>
      have h := part2_A n hn
      exact ⟨h.1, ⟨⟨0, by dsimp [CartanType.rank]; omega⟩, h.2⟩⟩
    | B n hn => exact part2_B n hn
    | C n hn =>
      have h := part2_C n hn
      exact ⟨h.1, ⟨⟨0, by dsimp [CartanType.rank]; omega⟩, h.2⟩⟩
    | D n hn =>
      have h := part2_D n hn
      exact ⟨h.1, ⟨⟨0, by dsimp [CartanType.rank]; omega⟩, h.2⟩⟩
    | G2 =>
      refine ⟨fun r => ?_, ⟨⟨0, by decide⟩, by decide⟩⟩
      have hdec : ((List.finRange 2).all fun r => decide (minNontrivialDim .G2 * weylDen .G2 ≤ weylNum .G2 (fundWeight r))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hdec r (List.mem_finRange r))
    | F4 =>
      refine ⟨fun r => ?_, ⟨⟨3, by decide⟩, by decide⟩⟩
      have hdec : ((List.finRange 4).all fun r => decide (minNontrivialDim .F4 * weylDen .F4 ≤ weylNum .F4 (fundWeight r))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hdec r (List.mem_finRange r))
    | E6 =>
      refine ⟨fun r => ?_, ⟨⟨0, by decide⟩, by decide⟩⟩
      have hdec : ((List.finRange 6).all fun r => decide (minNontrivialDim .E6 * weylDen .E6 ≤ weylNum .E6 (fundWeight r))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hdec r (List.mem_finRange r))
    | E7 =>
      refine ⟨fun r => ?_, ⟨⟨6, by decide⟩, by decide⟩⟩
      have hdec : ((List.finRange 7).all fun r => decide (minNontrivialDim .E7 * weylDen .E7 ≤ weylNum .E7 (fundWeight r))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hdec r (List.mem_finRange r))
    | E8 =>
      refine ⟨fun r => ?_, ⟨⟨7, by decide⟩, by decide⟩⟩
      have hdec : ((List.finRange 8).all fun r => decide (minNontrivialDim .E8 * weylDen .E8 ≤ weylNum .E8 (fundWeight r))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hdec r (List.mem_finRange r))
  refine ⟨fun m ⟨r, hr⟩ => ?_, ?_⟩
  · have hle : ∀ i, fundWeight r i ≤ m i := fun i => by
      unfold fundWeight
      by_cases h : i = r
      · subst h; simp; omega
      · simp [h]
    exact Nat.le_trans (hfund.1 r) ((part1 X).2.1 (fundWeight r) m hle)
  · rcases hfund.2 with ⟨r, hr⟩
    exact ⟨fundWeight r, isNontrivial_fundWeight r, hr⟩

/-! ### Part 3: OP's complexity bound `(X.rank + weightSum m) * weylDen X ≤ weylNum X m` -/

lemma nodup_map {α β : Type*} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl'⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact ha (hf b a hfb ▸ hb)

lemma nodup_filter {α : Type*} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    rw [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun h => ha (List.mem_filter.mp h).1, ih hl'⟩
    · exact ih hl'

lemma nodup_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : List.Pairwise (fun a b => ∀ x, x ∈ f a → x ∉ f b) l) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    rcases List.pairwise_cons.mp h2 with ⟨ha, hl⟩
    refine ⟨h1 a (List.mem_cons_self ..),
      ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) hl, ?_⟩
    intro x hxa y hyl hxy
    subst hxy
    rcases List.mem_flatMap.mp hyl with ⟨b, hb, hxb⟩
    exact ha b hb x hxa hxb

lemma listProd_ratio_ge {α : Type*} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (s : List α) (hs_nd : s.Nodup) (hs_sub : ∀ x ∈ s, x ∈ l) :
    listProd (s.map g) * listProd (l.map f) ≤ listProd (s.map f) * listProd (l.map g) := by
  -- Induction on s: peel off one element a ∈ s from l
  induction s generalizing l with
  | nil =>
    simp only [List.map_nil, listProd, Nat.one_mul]
    exact listProd_le_listProd hle
  | cons a s ih =>
    have ha_mem : a ∈ l := hs_sub a (List.mem_cons_self ..)
    rcases List.append_of_mem ha_mem with ⟨l₁, l₂, rfl⟩
    have hnd := List.nodup_cons.mp hs_nd
    have hs_sub' : ∀ x ∈ s, x ∈ l₁ ++ l₂ := fun x hx => by
      have hmem := hs_sub x (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd hx hnd.1
      · exact Or.inr h2
    have hle' : ∀ x ∈ l₁ ++ l₂, f x ≤ g x := fun x hx =>
      hle x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
    have hrec := ih (l₁ ++ l₂) hle' hnd.2 hs_sub'
    simp only [List.map_cons, List.map_append, listProd, listProd_append] at hrec ⊢
    calc g a * listProd (s.map g) * (listProd (l₁.map f) * (f a * listProd (l₂.map f)))
        = f a * g a * (listProd (s.map g) * (listProd (l₁.map f) * listProd (l₂.map f))) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ f a * g a * (listProd (s.map f) * (listProd (l₁.map g) * listProd (l₂.map g))) :=
          Nat.mul_le_mul_left _ hrec
      _ = f a * listProd (s.map f) * (listProd (l₁.map g) * (g a * listProd (l₂.map g))) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

lemma prod_add_one_ge_sum_add_one {n : Nat} (m : Fin n → Nat) :
    finSumNat m + 1 ≤ listProd ((List.finRange n).map fun i => m i + 1) := by
  induction n with
  | zero => simp [finSumNat, listProd]
  | succ n ih =>
    simp only [finSumNat, List.finRange_succ, List.map_cons, List.map_map, listProd]
    have h1 := ih (fun i : Fin n => m i.succ)
    have hmap : ((List.finRange n).map ((fun i : Fin (n + 1) => m i + 1) ∘ Fin.succ)) =
        ((List.finRange n).map fun i : Fin n => m i.succ + 1) := rfl
    rw [hmap]
    have hge1 : 1 ≤ listProd ((List.finRange n).map fun i : Fin n => m i.succ + 1) := by
      have := listProd_pos (l := (List.finRange n).map fun i : Fin n => m i.succ + 1) fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; omega
      omega
    have h2 : (m 0 + 1) * (finSumNat (fun i : Fin n => m i.succ) + 1) ≤
        (m 0 + 1) * listProd ((List.finRange n).map fun i : Fin n => m i.succ + 1) :=
      Nat.mul_le_mul_left _ h1
    have h3 : m 0 + finSumNat (fun i : Fin n => m i.succ) + 1 ≤
        (m 0 + 1) * (finSumNat (fun i : Fin n => m i.succ) + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    exact Nat.le_trans h3 h2

theorem part3 (X : CartanType) (m : Fin X.rank → Nat) (hm : IsNontrivialWeight m) :
    (X.rank + weightSum m) * weylDen X ≤ weylNum X m := by
  -- Handle A_1 directly: weylDen = 1, weylNum = m 0 + 1 = 1 + weightSum m
  by_cases hrank1 : X.rank = 1
  · cases X with
    | A n hn =>
      have hn1 : n = 1 := hrank1
      subst hn1
      dsimp only [CartanType.rank, weylNum, weylDen, posCoroots, posCorootsA, weightSum, corootEval]
      simp [List.range_one, listProd, finSumNat]
      omega
    | B n hn => simp [CartanType.rank] at hrank1; omega
    | C n hn => simp [CartanType.rank] at hrank1; omega
    | D n hn => simp [CartanType.rank] at hrank1; omega
    | G2 => simp [CartanType.rank] at hrank1
    | F4 => simp [CartanType.rank] at hrank1
    | E6 => simp [CartanType.rank] at hrank1
    | E7 => simp [CartanType.rank] at hrank1
    | E8 => simp [CartanType.rank] at hrank1
  · -- X.rank ≥ 2
    have hrank2 : 2 ≤ X.rank := by
      cases X with
      | A n hn => simp [CartanType.rank] at hrank1 ⊢; omega
      | B n hn => simp [CartanType.rank]; omega
      | C n hn => simp [CartanType.rank]; omega
      | D n hn => simp [CartanType.rank]; omega
      | G2 => decide
      | F4 => decide
      | E6 => decide
      | E7 => decide
      | E8 => decide
    have hmin_ge : X.rank + 1 ≤ minNontrivialDim X := by
      cases X with
      | A n hn => simp [CartanType.rank, minNontrivialDim]
      | B n hn => simp [CartanType.rank, minNontrivialDim]; split <;> omega
      | C n hn => simp [CartanType.rank, minNontrivialDim]; omega
      | D n hn => simp [CartanType.rank, minNontrivialDim]; omega
      | G2 => decide
      | F4 => decide
      | E6 => decide
      | E7 => decide
      | E8 => decide
    rcases hm with ⟨r, hr⟩
    -- If weightSum m = 1, immediate from Part 2
    by_cases hS1 : weightSum m = 1
    · rw [hS1]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hmin_ge) ((part2 X).1 m ⟨r, hr⟩)
    · have hS2 : 2 ≤ weightSum m := by
        have hpos : 0 < weightSum m := finSumNat_pos_of_exists ⟨r, hr⟩
        omega
      -- Use simple coroots s = (List.finRange X.rank).map fundWeight
      let s : List (Coroot X.rank) := (List.finRange X.rank).map fundWeight
      have hs_nd : s.Nodup := by
        refine nodup_map ?_ (List.nodup_finRange X.rank)
        intro i j hij
        have := congrFun hij i
        unfold fundWeight at this
        by_cases h : i = j
        · exact h
        · simp [h] at this
      have hs_sub : ∀ c ∈ s, c ∈ posCoroots X := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
        rcases simple_coroot_mem X i with ⟨c', hc', rfl⟩
        exact hc'
      have hle_m : ∀ i, fundWeight r i ≤ m i := fun i => by
        unfold fundWeight
        by_cases h : i = r
        · subst h; simp; omega
        · simp [h]
      have hrat := listProd_ratio_ge (posCoroots X)
        (fun c => corootEval c (fun i => fundWeight r i + 1))
        (fun c => corootEval c (fun i => m i + 1))
        (fun c _ => corootEval_le c fun i => Nat.add_le_add_right (hle_m i) 1)
        s hs_nd hs_sub
      -- Evaluate s.map f = 2 and s.map g = ∏_i (m i + 1) ≥ weightSum m + 1
      have hsf : listProd (s.map fun c => corootEval c (fun i => fundWeight r i + 1)) = 2 := by
        have hmap : s.map (fun c => corootEval c (fun i => fundWeight r i + 1)) =
            (List.finRange X.rank).map (fun i => if i = r then 2 else 1) := by
          simp only [s, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          dsimp only [Function.comp_apply]
          rw [corootEval_fundWeight_add_one]
          have h1 : corootEval (fundWeight i) (fun _ => 1) = 1 := by
            unfold corootEval fundWeight
            have := finSumNat_congr (n := X.rank) (f := fun j => (if j = i then 1 else 0) * 1)
              (g := fun j => if j = i then 1 else 0) (fun j => Nat.mul_one _)
            rw [this, finSumNat_single]
          rw [h1]
          unfold fundWeight
          by_cases h : i = r
          · subst h; simp
          · have hne : r ≠ i := fun heq => h heq.symm
            simp [h, hne]
        rw [hmap]
        -- Product of (if i = r then 2 else 1) over finRange = 2
        have hmem : r ∈ List.finRange X.rank := List.mem_finRange r
        rcases List.append_of_mem hmem with ⟨l₁, l₂, hl⟩
        have hnd := List.nodup_finRange X.rank
        rw [hl] at hnd ⊢
        rw [List.map_append, List.map_cons, listProd_append, listProd]
        simp only [↓reduceIte]
        have hl1 : listProd (l₁.map fun i => if i = r then 2 else 1) = 1 := by
          have hnot : r ∉ l₁ := by
            have := List.nodup_append.mp hnd
            intro hmem1
            exact this.2.2 r hmem1 r (List.mem_cons_self ..) rfl
          clear hnd hl
          induction l₁ with
          | nil => rfl
          | cons a l ih =>
            have hne : a ≠ r := fun h => hnot (h ▸ List.mem_cons_self ..)
            simp only [List.map_cons, listProd, hne, ↓reduceIte, Nat.one_mul]
            exact ih fun h => hnot (List.mem_cons_of_mem _ h)
        have hl2 : listProd (l₂.map fun i => if i = r then 2 else 1) = 1 := by
          have hnot : r ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
          clear hnd hl
          induction l₂ with
          | nil => rfl
          | cons a l ih =>
            have hne : a ≠ r := fun h => hnot (h ▸ List.mem_cons_self ..)
            simp only [List.map_cons, listProd, hne, ↓reduceIte, Nat.one_mul]
            exact ih fun h => hnot (List.mem_cons_of_mem _ h)
        rw [hl1, hl2]
      have hsg : weightSum m + 1 ≤ listProd (s.map fun c => corootEval c (fun i => m i + 1)) := by
        have hmap : s.map (fun c => corootEval c (fun i => m i + 1)) =
            (List.finRange X.rank).map (fun i => m i + 1) := by
          simp only [s, List.map_map]
          refine List.map_congr_left fun i _ => ?_
          dsimp only [Function.comp_apply]
          unfold corootEval fundWeight
          have h1 : finSumNat (fun j : Fin X.rank => (if j = i then 1 else 0) * (m j + 1)) =
              finSumNat (fun j : Fin X.rank => if j = i then m i + 1 else 0) :=
            finSumNat_congr fun j => by by_cases h : j = i <;> simp [h]
          rw [h1, finSumNat_single]
        rw [hmap]
        exact prod_add_one_ge_sum_add_one m
      rw [hsf] at hrat
      change listProd (s.map _) * weylNum X (fundWeight r) ≤ 2 * weylNum X m at hrat
      have hmin_r : minNontrivialDim X * weylDen X ≤ weylNum X (fundWeight r) :=
        (part2 X).1 (fundWeight r) (isNontrivial_fundWeight r)
      have h2le : 2 * (X.rank + weightSum m) ≤ (weightSum m + 1) * minNontrivialDim X := by
        have h1 : (weightSum m + 1) * (X.rank + 1) ≤ (weightSum m + 1) * minNontrivialDim X :=
          Nat.mul_le_mul_left _ hmin_ge
        have h2 : 2 * (X.rank + weightSum m) ≤ (weightSum m + 1) * (X.rank + 1) := by
          have : 1 ≤ (weightSum m - 1) * (X.rank - 1) := Nat.mul_pos (by omega) (by omega)
          have hmul : (weightSum m + 1) * (X.rank + 1) =
              2 * (X.rank + weightSum m) + (weightSum m - 1) * (X.rank - 1) := by
            have ha : weightSum m = (weightSum m - 1) + 1 := by omega
            have hb : X.rank = (X.rank - 1) + 1 := by omega
            generalize weightSum m - 1 = a at ha ⊢
            generalize X.rank - 1 = b at hb ⊢
            rw [ha, hb]
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          omega
        exact Nat.le_trans h2 h1
      have hfinal : 2 * ((X.rank + weightSum m) * weylDen X) ≤ 2 * weylNum X m := by
        calc 2 * ((X.rank + weightSum m) * weylDen X)
            = (2 * (X.rank + weightSum m)) * weylDen X := by rw [Nat.mul_assoc]
          _ ≤ ((weightSum m + 1) * minNontrivialDim X) * weylDen X := Nat.mul_le_mul_right _ h2le
          _ = (weightSum m + 1) * (minNontrivialDim X * weylDen X) := by rw [Nat.mul_assoc]
          _ ≤ listProd (s.map _) * weylNum X (fundWeight r) := Nat.mul_le_mul hsg hmin_r
          _ ≤ 2 * weylNum X m := hrat
      exact Nat.le_of_mul_le_mul_left hfinal (by decide : 0 < 2)

/-! ### Parts 4 & 5: Effective finite enumerations `enumLevel` and `enum` -/

/-- All tuples `m : Fin k → Nat` with `finSumNat m = s`. -/
def compositions : (k : Nat) → (s : Nat) → List (Fin k → Nat)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | k + 1, s =>
    (List.range (s + 1)).flatMap fun a =>
      (compositions k (s - a)).map fun rest =>
        Fin.cases a rest

lemma compositions_mem_iff {k s : Nat} {m : Fin k → Nat} :
    m ∈ compositions k s ↔ finSumNat m = s := by
  induction k generalizing s with
  | zero =>
    cases s with
    | zero =>
      simp only [compositions, List.mem_singleton, finSumNat]
      exact iff_true_intro (by funext i; exact Fin.elim0 i)
    | succ s =>
      simp [compositions, finSumNat]
  | succ k ih =>
    simp only [compositions, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      have hsum : finSumNat rest = s - a := ih.mp hrest
      simp only [finSumNat, Fin.cases_zero, Fin.cases_succ]
      rw [show (fun i : Fin k => rest i) = rest from rfl, hsum]
      omega
    · intro hsum
      simp only [finSumNat] at hsum
      refine ⟨m 0, by omega, fun i => m i.succ, ih.mpr (by omega), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

lemma compositions_nodup (k s : Nat) : (compositions k s).Nodup := by
  induction k generalizing s with
  | zero =>
    cases s with
    | zero => simp [compositions]
    | succ s => simp [compositions]
  | succ k ih =>
    unfold compositions
    refine nodup_flatMap (fun a _ => ?_) ?_
    · refine nodup_map ?_ (ih (s - a))
      intro f g hfg
      funext i
      have := congrFun hfg i.succ
      simpa using this
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro a b hab m hm1 hm2
      rcases List.mem_map.mp hm1 with ⟨f1, _, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨f2, _, heq⟩
      have h0 := congrFun heq 0
      simp only [Fin.cases_zero] at h0
      exact hab h0.symm

/-- All Cartan types of rank `r` (empty if `r = 0`). -/
def cartanTypesOfRank (r : Nat) : List CartanType :=
  (if h : 1 ≤ r then [.A r h] else []) ++
  (if h : 2 ≤ r then [.B r h] else []) ++
  (if h : 3 ≤ r then [.C r h] else []) ++
  (if h : 4 ≤ r then [.D r h] else []) ++
  (if r = 2 then [.G2] else []) ++
  (if r = 4 then [.F4] else []) ++
  (if r = 6 then [.E6] else []) ++
  (if r = 7 then [.E7] else []) ++
  (if r = 8 then [.E8] else [])

lemma cartanTypesOfRank_mem_iff {r : Nat} {X : CartanType} :
    X ∈ cartanTypesOfRank r ↔ X.rank = r := by
  unfold cartanTypesOfRank
  cases X with
  | A n hn =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try (rcases h with ⟨rfl⟩; rfl)
    · rintro rfl; simp [hn]
  | B n hn =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try (rcases h with ⟨rfl⟩; rfl)
    · rintro rfl; simp [hn]
  | C n hn =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try (rcases h with ⟨rfl⟩; rfl)
    · rintro rfl; simp [hn]
  | D n hn =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try (rcases h with ⟨rfl⟩; rfl)
    · rintro rfl; simp [hn]
  | G2 =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try omega
    · rintro rfl; simp
  | F4 =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try omega
    · rintro rfl; simp
  | E6 =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try omega
    · rintro rfl; simp
  | E7 =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try omega
    · rintro rfl; simp
  | E8 =>
    simp only [CartanType.rank, List.mem_append]
    constructor
    · intro h
      repeat (rcases h with h | h)
      all_goals try (split at h <;> simp at h)
      all_goals try omega
    · rintro rfl; simp

lemma cartanTypesOfRank_nodup (r : Nat) : (cartanTypesOfRank r).Nodup := by
  unfold cartanTypesOfRank
  by_cases h1 : 1 ≤ r <;> by_cases h2 : 2 ≤ r <;> by_cases h3 : 3 ≤ r <;> by_cases h4 : 4 ≤ r <;>
    by_cases h2e : r = 2 <;> by_cases h4e : r = 4 <;> by_cases h6e : r = 6 <;>
    by_cases h7e : r = 7 <;> by_cases h8e : r = 8 <;>
    simp [h1, h2, h3, h4, h2e, h4e, h6e, h7e, h8e]

/-- All nontrivial `IrrepSpec` of complexity `N`. -/
def enumLevelFn (N : Nat) : List IrrepSpec :=
  (List.range N).flatMap fun r =>
    (cartanTypesOfRank r).flatMap fun X =>
      (compositions X.rank (N - r)).map fun m => ⟨X, m⟩

lemma isNontrivial_iff_weightSum_pos {n : Nat} (m : Fin n → Nat) :
    IsNontrivialWeight m ↔ 0 < weightSum m := by
  constructor
  · exact finSumNat_pos_of_exists
  · intro hpos
    unfold weightSum at hpos
    induction n with
    | zero => simp [finSumNat] at hpos
    | succ n ih =>
      simp only [finSumNat] at hpos
      by_cases h0 : 0 < m 0
      · exact ⟨0, h0⟩
      · rcases ih (fun i => m i.succ) (by omega) with ⟨j, hj⟩
        exact ⟨j.succ, hj⟩

lemma enumLevelFn_mem_iff {N : Nat} {r : IrrepSpec} :
    r ∈ enumLevelFn N ↔ IsNontrivialWeight r.weight ∧ r.complexity = N := by
  unfold enumLevelFn
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, cartanTypesOfRank_mem_iff,
    compositions_mem_iff]
  constructor
  · rintro ⟨rk, hrk, X, hX, m, hm, rfl⟩
    refine ⟨(isNontrivial_iff_weightSum_pos m).mpr (by unfold weightSum; omega), ?_⟩
    dsimp only [IrrepSpec.complexity, weightSum]
    omega
  · rintro ⟨hnt, hcomp⟩
    have hpos := (isNontrivial_iff_weightSum_pos r.weight).mp hnt
    unfold IrrepSpec.complexity weightSum at hcomp hpos
    refine ⟨r.cartan.rank, by omega, r.cartan, rfl, r.weight, by omega, rfl⟩

lemma enumLevelFn_nodup (N : Nat) : (enumLevelFn N).Nodup := by
  unfold enumLevelFn
  refine nodup_flatMap (fun rk _ => ?_) ?_
  · refine nodup_flatMap (fun X _ => ?_) ?_
    · refine nodup_map ?_ (compositions_nodup X.rank (N - rk))
      intro m₁ m₂ heq
      cases heq; rfl
    · refine List.Pairwise.imp ?_ (cartanTypesOfRank_nodup rk)
      intro X Y hXY spec h1 h2
      rcases List.mem_map.mp h1 with ⟨m₁, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨m₂, _, heq⟩
      cases heq; exact hXY rfl
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro r₁ r₂ hr spec h1 h2
    rcases List.mem_flatMap.mp h1 with ⟨X₁, hX₁, hm₁⟩
    rcases List.mem_flatMap.mp h2 with ⟨X₂, hX₂, hm₂⟩
    rcases List.mem_map.mp hm₁ with ⟨m₁, _, rfl⟩
    rcases List.mem_map.mp hm₂ with ⟨m₂, _, heq⟩
    cases heq
    have hr1 := cartanTypesOfRank_mem_iff.mp hX₁
    have hr2 := cartanTypesOfRank_mem_iff.mp hX₂
    exact hr (by omega)

/-- All nontrivial `IrrepSpec` of dimension `≤ D`. -/
def enumFn (D : Nat) : List IrrepSpec :=
  ((List.range (D + 1)).flatMap enumLevelFn).filter fun r =>
    decide (weylNum r.cartan r.weight ≤ D * weylDen r.cartan)

theorem part4 :
    ∃ enum : Nat → List IrrepSpec,
      (∀ D r, r ∈ enum D →
        IsNontrivialWeight r.weight ∧ weylNum r.cartan r.weight ≤ D * weylDen r.cartan) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        r ∈ enum D) ∧
      (∀ D, (enum D).Nodup) ∧
      (∀ D₁ D₂, D₁ ≤ D₂ → ∀ r, r ∈ enum D₁ → r ∈ enum D₂) := by
  refine ⟨enumFn, ?_, ?_, ?_, ?_⟩
  · intro D r hr
    simp only [enumFn, List.mem_filter, List.mem_flatMap, List.mem_range] at hr
    rcases hr with ⟨⟨N, _, hN⟩, hdim⟩
    exact ⟨(enumLevelFn_mem_iff.mp hN).1, of_decide_eq_true hdim⟩
  · intro D r hnt hdim
    simp only [enumFn, List.mem_filter, List.mem_flatMap, List.mem_range]
    have hcomp_le : r.complexity ≤ D := by
      have h3 := part3 r.cartan r.weight hnt
      have hle : r.complexity * weylDen r.cartan ≤ D * weylDen r.cartan := Nat.le_trans h3 hdim
      exact Nat.le_of_mul_le_mul_right hle (part1 r.cartan).1
    exact ⟨⟨r.complexity, by omega, enumLevelFn_mem_iff.mpr ⟨hnt, rfl⟩⟩, decide_eq_true hdim⟩
  · intro D
    unfold enumFn
    refine nodup_filter _ ?_
    refine nodup_flatMap (fun N _ => enumLevelFn_nodup N) ?_
    refine List.Pairwise.imp ?_ List.nodup_range
    intro N₁ N₂ hN r h1 h2
    have c1 := (enumLevelFn_mem_iff.mp h1).2
    have c2 := (enumLevelFn_mem_iff.mp h2).2
    exact hN (by omega)
  · intro D₁ D₂ hD r hr
    simp only [enumFn, List.mem_filter, List.mem_flatMap, List.mem_range] at hr ⊢
    rcases hr with ⟨⟨N, hN, hrN⟩, hdim⟩
    have hdim1 := of_decide_eq_true hdim
    refine ⟨⟨N, by omega, hrN⟩, decide_eq_true (Nat.le_trans hdim1 (Nat.mul_le_mul_right _ hD))⟩

theorem part5 :
    ∃ enumLevel : Nat → List IrrepSpec,
      (∀ N r, r ∈ enumLevel N → IsNontrivialWeight r.weight ∧ r.complexity = N) ∧
      (∀ N r, IsNontrivialWeight r.weight → r.complexity = N → r ∈ enumLevel N) ∧
      (∀ N, (enumLevel N).Nodup) ∧
      (∀ D r, IsNontrivialWeight r.weight → weylNum r.cartan r.weight ≤ D * weylDen r.cartan →
        ∃ N ≤ D, r ∈ enumLevel N) := by
  refine ⟨enumLevelFn, fun _ _ h => enumLevelFn_mem_iff.mp h,
    fun _ _ h1 h2 => enumLevelFn_mem_iff.mpr ⟨h1, h2⟩, enumLevelFn_nodup, ?_⟩
  intro D r hnt hdim
  have hcomp_le : r.complexity ≤ D := by
    have h3 := part3 r.cartan r.weight hnt
    have hle : r.complexity * weylDen r.cartan ≤ D * weylDen r.cartan := Nat.le_trans h3 hdim
    exact Nat.le_of_mul_le_mul_right hle (part1 r.cartan).1
  exact ⟨r.complexity, hcomp_le, enumLevelFn_mem_iff.mpr ⟨hnt, rfl⟩⟩

end OMA.P_mo_154556

theorem OMA.solution : type_of% @OMA.S_mo_154556.main :=
  ⟨OMA.P_mo_154556.part1, OMA.P_mo_154556.part2, OMA.P_mo_154556.part3,
   OMA.P_mo_154556.part4, OMA.P_mo_154556.part5⟩
