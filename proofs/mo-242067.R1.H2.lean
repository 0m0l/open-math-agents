import OMAReductions.R_mo_242067_R1

/-!
证明 mo-242067.R1.H2：在右 Yamanouchi 条件下，RSK 对应在字符表大小 n 处完全唯一当且仅当 n ≤ 2。

证明结构：
1. 建立 RSK 单步记录与子表性质（rskAux / recordCell / IsSubtableau）及子表唯一性引理。
2. 证明正向（n ≤ 2）：对任意 w ∈ words n，在右侧补足 |w| 个 1 得到右 Yamanouchi 词，
   利用记录表子表性质强制 (f w).2 = (rsk w).2；再证明字符表 {1, 2} 上同形状同内容的
   半标准表唯一，从而 (f w).1 = (rsk w).1。
3. 建立完整的 RSK 双射性 Set.BijOn rsk (words n) (tableauPairs n)（通过显式逆插入 uninsertRow /
   uninsertAt 构造双边逆）。
4. 证明反向（n ≥ 3）：利用对换 [2, 1, 3] ↔ [3, 1, 2] 构造反例 f（两者具有相同内容、
   相同记录表 [[1, 3], [2]]、不同插入表，且均非右 Yamanouchi 词），满足全部条件但 f ≠ rsk。
-/

namespace OMA.Proof_mo_242067_R1_H2

open OMA.S_mo_242067

/-! ### 1. 基础列表与半标准表辅助引理 -/

private lemma exists_concat_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ init x, l = init ++ [x] := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (h rfl)
  | append_singleton init x _ => exact ⟨init, x, rfl⟩

private lemma list_eq_of_perm_pairwise {r₁ r₂ : List ℕ}
    (hp : r₁.Perm r₂) (h₁ : r₁.Pairwise (· ≤ ·)) (h₂ : r₂.Pairwise (· ≤ ·)) : r₁ = r₂ := by
  induction r₁ generalizing r₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases r₂ with
    | nil => exact (hp.symm.nil_eq).symm
    | cons b t₂ =>
      have ha_mem : a ∈ b :: t₂ := hp.subset (by simp)
      have hb_mem : b ∈ a :: t₁ := hp.symm.subset (by simp)
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha
        · exact le_rfl
        · exact (List.pairwise_cons.mp h₂).1 a ha
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb
        · exact le_rfl
        · exact (List.pairwise_cons.mp h₁).1 b hb
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih hp.cons_inv (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

private lemma pairwise_le_iff_getElem? (row : List ℕ) :
    row.Pairwise (· ≤ ·) ↔
      ∀ (i j a b : ℕ), i < j → row[i]? = some a → row[j]? = some b → a ≤ b := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j a b hij ha hb
    have hi : i < row.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha
      cases ha
    have hj : j < row.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
      cases hb
    rw [List.getElem?_eq_getElem hi] at ha
    rw [List.getElem?_eq_getElem hj] at hb
    cases ha; cases hb
    exact h i j hi hj hij
  · intro h i j hi hj hij
    exact h i j row[i] row[j] hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

private lemma semistandard_nil : semistandard [] := by
  refine ⟨by simp, ?_⟩
  intro i upper lower h1 _
  simp at h1

private lemma semistandard_cons_iff (row : List ℕ) (rest : Tableau) :
    semistandard (row :: rest) ↔
      (row ≠ [] ∧ row.Pairwise (· ≤ ·)) ∧
      semistandard rest ∧
      (∀ next tail, rest = next :: tail →
        next.length ≤ row.length ∧
        ∀ (j a b : ℕ), row[j]? = some a → next[j]? = some b → a < b) := by
  constructor
  · rintro ⟨hrows, hcol⟩
    refine ⟨hrows row (by simp), ⟨fun r hr => hrows r (by simp [hr]), ?_⟩, ?_⟩
    · intro i upper lower h1 h2
      exact hcol (i + 1) upper lower (by simpa using h1) (by simpa using h2)
    · intro next tail hrest
      subst hrest
      exact hcol 0 row next rfl rfl
  · rintro ⟨hrow, ⟨hrest_rows, hrest_col⟩, htop⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hrow
      · exact hrest_rows r hr'
    · intro i upper lower h1 h2
      cases i with
      | zero =>
        simp at h1
        subst h1
        cases rest with
        | nil => simp at h2
        | cons next tail =>
          simp at h2
          subst h2
          exact htop next tail rfl
      | succ i =>
        exact hrest_col i upper lower (by simpa using h1) (by simpa using h2)

private lemma mem_flatten_iff_exists_getElem? (p : Tableau) (x : ℕ) :
    x ∈ p.flatten ↔ ∃ i j : ℕ, (p[i]?).bind (fun row => row[j]?) = some x := by
  constructor
  · intro hx
    rw [List.mem_flatten] at hx
    obtain ⟨row, hrow, hxrow⟩ := hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxrow
    exact ⟨i, j, by simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]⟩
  · rintro ⟨i, j, hij⟩
    cases hpi : p[i]? with
    | none => simp [hpi] at hij
    | some row =>
      rw [hpi] at hij
      simp only [Option.bind_some] at hij
      exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hpi, List.mem_of_getElem? hij⟩

private lemma nodup_flatten_inj {q : Tableau} (hnodup : q.flatten.Nodup)
    {i₁ j₁ i₂ j₂ x : ℕ}
    (h1 : (q[i₁]?).bind (fun row => row[j₁]?) = some x)
    (h2 : (q[i₂]?).bind (fun row => row[j₂]?) = some x) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  induction q generalizing i₁ i₂ with
  | nil => simp at h1
  | cons row rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnodup
    obtain ⟨hrow_nd, hrest_nd, hdisj⟩ := hnodup
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.bind_some] at h1 h2
        have hj1 : j₁ < row.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
          cases h1
        have hj2 : j₂ < row.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h2
          cases h2
        rw [List.getElem?_eq_getElem hj1] at h1
        rw [List.getElem?_eq_getElem hj2] at h2
        cases h1
        have heq : row[j₁] = row[j₂] := Option.some.inj h2.symm
        exact ⟨rfl, (List.Nodup.getElem_inj_iff hrow_nd).mp heq⟩
      | succ i₂' =>
        simp only [List.getElem?_cons_zero, Option.bind_some] at h1
        simp only [List.getElem?_cons_succ] at h2
        have hx1 : x ∈ row := List.mem_of_getElem? h1
        have hx2 : x ∈ rest.flatten := (mem_flatten_iff_exists_getElem? rest x).mpr ⟨i₂', j₂, h2⟩
        exact False.elim (hdisj x hx1 x hx2 rfl)
    | succ i₁' =>
      cases i₂ with
      | zero =>
        simp only [List.getElem?_cons_succ] at h1
        simp only [List.getElem?_cons_zero, Option.bind_some] at h2
        have hx1 : x ∈ rest.flatten := (mem_flatten_iff_exists_getElem? rest x).mpr ⟨i₁', j₁, h1⟩
        have hx2 : x ∈ row := List.mem_of_getElem? h2
        exact False.elim (hdisj x hx2 x hx1 rfl)
      | succ i₂' =>
        simp only [List.getElem?_cons_succ] at h1 h2
        obtain ⟨hi, hj⟩ := ih hrest_nd h1 h2
        exact ⟨congrArg Nat.succ hi, hj⟩

/-- 若两个无空行的表均为同一无重复大表的子表且扁平化具有相同元素集，则两表相等。 -/
private lemma eq_of_isSubtableau_of_mem_iff {p₁ p₂ q : Tableau}
    (hne₁ : ∀ row ∈ p₁, row ≠ []) (hne₂ : ∀ row ∈ p₂, row ≠ [])
    (hsub₁ : IsSubtableau p₁ q) (hsub₂ : IsSubtableau p₂ q)
    (hnodup : q.flatten.Nodup)
    (hmem : ∀ x, x ∈ p₁.flatten ↔ x ∈ p₂.flatten) : p₁ = p₂ := by
  have hcell : ∀ (i j x : ℕ),
      (p₁[i]?).bind (fun (row : List ℕ) => row[j]?) = some x ↔
      (p₂[i]?).bind (fun (row : List ℕ) => row[j]?) = some x := by
    intro i j x
    constructor
    · intro h1
      have hq1 := hsub₁ i j x h1
      have hx2 : x ∈ p₂.flatten := (hmem x).mp ((mem_flatten_iff_exists_getElem? p₁ x).mpr ⟨i, j, h1⟩)
      obtain ⟨i', j', h2⟩ := (mem_flatten_iff_exists_getElem? p₂ x).mp hx2
      have hq2 := hsub₂ i' j' x h2
      obtain ⟨rfl, rfl⟩ := nodup_flatten_inj hnodup hq1 hq2
      exact h2
    · intro h2
      have hq2 := hsub₂ i j x h2
      have hx1 : x ∈ p₁.flatten := (hmem x).mpr ((mem_flatten_iff_exists_getElem? p₂ x).mpr ⟨i, j, h2⟩)
      obtain ⟨i', j', h1⟩ := (mem_flatten_iff_exists_getElem? p₁ x).mp hx1
      have hq1 := hsub₁ i' j' x h1
      obtain ⟨rfl, rfl⟩ := nodup_flatten_inj hnodup hq2 hq1
      exact h1
  apply List.ext_getElem?
  intro i
  cases h1 : p₁[i]? with
  | none =>
    cases h2 : p₂[i]? with
    | none => rfl
    | some r₂ =>
      have hr2_ne : r₂ ≠ [] := hne₂ r₂ (List.mem_of_getElem? h2)
      cases r₂ with
      | nil => exact False.elim (hr2_ne rfl)
      | cons a tl =>
        have hsome : (p₂[i]?).bind (fun row => row[0]?) = some a := by simp [h2]
        have h1' := (hcell i 0 a).mpr hsome
        simp [h1] at h1'
  | some r₁ =>
    cases h2 : p₂[i]? with
    | none =>
      have hr1_ne : r₁ ≠ [] := hne₁ r₁ (List.mem_of_getElem? h1)
      cases r₁ with
      | nil => exact False.elim (hr1_ne rfl)
      | cons a tl =>
        have hsome : (p₁[i]?).bind (fun row => row[0]?) = some a := by simp [h1]
        have h2' := (hcell i 0 a).mp hsome
        simp [h2] at h2'
    | some r₂ =>
      congr 1
      apply List.ext_getElem?
      intro j
      cases hj1 : r₁[j]? with
      | none =>
        cases hj2 : r₂[j]? with
        | none => rfl
        | some x =>
          have hsome : (p₂[i]?).bind (fun row => row[j]?) = some x := by simp [h2, hj2]
          have h1' := (hcell i j x).mpr hsome
          simp [h1, hj1] at h1'
      | some x =>
        have hsome : (p₁[i]?).bind (fun row => row[j]?) = some x := by simp [h1, hj1]
        have h2' := (hcell i j x).mp hsome
        simp only [h2, Option.bind_some] at h2'
        exact h2'.symm

private lemma isSubtableau_trans {p q r : Tableau}
    (h1 : IsSubtableau p q) (h2 : IsSubtableau q r) : IsSubtableau p r :=
  fun i j x h => h2 i j x (h1 i j x h)

private lemma isSubtableau_refl (p : Tableau) : IsSubtableau p p :=
  fun _ _ _ h => h

/-! ### 2. insertRow / insertLetter / recordCell / rsk 的基本性质 -/

private lemma insertRow_none_eq {x : ℕ} {row newRow : List ℕ}
    (h : insertRow x row = (newRow, none)) :
    newRow = row ++ [x] ∧ ∀ y ∈ row, y ≤ x := by
  induction row generalizing newRow with
  | nil =>
    simp [insertRow] at h
    exact ⟨h.symm, by simp⟩
  | cons y rest ih =>
    simp only [insertRow] at h
    split_ifs at h with hxy
    · cases h
    · rcases hrec : insertRow x rest with ⟨r', b'⟩
      rw [hrec] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hr', hle⟩ := ih hrec
      refine ⟨by simp [hr'], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · exact hle z hz'

private lemma insertRow_some_spec {x : ℕ} {row newRow : List ℕ} {y : ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : insertRow x row = (newRow, some y)) :
    newRow.length = row.length ∧
    x < y ∧
    ∃ j₀ : ℕ, j₀ < row.length ∧
      row[j₀]? = some y ∧
      newRow[j₀]? = some x ∧
      (∀ j, j < j₀ → newRow[j]? = row[j]? ∧ ∀ a, row[j]? = some a → a ≤ x) ∧
      (∀ j, j₀ < j → newRow[j]? = row[j]?) := by
  induction row generalizing newRow with
  | nil =>
    simp [insertRow] at h
  | cons a rest ih =>
    simp only [insertRow] at h
    split_ifs at h with hxa
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, hxa, 0, Nat.succ_pos _, rfl, rfl, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj
        cases j with
        | zero => omega
        | succ j' => simp
    · rcases hrec : insertRow x rest with ⟨r', b'⟩
      rw [hrec] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlen, hxy, j₀, hj₀, hrow_j₀, hnew_j₀, hlt, hgt⟩ :=
        ih (List.pairwise_cons.mp hrow).2 hrec
      refine ⟨by simp [hlen], hxy, j₀ + 1, Nat.succ_lt_succ hj₀,
        by simpa using hrow_j₀, by simpa using hnew_j₀, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          refine ⟨rfl, ?_⟩
          intro c hc
          simp at hc
          subst hc
          omega
        | succ j' =>
          simpa using hlt j' (Nat.lt_of_succ_lt_succ hj)
      · intro j hj
        cases j with
        | zero => omega
        | succ j' =>
          simpa using hgt j' (Nat.lt_of_succ_lt_succ hj)

private lemma insertRow_pairwise {x : ℕ} {row newRow : List ℕ} {b : Option ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : insertRow x row = (newRow, b)) :
    newRow ≠ [] ∧ newRow.Pairwise (· ≤ ·) := by
  cases b with
  | none =>
    obtain ⟨rfl, hle⟩ := insertRow_none_eq h
    refine ⟨by simp, ?_⟩
    rw [List.pairwise_append]
    exact ⟨hrow, List.pairwise_singleton _ _, fun a ha c hc => by simp at hc; subst hc; exact hle a ha⟩
  | some y =>
    obtain ⟨hlen, hxy, j₀, hj₀, hrow_j₀, hnew_j₀, hlt, hgt⟩ := insertRow_some_spec hrow h
    refine ⟨by intro he; rw [he] at hlen; simp at hlen; omega, ?_⟩
    rw [pairwise_le_iff_getElem?]
    intro i j a c hij ha hc
    by_cases hi : i < j₀
    · obtain ⟨hni, hale⟩ := hlt i hi
      rw [hni] at ha
      by_cases hj : j < j₀
      · rw [(hlt j hj).1] at hc
        exact (pairwise_le_iff_getElem? row).mp hrow i j a c hij ha hc
      · by_cases hjeq : j = j₀
        · subst hjeq
          rw [hnew_j₀] at hc; cases hc
          exact hale a ha
        · have hjgt : j₀ < j := by omega
          rw [hgt j hjgt] at hc
          exact (pairwise_le_iff_getElem? row).mp hrow i j a c hij ha hc
    · by_cases hieq : i = j₀
      · subst hieq
        rw [hnew_j₀] at ha; cases ha
        rw [hgt j hij] at hc
        have hyle : y ≤ c := (pairwise_le_iff_getElem? row).mp hrow i j y c hij hrow_j₀ hc
        omega
      · have higt : j₀ < i := by omega
        have hjgt : j₀ < j := by omega
        rw [hgt i higt] at ha
        rw [hgt j hjgt] at hc
        exact (pairwise_le_iff_getElem? row).mp hrow i j a c hij ha hc

private lemma insertRow_perm (x : ℕ) (row : List ℕ) :
    match insertRow x row with
    | (newRow, none) => newRow.Perm (x :: row)
    | (newRow, some y) => (y :: newRow).Perm (x :: row) := by
  induction row with
  | nil =>
    simp [insertRow]
  | cons a rest ih =>
    simp only [insertRow]
    split_ifs with hxa
    · dsimp
      exact List.Perm.swap x a rest
    · cases hrec : insertRow x rest with
      | mk r' b' =>
        rw [hrec] at ih
        cases b' with
        | none =>
          dsimp at ih ⊢
          exact (ih.cons a).trans (List.Perm.swap x a rest)
        | some y =>
          dsimp at ih ⊢
          exact (List.Perm.swap a y r').trans ((ih.cons a).trans (List.Perm.swap x a rest))

private lemma insertRow_le_entry {x : ℕ} {row newRow : List ℕ} {b : Option ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : insertRow x row = (newRow, b))
    {j a c : ℕ} (h1 : row[j]? = some a) (h2 : newRow[j]? = some c) : c ≤ a := by
  cases b with
  | none =>
    obtain ⟨rfl, _⟩ := insertRow_none_eq h
    have hj : j < row.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
      cases h1
    rw [List.getElem?_append_left hj, h1] at h2
    cases h2; exact le_rfl
  | some y =>
    obtain ⟨_, hxy, j₀, _, hrow_j₀, hnew_j₀, hlt, hgt⟩ := insertRow_some_spec hrow h
    rcases lt_trichotomy j j₀ with hlt' | rfl | hgt'
    · rw [(hlt j hlt').1, h1] at h2; cases h2; exact le_rfl
    · rw [hrow_j₀] at h1; rw [hnew_j₀] at h2; cases h1; cases h2; omega
    · rw [hgt j hgt', h1] at h2; cases h2; exact le_rfl

private lemma insertRow_none_gt_all {x : ℕ} {row newRow : List ℕ}
    (h : insertRow x row = (newRow, none)) {j a : ℕ} (ha : row[j]? = some a) : a ≤ x :=
  (insertRow_none_eq h).2 a (List.mem_of_getElem? ha)

private lemma insertLetter_semistandard {x : ℕ} {p : Tableau} (hp : semistandard p) :
    semistandard (insertLetter x p).1 := by
  induction p generalizing x with
  | nil =>
    simp only [insertLetter]
    rw [semistandard_cons_iff]
    exact ⟨⟨by simp, List.pairwise_singleton _ _⟩, semistandard_nil, by simp⟩
  | cons row rest ih =>
    rw [semistandard_cons_iff] at hp
    obtain ⟨⟨hrow_ne, hrow_pw⟩, hrest_ss, htop⟩ := hp
    simp only [insertLetter]
    cases hins : insertRow x row with
    | mk newRow bumped =>
      obtain ⟨hnew_ne, hnew_pw⟩ := insertRow_pairwise hrow_pw hins
      cases bumped with
      | none =>
        dsimp
        rw [semistandard_cons_iff]
        refine ⟨⟨hnew_ne, hnew_pw⟩, hrest_ss, ?_⟩
        intro next tail hrest
        obtain ⟨rfl, _⟩ := insertRow_none_eq hins
        obtain ⟨hlen, hcol⟩ := htop next tail hrest
        refine ⟨by simp; omega, ?_⟩
        intro j a b ha hb
        have hj : j < next.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
          cases hb
        have hjr : j < row.length := lt_of_lt_of_le hj hlen
        rw [List.getElem?_append_left hjr] at ha
        exact hcol j a b ha hb
      | some y =>
        dsimp
        rw [semistandard_cons_iff]
        refine ⟨⟨hnew_ne, hnew_pw⟩, ih hrest_ss, ?_⟩
        obtain ⟨hlen_new, hxy, j₀, hj₀, hrow_j₀, hnew_j₀, hlt_j₀, hgt_j₀⟩ :=
          insertRow_some_spec hrow_pw hins
        have hnew_le_x : ∀ j a, j ≤ j₀ → newRow[j]? = some a → a ≤ x := by
          intro j a hjj₀ ha
          rcases lt_or_eq_of_le hjj₀ with hjlt | rfl
          · obtain ⟨hni, hale⟩ := hlt_j₀ j hjlt
            rw [hni] at ha
            exact hale a ha
          · rw [hnew_j₀] at ha; cases ha; exact le_rfl
        cases rest with
        | nil =>
          intro next tail hrest
          simp only [insertLetter, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          refine ⟨by rw [hlen_new]; exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega)), ?_⟩
          intro j a b ha hb
          cases j with
          | zero =>
            simp at hb; subst hb
            have hle := hnew_le_x 0 a (Nat.zero_le j₀) ha
            omega
          | succ j' => simp at hb
        | cons next tail' =>
          obtain ⟨hlen_nt, hcol_nt⟩ := htop next tail' rfl
          have hnext_pw : next.Pairwise (· ≤ ·) := ((semistandard_cons_iff next tail').mp hrest_ss).1.2
          simp only [insertLetter]
          cases hins2 : insertRow y next with
          | mk newNext bumped2 =>
            cases bumped2 with
            | none =>
              intro next' tail'' hrest
              simp only [List.cons.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              obtain ⟨rfl, hnext_le_y⟩ := insertRow_none_eq hins2
              have hnext_len_le_j₀ : next.length ≤ j₀ := by
                by_contra hgt
                have hj₀_lt : j₀ < next.length := Nat.lt_of_not_ge hgt
                have hny := hnext_le_y next[j₀] (List.getElem_mem hj₀_lt)
                have hlt_col := hcol_nt j₀ y next[j₀] hrow_j₀ (List.getElem?_eq_getElem hj₀_lt)
                omega
              refine ⟨by simp [hlen_new]; omega, ?_⟩
              intro j a b ha hb
              by_cases hj : j < next.length
              · rw [List.getElem?_append_left hj] at hb
                have hjr : j < row.length := lt_of_lt_of_le hj hlen_nt
                have hle := insertRow_le_entry hrow_pw hins (List.getElem?_eq_getElem hjr) ha
                have hlt_col := hcol_nt j row[j] b (List.getElem?_eq_getElem hjr) hb
                omega
              · have hjeq : j = next.length := by
                  have hlt_len : j < (next ++ [y]).length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
                    cases hb
                  simp at hlt_len; omega
                subst hjeq
                rw [List.getElem?_append_right le_rfl] at hb
                simp at hb; subst hb
                have hle := hnew_le_x next.length a hnext_len_le_j₀ ha
                omega
            | some z =>
              intro next' tail'' hrest
              simp only [List.cons.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              obtain ⟨hlen2, hyz, j₁, hj₁, hnext_j₁, hnew2_j₁, hlt_j₁, hgt_j₁⟩ :=
                insertRow_some_spec hnext_pw hins2
              have hj₁_le_j₀ : j₁ ≤ j₀ := by
                by_contra hgt
                have hj₀_lt_j₁ : j₀ < j₁ := Nat.lt_of_not_ge hgt
                have hj₀_lt_next : j₀ < next.length := lt_trans hj₀_lt_j₁ hj₁
                have hle_y := (hlt_j₁ j₀ hj₀_lt_j₁).2 next[j₀] (List.getElem?_eq_getElem hj₀_lt_next)
                have hlt_col := hcol_nt j₀ y next[j₀] hrow_j₀ (List.getElem?_eq_getElem hj₀_lt_next)
                omega
              refine ⟨by rw [hlen2, hlen_new]; exact hlen_nt, ?_⟩
              intro j a b ha hb
              by_cases hjeq : j = j₁
              · subst hjeq
                rw [hnew2_j₁] at hb; cases hb
                have hle := hnew_le_x j a hj₁_le_j₀ ha
                omega
              · have hnb : newNext[j]? = next[j]? := by
                  rcases lt_or_gt_of_ne hjeq with hlt' | hgt'
                  · exact (hlt_j₁ j hlt').1
                  · exact hgt_j₁ j hgt'
                rw [hnb] at hb
                have hj_lt : j < next.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
                  cases hb
                have hjr : j < row.length := lt_of_lt_of_le hj_lt hlen_nt
                have hle := insertRow_le_entry hrow_pw hins (List.getElem?_eq_getElem hjr) ha
                have hlt_col := hcol_nt j row[j] b (List.getElem?_eq_getElem hjr) hb
                omega

private lemma insertLetter_perm (x : ℕ) (p : Tableau) :
    (insertLetter x p).1.flatten.Perm (x :: p.flatten) := by
  induction p generalizing x with
  | nil =>
    simp [insertLetter]
  | cons row rest ih =>
    simp only [insertLetter]
    have hperm := insertRow_perm x row
    cases hins : insertRow x row with
    | mk newRow bumped =>
      rw [hins] at hperm
      cases bumped with
      | none =>
        dsimp at hperm ⊢
        simpa [List.flatten_cons] using hperm.append_right rest.flatten
      | some y =>
        dsimp at hperm ⊢
        exact (List.Perm.append_left newRow (ih (x := y))).trans
          ((List.perm_middle (l₁ := newRow) (l₂ := rest.flatten) (a := y)).trans
            (hperm.append_right rest.flatten))

private lemma recordCell_shape (label : ℕ) (p q : Tableau) (x : ℕ)
    (hshape : p.map List.length = q.map List.length)
    (hrow : ∀ r' ∈ p, r' ≠ []) :
    (insertLetter x p).1.map List.length = (recordCell label (insertLetter x p).2 q).map List.length := by
  induction p generalizing q x with
  | nil =>
    cases q with
    | nil => simp [insertLetter, recordCell]
    | cons _ _ => simp at hshape
  | cons row rest ih =>
    cases q with
    | nil => simp at hshape
    | cons qrow qrest =>
      simp only [List.map_cons, List.cons.injEq] at hshape
      obtain ⟨hlen_eq, hrest_eq⟩ := hshape
      simp only [insertLetter]
      cases hins : insertRow x row with
      | mk newRow bumped =>
        cases bumped with
        | none =>
          obtain ⟨rfl, _⟩ := insertRow_none_eq hins
          simp [recordCell, hlen_eq, hrest_eq]
        | some y =>
          dsimp [recordCell]
          have hlen_new : newRow.length = row.length := by
            -- 利用 perm 长度相等无需 Pairwise 假设
            have hp := insertRow_perm x row
            rw [hins] at hp
            have hpl := hp.length_eq
            simp at hpl
            exact hpl
          simp [hlen_new, hlen_eq, ih qrest y hrest_eq (fun r' hr' => hrow r' (by simp [hr']))]

private lemma recordCell_flatten_perm (label r : ℕ) (q : Tableau) :
    (recordCell label r q).flatten.Perm (q.flatten ++ [label]) := by
  induction q generalizing r with
  | nil => simp [recordCell]
  | cons row rest ih =>
    cases r with
    | zero =>
      simp only [recordCell, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left row List.perm_append_comm
    | succ r' =>
      simp only [recordCell, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left row (ih r')

private lemma recordCell_isSubtableau (label r : ℕ) (q : Tableau) :
    IsSubtableau q (recordCell label r q) := by
  induction q generalizing r with
  | nil =>
    intro i j x h; simp at h
  | cons row rest ih =>
    cases r with
    | zero =>
      intro i j x h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.bind_some, recordCell] at h ⊢
        have hj : j < row.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
          cases h
        rwa [List.getElem?_append_left hj]
      | succ i' =>
        simpa [recordCell] using h
    | succ r' =>
      intro i j x h
      cases i with
      | zero => simpa [recordCell] using h
      | succ i' =>
        simp only [List.getElem?_cons_succ, recordCell] at h ⊢
        exact ih r' i' j x h

private lemma recordCell_mem_iff (label r : ℕ) (q : Tableau) (z : ℕ) :
    z ∈ (recordCell label r q).flatten ↔ z ∈ q.flatten ∨ z = label := by
  rw [(recordCell_flatten_perm label r q).mem_iff, List.mem_append, List.mem_singleton]

private lemma recordCell_semistandard {label r : ℕ} {q : Tableau}
    (hq : semistandard q)
    (hlt : ∀ z ∈ q.flatten, z < label)
    (hdec : ∀ (i : ℕ) (u l : List ℕ),
      (recordCell label r q)[i]? = some u → (recordCell label r q)[i + 1]? = some l →
        l.length ≤ u.length) :
    semistandard (recordCell label r q) := by
  have hrows : ∀ row ∈ recordCell label r q, row ≠ [] ∧ row.Pairwise (· ≤ ·) := by
    induction q generalizing r with
    | nil =>
      intro row hr
      simp [recordCell] at hr
      subst hr
      exact ⟨by simp, List.pairwise_singleton _ _⟩
    | cons a rest ih =>
      rw [semistandard_cons_iff] at hq
      obtain ⟨⟨ha_ne, ha_pw⟩, hrest_ss, _⟩ := hq
      cases r with
      | zero =>
        intro row hr
        simp only [recordCell, List.mem_cons] at hr
        rcases hr with rfl | hr'
        · refine ⟨by simp, ?_⟩
          rw [List.pairwise_append]
          refine ⟨ha_pw, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
          simp at hz; subst hz
          exact le_of_lt (hlt y (by simp [List.flatten_cons, hy]))
        · exact hrest_ss.1 row hr'
      | succ r' =>
        intro row hr
        simp only [recordCell, List.mem_cons] at hr
        rcases hr with rfl | hr'
        · exact ⟨ha_ne, ha_pw⟩
        · exact ih hrest_ss (fun z hz => hlt z (by simp [List.flatten_cons, hz]))
            (fun i u l hu hl => hdec (i + 1) u l (by simpa [recordCell] using hu) (by simpa [recordCell] using hl))
            row hr'
  refine ⟨hrows, ?_⟩
  intro i upper lower hu hl
  refine ⟨hdec i upper lower hu hl, ?_⟩
  intro j a b ha hb
  have hsub := recordCell_isSubtableau label r q
  -- 若 a 为旧元素且 b 为新元素 label，由 hlt 直接得 a < b；
  -- 实际上 a 不可能等于 label，因为 label 仅在表中出现一次且不高于 b
  have ha_mem : a ∈ (recordCell label r q).flatten :=
    (mem_flatten_iff_exists_getElem? _ a).mpr ⟨i, j, by simp [hu, ha]⟩
  have hb_mem : b ∈ (recordCell label r q).flatten :=
    (mem_flatten_iff_exists_getElem? _ b).mpr ⟨i + 1, j, by simp [hl, hb]⟩
  have hq_nd : (recordCell label r q).flatten.Nodup → False → a < b := fun _ h => h.elim
  -- 直接对 recordCell 的唯一新增位置分类
  have huniq : ∀ (i₁ j₁ i₂ j₂ : ℕ),
      ((recordCell label r q)[i₁]?).bind (fun (row : List ℕ) => row[j₁]?) = some label →
      ((recordCell label r q)[i₂]?).bind (fun (row : List ℕ) => row[j₂]?) = some label →
      i₁ = i₂ ∧ j₁ = j₂ := by
    clear hdec hrows hu hl ha hb ha_mem hb_mem hq_nd hsub i j a b upper lower
    induction q generalizing r with
    | nil =>
      intro i₁ j₁ i₂ j₂ h1 h2
      simp only [recordCell] at h1 h2
      cases i₁ <;> cases i₂ <;> simp at h1 h2
      cases j₁ <;> cases j₂ <;> simp at h1 h2
      exact ⟨rfl, rfl⟩
    | cons row rest ih =>
      have hlt_row : ∀ z ∈ row, z < label := fun z hz => hlt z (by simp [List.flatten_cons, hz])
      have hlt_rest : ∀ z ∈ rest.flatten, z < label := fun z hz => hlt z (by simp [List.flatten_cons, hz])
      cases r with
      | zero =>
        intro i₁ j₁ i₂ j₂ h1 h2
        simp only [recordCell] at h1 h2
        have hnot_rest : ∀ (i' j' : ℕ), (rest[i']?).bind (fun (row : List ℕ) => row[j']?) ≠ some label := by
          intro i' j' h'
          have := hlt_rest label ((mem_flatten_iff_exists_getElem? rest label).mpr ⟨i', j', h'⟩)
          omega
        cases i₁ with
        | succ i₁' => exact False.elim (hnot_rest i₁' j₁ (by simpa using h1))
        | zero =>
          cases i₂ with
          | succ i₂' => exact False.elim (hnot_rest i₂' j₂ (by simpa using h2))
          | zero =>
            simp only [List.getElem?_cons_zero, Option.bind_some] at h1 h2
            have hj1 : j₁ = row.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt1 | hgt1
              · rw [List.getElem?_append_left hlt1] at h1
                have := hlt_row label (List.mem_of_getElem? h1); omega
              · have : (row ++ [label]).length ≤ j₁ := by simp; omega
                rw [List.getElem?_eq_none this] at h1; cases h1
            have hj2 : j₂ = row.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt2 | hgt2
              · rw [List.getElem?_append_left hlt2] at h2
                have := hlt_row label (List.mem_of_getElem? h2); omega
              · have : (row ++ [label]).length ≤ j₂ := by simp; omega
                rw [List.getElem?_eq_none this] at h2; cases h2
            exact ⟨rfl, hj1.trans hj2.symm⟩
      | succ r' =>
        intro i₁ j₁ i₂ j₂ h1 h2
        simp only [recordCell] at h1 h2
        have hnot_row : ∀ (j' : ℕ), row[j']? ≠ some label := by
          intro j' h'
          have := hlt_row label (List.mem_of_getElem? h'); omega
        cases i₁ with
        | zero => exact False.elim (hnot_row j₁ (by simpa using h1))
        | succ i₁' =>
          cases i₂ with
          | zero => exact False.elim (hnot_row j₂ (by simpa using h2))
          | succ i₂' =>
            simp only [List.getElem?_cons_succ] at h1 h2
            obtain ⟨hi, hj⟩ := ih ((semistandard_cons_iff row rest).mp hq).2.1 hlt_rest i₁' j₁ i₂' j₂ h1 h2
            exact ⟨congrArg Nat.succ hi, hj⟩
  -- 分类讨论 a, b 是否等于 label
  have ha_ne_label : a ≠ label := by
    intro hal
    subst a
    have hb_ne_label : b ≠ label := by
      intro hbl
      subst b
      have heq := huniq i j (i + 1) j (by simp [hu, ha]) (by simp [hl, hb])
      omega
    have hb_in_q : b ∈ q.flatten := ((recordCell_mem_iff label r q b).mp hb_mem).resolve_right hb_ne_label
    -- (i+1, j) 必须是 q 中的原位置（因为该位置的值 b ≠ label）
    have hq_ij : (q[i + 1]?).bind (fun (row : List ℕ) => row[j]?) = some b := by
      have hdiff : ∀ (r' : ℕ) (q' : Tableau) (ii jj z : ℕ),
          z ≠ label → ((recordCell label r' q')[ii]?).bind (fun (row : List ℕ) => row[jj]?) = some z →
          (q'[ii]?).bind (fun (row : List ℕ) => row[jj]?) = some z := by
        intro r' q'
        induction q' generalizing r' with
        | nil =>
          intro ii jj z hz h'
          simp only [recordCell] at h'
          cases ii <;> simp at h'
          cases jj <;> simp at h'
          exact False.elim (hz h'.symm)
        | cons r0 rs ih' =>
          cases r' with
          | zero =>
            intro ii jj z hz h'
            cases ii with
            | zero =>
              simp only [recordCell, List.getElem?_cons_zero, Option.bind_some] at h' ⊢
              by_cases hjj : jj < r0.length
              · rwa [List.getElem?_append_left hjj] at h'
              · have hge : r0.length ≤ jj := Nat.le_of_not_lt hjj
                rw [List.getElem?_append_right hge] at h'
                cases hdiff0 : jj - r0.length with
                | zero => simp [hdiff0] at h'; exact False.elim (hz h'.symm)
                | succ k => simp [hdiff0] at h'
            | succ ii' => simpa [recordCell] using h'
          | succ r'' =>
            intro ii jj z hz h'
            cases ii with
            | zero => simpa [recordCell] using h'
            | succ ii' =>
              simp only [recordCell, List.getElem?_cons_succ] at h' ⊢
              exact ih' r'' ii' jj z hz h'
      exact hdiff r q (i + 1) j b hb_ne_label (by simp [hl, hb])
    cases hqi1 : q[i + 1]? with
    | none => simp [hqi1] at hq_ij
    | some qlo =>
      rw [hqi1, Option.bind_some] at hq_ij
      have hj_lo : j < qlo.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hq_ij; cases hq_ij
      have hi1_lt : i + 1 < q.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqi1; cases hqi1
      have hi_lt : i < q.length := Nat.lt_of_succ_lt hi1_lt
      have hqi : q[i]? = some q[i] := List.getElem?_eq_getElem hi_lt
      have hlen_q := (hq.2 i q[i] qlo hqi hqi1).1
      have hj_hi : j < q[i].length := lt_of_lt_of_le hj_lo hlen_q
      have hq_old : (q[i]?).bind (fun (row : List ℕ) => row[j]?) = some (q[i][j]) := by simp [hqi, List.getElem?_eq_getElem hj_hi]
      have hrc_old := hsub i j (q[i][j]) hq_old
      rw [hu, Option.bind_some, ha] at hrc_old
      have heq_val : q[i][j] = label := Option.some.inj hrc_old.symm
      have hmem_q : label ∈ q.flatten :=
        heq_val ▸ (mem_flatten_iff_exists_getElem? q (q[i][j])).mpr ⟨i, j, hq_old⟩
      have := hlt label hmem_q
      omega
  have ha_in_q : a ∈ q.flatten := ((recordCell_mem_iff label r q a).mp ha_mem).resolve_right ha_ne_label
  by_cases hbl : b = label
  · subst hbl
    exact hlt a ha_in_q
  · -- 两者皆为旧元素，直接用 hq.2
    have hback : ∀ (r' : ℕ) (q' : Tableau) (ii jj z : ℕ),
        z ≠ label → ((recordCell label r' q')[ii]?).bind (fun (row : List ℕ) => row[jj]?) = some z →
        (q'[ii]?).bind (fun (row : List ℕ) => row[jj]?) = some z := by
      intro r' q'
      induction q' generalizing r' with
      | nil =>
        intro ii jj z hz h'
        simp only [recordCell] at h'
        cases ii <;> simp at h'
        cases jj <;> simp at h'
        exact False.elim (hz h'.symm)
      | cons r0 rs ih' =>
        cases r' with
        | zero =>
          intro ii jj z hz h'
          cases ii with
          | zero =>
            simp only [recordCell, List.getElem?_cons_zero, Option.bind_some] at h' ⊢
            by_cases hjj : jj < r0.length
            · rwa [List.getElem?_append_left hjj] at h'
            · have hge : r0.length ≤ jj := Nat.le_of_not_lt hjj
              rw [List.getElem?_append_right hge] at h'
              cases hdiff0 : jj - r0.length with
              | zero => simp [hdiff0] at h'; exact False.elim (hz h'.symm)
              | succ k => simp [hdiff0] at h'
          | succ ii' => simpa [recordCell] using h'
        | succ r'' =>
          intro ii jj z hz h'
          cases ii with
          | zero => simpa [recordCell] using h'
          | succ ii' =>
            simp only [recordCell, List.getElem?_cons_succ] at h' ⊢
            exact ih' r'' ii' jj z hz h'
    have hqa := hback r q i j a ha_ne_label (by simp [hu, ha])
    have hqb := hback r q (i + 1) j b hbl (by simp [hl, hb])
    cases hqi : q[i]? with
    | none => simp [hqi] at hqa
    | some qup =>
      cases hqi1 : q[i + 1]? with
      | none => simp [hqi1] at hqb
      | some qlo =>
        rw [hqi, Option.bind_some] at hqa
        rw [hqi1, Option.bind_some] at hqb
        exact (hq.2 i qup qlo hqi hqi1).2 j a b hqa hqb

private def rskAux (w : List ℕ) : Tableau × Tableau × ℕ :=
  w.foldl (fun (p, q, k) x =>
    let (p', row) := insertLetter x p
    (p', recordCell (k + 1) row q, k + 1)) ([], [], 0)

private lemma rskAux_append_singleton (w : List ℕ) (x : ℕ) :
    rskAux (w ++ [x]) =
      let (p, q, k) := rskAux w
      let (p', row) := insertLetter x p
      (p', recordCell (k + 1) row q, k + 1) := by
  simp [rskAux]

private lemma rskAux_third (w : List ℕ) : (rskAux w).2.2 = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [rskAux_append_singleton]
    rcases h : rskAux w with ⟨p, q, k⟩
    rw [h] at ih
    dsimp at ih ⊢
    simp [ih]

private lemma rsk_eq_rskAux (w : List ℕ) :
    rsk w = ((rskAux w).1, (rskAux w).2.1) := by
  unfold rsk rskAux
  rfl

private lemma rsk_append_singleton (w : List ℕ) (x : ℕ) :
    rsk (w ++ [x]) =
      let (p', row) := insertLetter x (rsk w).1
      (p', recordCell (w.length + 1) row (rsk w).2) := by
  rw [rsk_eq_rskAux, rskAux_append_singleton, rsk_eq_rskAux]
  have hk := rskAux_third w
  rcases h : rskAux w with ⟨p, q, k⟩
  rw [h] at hk
  dsimp at hk ⊢
  subst hk
  rfl

private lemma rsk_isSubtableau_append_singleton (w : List ℕ) (x : ℕ) :
    IsSubtableau (rsk w).2 (rsk (w ++ [x])).2 := by
  rw [rsk_append_singleton]
  exact recordCell_isSubtableau (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2

private lemma rsk_isSubtableau_append (w ext : List ℕ) :
    IsSubtableau (rsk w).2 (rsk (w ++ ext)).2 := by
  induction ext using List.reverseRecOn with
  | nil => simpa using isSubtableau_refl (rsk w).2
  | append_singleton ext x ih =>
    rw [← List.append_assoc]
    exact isSubtableau_trans ih (rsk_isSubtableau_append_singleton (w ++ ext) x)

private lemma rsk_props (w : List ℕ) :
    semistandard (rsk w).1 ∧
    semistandard (rsk w).2 ∧
    (rsk w).1.map List.length = (rsk w).2.map List.length ∧
    (rsk w).1.flatten.Perm w ∧
    (rsk w).2.flatten.Perm (List.range' 1 w.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨semistandard_nil, semistandard_nil, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | append_singleton w x ih =>
    obtain ⟨hp_ss, hq_ss, hshape, hp_perm, hq_perm⟩ := ih
    rw [rsk_append_singleton]
    dsimp only
    have hp'_ss : semistandard (insertLetter x (rsk w).1).1 := insertLetter_semistandard hp_ss
    have hshape' : (insertLetter x (rsk w).1).1.map List.length =
        (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2).map List.length :=
      recordCell_shape (w.length + 1) (rsk w).1 (rsk w).2 x hshape
        (fun r hr => (hp_ss.1 r hr).1)
    have hq_lt : ∀ z ∈ (rsk w).2.flatten, z < w.length + 1 := by
      intro z hz
      rw [hq_perm.mem_iff, List.mem_range'] at hz
      omega
    have hq'_dec : ∀ (i : ℕ) (u l : List ℕ),
        (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2)[i]? = some u →
        (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2)[i + 1]? = some l →
        l.length ≤ u.length := by
      intro i u l hu hl
      have hlen_u : (insertLetter x (rsk w).1).1.map List.length =
          (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2).map List.length := hshape'
      have hmu : ((insertLetter x (rsk w).1).1.map List.length)[i]? = some u.length := by
        rw [hlen_u, List.getElem?_map, hu]; rfl
      have hml : ((insertLetter x (rsk w).1).1.map List.length)[i + 1]? = some l.length := by
        rw [hlen_u, List.getElem?_map, hl]; rfl
      rw [List.getElem?_map] at hmu hml
      cases hpi : (insertLetter x (rsk w).1).1[i]? with
      | none => simp [hpi] at hmu
      | some pu =>
        cases hpi1 : (insertLetter x (rsk w).1).1[i + 1]? with
        | none => simp [hpi1] at hml
        | some pl =>
          rw [hpi] at hmu; rw [hpi1] at hml
          simp only [Option.map_some, Option.some.injEq] at hmu hml
          rw [← hmu, ← hml]
          exact (hp'_ss.2 i pu pl hpi hpi1).1
    have hq'_ss := recordCell_semistandard hq_ss hq_lt hq'_dec
    have hp'_perm : (insertLetter x (rsk w).1).1.flatten.Perm (w ++ [x]) :=
      (insertLetter_perm x (rsk w).1).trans
        ((hp_perm.cons x).trans (List.perm_append_singleton x w).symm)
    have hq'_perm : (recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2).flatten.Perm
        (List.range' 1 (w ++ [x]).length) := by
      rw [List.length_append, List.length_singleton, List.range'_concat]
      simpa [Nat.add_comm] using
        (recordCell_flatten_perm (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2).trans
          (hq_perm.append_right [w.length + 1])
    exact ⟨hp'_ss, hq'_ss, hshape', hp'_perm, hq'_perm⟩

private lemma rsk_mapsTo (n : ℕ) : Set.MapsTo rsk (words n) (tableauPairs n) := by
  intro w hw
  obtain ⟨hp_ss, hq_ss, hshape, hp_perm, hq_perm⟩ := rsk_props w
  have hwords : (rsk w).1.flatten ∈ words n := fun x hx => hw x (hp_perm.subset hx)
  have hlen_eq : (rsk w).2.flatten.length = w.length := by
    have h := hq_perm.length_eq
    simpa [List.length_range'] using h
  refine ⟨hp_ss, hq_ss, hshape, hwords, ?_⟩
  rwa [hlen_eq]

/-! ### 3. 反向插入与 RSK 双射性 -/

private def uninsertRow (y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], y)
  | [a] => ([y], a)
  | a :: b :: rest =>
      if b < y then
        let (newTail, popped) := uninsertRow y (b :: rest)
        (a :: newTail, popped)
      else
        (y :: b :: rest, a)

private lemma uninsertRow_insertRow {x y : ℕ} {row newRow : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (h : insertRow x row = (newRow, some y)) :
    uninsertRow y newRow = (row, x) := by
  induction row generalizing newRow with
  | nil => simp [insertRow] at h
  | cons a rest ih =>
    simp only [insertRow] at h
    split_ifs at h with hxa
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases rest with
      | nil => simp [uninsertRow]
      | cons b rest' =>
        have hab : a ≤ b := (List.pairwise_cons.mp hrow).1 b (by simp)
        have hnot : ¬ b < a := by omega
        simp [uninsertRow, hnot]
    · rcases hrec : insertRow x rest with ⟨r', b'⟩
      rw [hrec] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hrest_pw := (List.pairwise_cons.mp hrow).2
      have hih := ih hrest_pw hrec
      obtain ⟨hlen, hxy, j₀, hj₀, hrow_j₀, hnew_j₀, hlt_j₀, _⟩ := insertRow_some_spec hrest_pw hrec
      cases r' with
      | nil => simp at hlen; omega
      | cons b' tl =>
        have hb'_lt_y : b' < y := by
          cases j₀ with
          | zero =>
            simp at hnew_j₀; subst hnew_j₀; exact hxy
          | succ j₀' =>
            obtain ⟨h0, hle0⟩ := hlt_j₀ 0 (Nat.succ_pos _)
            have h0' : rest[0]? = some b' := h0.symm
            have := hle0 b' h0'
            omega
        simp [uninsertRow, hb'_lt_y, hih]

private lemma uninsertRow_spec {y : ℕ} {row : List ℕ}
    (hrow : row.Pairwise (· ≤ ·)) (hhead : ∃ a, row[0]? = some a ∧ a < y) :
    let (oldRow, x) := uninsertRow y row
    oldRow.length = row.length ∧
    oldRow ≠ [] ∧
    oldRow.Pairwise (· ≤ ·) ∧
    x < y ∧
    insertRow x oldRow = (row, some y) ∧
    (x :: oldRow).Perm (y :: row) ∧
    ∃ j₀ : ℕ, j₀ < row.length ∧
      row[j₀]? = some x ∧
      oldRow[j₀]? = some y ∧
      (∀ j, j < j₀ → oldRow[j]? = row[j]?) ∧
      (∀ j, j₀ < j → oldRow[j]? = row[j]? ∧ ∀ c, row[j]? = some c → y ≤ c) := by
  induction row with
  | nil =>
    obtain ⟨a, ha, _⟩ := hhead; simp at ha
  | cons a rest ih =>
    obtain ⟨a0, ha0, hay⟩ := hhead
    simp at ha0; subst ha0
    cases rest with
    | nil =>
      simp only [uninsertRow]
      refine ⟨rfl, by simp, List.pairwise_singleton _ _, hay, by simp [insertRow, hay],
        List.Perm.swap y a [], 0, Nat.succ_pos _, rfl, rfl, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj
        cases j with
        | zero => omega
        | succ j' => exact ⟨rfl, by intro c hc; simp at hc⟩
    | cons b tl =>
      simp only [uninsertRow]
      have hab : a ≤ b := (List.pairwise_cons.mp hrow).1 b (by simp)
      have htail_pw : (b :: tl).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hrow).2
      split_ifs with hby
      · rcases hrec : uninsertRow y (b :: tl) with ⟨newTail, x⟩
        have hih := ih htail_pw ⟨b, rfl, hby⟩
        rw [hrec] at hih
        obtain ⟨hlen, hne, hpw, hxy, hins, hperm, j₀, hj₀, hr_j₀, ho_j₀, hlt_j₀, hgt_j₀⟩ := hih
        dsimp only
        have hax : a ≤ x := by
          have hxmem : x ∈ b :: tl := List.mem_of_getElem? hr_j₀
          exact (List.pairwise_cons.mp hrow).1 x hxmem
        have hnot_xa : ¬ x < a := by omega
        have hall_a : ∀ z ∈ newTail, a ≤ z := by
          intro z hz
          have hz' : z ∈ y :: b :: tl := hperm.subset (by simp [hz])
          rcases List.mem_cons.mp hz' with rfl | hz''
          · omega
          · exact (List.pairwise_cons.mp hrow).1 z hz''
        refine ⟨by simp [hlen], by simp, List.pairwise_cons.mpr ⟨hall_a, hpw⟩, hxy,
          by simp [insertRow, hnot_xa, hins], ?_, j₀ + 1, Nat.succ_lt_succ hj₀,
          by simpa using hr_j₀, by simpa using ho_j₀, ?_, ?_⟩
        · exact (List.Perm.swap a x newTail).trans
            ((hperm.cons a).trans (List.Perm.swap y a (b :: tl)))
        · intro j hj
          cases j with
          | zero => rfl
          | succ j' => exact hlt_j₀ j' (Nat.lt_of_succ_lt_succ hj)
        · intro j hj
          cases j with
          | zero => omega
          | succ j' => exact hgt_j₀ j' (Nat.lt_of_succ_lt_succ hj)
      · dsimp only
        have hyb : y ≤ b := by omega
        have hall_y : ∀ z ∈ b :: tl, y ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hyb
          · exact le_trans hyb ((List.pairwise_cons.mp htail_pw).1 z hz')
        refine ⟨rfl, by simp, List.pairwise_cons.mpr ⟨hall_y, htail_pw⟩, hay,
          by simp [insertRow, hay], List.Perm.swap y a (b :: tl),
          0, Nat.succ_pos _, rfl, rfl, ?_, ?_⟩
        · intro j hj; omega
        · intro j hj
          cases j with
          | zero => omega
          | succ j' =>
            refine ⟨rfl, ?_⟩
            intro c hc
            exact hall_y c (List.mem_of_getElem? hc)

private def uninsertAt : ℕ → Tableau → Tableau × ℕ
  | 0, [] => ([], 0)
  | 0, row :: rest =>
      match row.dropLast, row.getLast? with
      | [], some x => (rest, x)
      | init, some x => (init :: rest, x)
      | _, none => (rest, 0)
  | _ + 1, [] => ([], 0)
  | r + 1, row :: rest =>
      let (oldRest, y) := uninsertAt r rest
      let (oldRow, x) := uninsertRow y row
      (oldRow :: oldRest, x)

private lemma uninsertAt_insertLetter {x : ℕ} {p : Tableau} (hp : semistandard p) :
    uninsertAt (insertLetter x p).2 (insertLetter x p).1 = (p, x) := by
  induction p generalizing x with
  | nil =>
    simp [insertLetter, uninsertAt]
  | cons row rest ih =>
    rw [semistandard_cons_iff] at hp
    obtain ⟨⟨hrow_ne, hrow_pw⟩, hrest_ss, _⟩ := hp
    simp only [insertLetter]
    cases hins : insertRow x row with
    | mk newRow bumped =>
      cases bumped with
      | none =>
        obtain ⟨rfl, _⟩ := insertRow_none_eq hins
        dsimp [uninsertAt]
        rw [List.dropLast_concat, List.getLast?_concat]
        cases hrow_eq : row with
        | nil => exact False.elim (hrow_ne hrow_eq)
        | cons _ _ => rfl
      | some y =>
        dsimp [uninsertAt]
        have hih := ih (x := y) hrest_ss
        rw [hih]
        dsimp
        rw [uninsertRow_insertRow hrow_pw hins]

private def popCell : ℕ → Tableau → Tableau
  | _, [] => []
  | 0, row :: rest =>
      match row.dropLast with
      | [] => rest
      | init => init :: rest
  | r + 1, row :: rest => row :: popCell r rest

private lemma popCell_recordCell {label r : ℕ} {q : Tableau}
    (hq : ∀ row ∈ q, row ≠ []) (hr : r ≤ q.length) :
    popCell r (recordCell label r q) = q := by
  induction q generalizing r with
  | nil =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [recordCell, popCell]
  | cons row rest ih =>
    cases r with
    | zero =>
      simp only [recordCell, popCell, List.dropLast_concat]
      have hne : row ≠ [] := hq row (by simp)
      cases hrow : row with
      | nil => exact False.elim (hne hrow)
      | cons _ _ => rfl
    | succ r' =>
      simp only [recordCell, popCell]
      congr 1
      exact ih (fun a ha => hq a (by simp [ha])) (Nat.le_of_succ_le_succ hr)

private def findMaxRow (k : ℕ) : Tableau → ℕ
  | [] => 0
  | row :: rest => if row.getLast? = some k then 0 else findMaxRow k rest + 1

private lemma findMaxRow_recordCell {label r : ℕ} {q : Tableau}
    (hlt : ∀ z ∈ q.flatten, z < label) (hr : r ≤ q.length) :
    findMaxRow label (recordCell label r q) = r := by
  induction q generalizing r with
  | nil =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [recordCell, findMaxRow]
  | cons row rest ih =>
    cases r with
    | zero =>
      simp [recordCell, findMaxRow]
    | succ r' =>
      have hne : row.getLast? ≠ some label := by
        intro hlast
        have hmem : label ∈ row := List.mem_of_getLast? hlast
        have := hlt label (by simp [List.flatten_cons, hmem])
        omega
      simp only [recordCell, findMaxRow, hne, ↓reduceIte]
      congr 1
      exact ih (fun z hz => hlt z (by simp [List.flatten_cons, hz])) (Nat.le_of_succ_le_succ hr)

private lemma insertLetter_row_le (x : ℕ) (p : Tableau) :
    (insertLetter x p).2 ≤ p.length := by
  induction p generalizing x with
  | nil => simp [insertLetter]
  | cons row rest ih =>
    simp only [insertLetter]
    cases insertRow x row with
    | mk newRow bumped =>
      cases bumped with
      | none => exact Nat.zero_le _
      | some y => exact Nat.succ_le_succ (ih y)

private lemma rsk_inj (w₁ w₂ : List ℕ) (h : rsk w₁ = rsk w₂) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    have h1 := (rsk_props w₁).2.2.2.2.length_eq
    have h2 := (rsk_props w₂).2.2.2.2.length_eq
    rw [h] at h1
    have := h1.symm.trans h2
    simpa [List.length_range'] using this
  induction n : w₁.length generalizing w₁ w₂ with
  | zero =>
    have hw1 : w₁ = [] := List.length_eq_zero_iff.mp n
    have hw2 : w₂ = [] := List.length_eq_zero_iff.mp (hlen.symm.trans n)
    rw [hw1, hw2]
  | succ m ih =>
    obtain ⟨u₁, x₁, rfl⟩ := exists_concat_of_ne_nil (List.ne_nil_of_length_eq_add_one n)
    obtain ⟨u₂, x₂, rfl⟩ := exists_concat_of_ne_nil (List.ne_nil_of_length_eq_add_one (hlen.symm.trans n))
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at n hlen
    rw [rsk_append_singleton, rsk_append_singleton] at h
    dsimp only at h
    obtain ⟨hp_eq, hq_eq⟩ := Prod.mk.inj h
    have h1 := rsk_props u₁
    have h2 := rsk_props u₂
    have hlen_q1 : (rsk u₁).1.length = (rsk u₁).2.length := by
      have := congrArg List.length h1.2.2.1; simpa using this
    have hlen_q2 : (rsk u₂).1.length = (rsk u₂).2.length := by
      have := congrArg List.length h2.2.2.1; simpa using this
    have hr1_le : (insertLetter x₁ (rsk u₁).1).2 ≤ (rsk u₁).2.length :=
      hlen_q1 ▸ insertLetter_row_le x₁ (rsk u₁).1
    have hr2_le : (insertLetter x₂ (rsk u₂).1).2 ≤ (rsk u₂).2.length :=
      hlen_q2 ▸ insertLetter_row_le x₂ (rsk u₂).1
    have hlt1 : ∀ z ∈ (rsk u₁).2.flatten, z < u₁.length + 1 := fun z hz => by
      rw [h1.2.2.2.2.mem_iff, List.mem_range'] at hz; omega
    have hlt2 : ∀ z ∈ (rsk u₂).2.flatten, z < u₂.length + 1 := fun z hz => by
      rw [h2.2.2.2.2.mem_iff, List.mem_range'] at hz; omega
    have hrow_eq : (insertLetter x₁ (rsk u₁).1).2 = (insertLetter x₂ (rsk u₂).1).2 := by
      have f1 := findMaxRow_recordCell hlt1 hr1_le
      have f2 := findMaxRow_recordCell hlt2 hr2_le
      rw [← f1, ← f2, hq_eq, hlen]
    have hpu : ((rsk u₁).1, x₁) = ((rsk u₂).1, x₂) := by
      rw [← uninsertAt_insertLetter h1.1, ← uninsertAt_insertLetter h2.1, hp_eq, hrow_eq]
    obtain ⟨hp_prev, rfl⟩ := Prod.mk.inj hpu
    have hq_prev : (rsk u₁).2 = (rsk u₂).2 := by
      have p1 := popCell_recordCell (label := u₁.length + 1) (fun r hr => (h1.2.1.1 r hr).1) hr1_le
      have p2 := popCell_recordCell (label := u₂.length + 1) (fun r hr => (h2.2.1.1 r hr).1) hr2_le
      rw [← p1, ← p2, hq_eq, hrow_eq]
    have hu : u₁ = u₂ := ih u₁ u₂ (Prod.ext hp_prev hq_prev) hlen n
    rw [hu]

/-- 从半标准表 `p` 的合法角位置 `r` 反向弹出后，保持半标准性并给出 `insertLetter` 的右逆。 -/
private lemma uninsertAt_spec {p : Tableau} {r : ℕ}
    (hp : semistandard p) (hr : r < p.length)
    (hcorner : ∀ u l, p[r]? = some u → p[r + 1]? = some l → l.length < u.length) :
    let (p', x) := uninsertAt r p
    semistandard p' ∧
    insertLetter x p' = (p, r) ∧
    (x :: p'.flatten).Perm p.flatten ∧
    (∀ (k : ℕ) (row' row : List ℕ), p'[k]? = some row' → p[k]? = some row →
      ∀ (j a b : ℕ), row[j]? = some a → row'[j]? = some b → a ≤ b) ∧
    (p'.map List.length = (popCell r p).map List.length) ∧
    (∀ row, p[0]? = some row →
      ∃ j₁ < row.length, row[j₁]? = some x ∧
        (p'[0]? = none → row = [x]) ∧
        (∀ row', p'[0]? = some row' →
          (∀ j, j₁ ≤ j → ∀ c, row'[j]? = some c → x < c))) := by
  induction p generalizing r with
  | nil => simp at hr
  | cons row rest ih =>
    rw [semistandard_cons_iff] at hp
    obtain ⟨⟨hrow_ne, hrow_pw⟩, hrest_ss, htop⟩ := hp
    cases r with
    | zero =>
      obtain ⟨init, x, rfl⟩ := exists_concat_of_ne_nil hrow_ne
      simp only [uninsertAt, popCell, List.dropLast_concat, List.getLast?_concat]
      cases init with
      | nil =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons next tl =>
            have hlt := hcorner [x] next rfl rfl
            have hne := (hrest_ss.1 next (by simp)).1
            have : 0 < next.length := List.length_pos_of_ne_nil hne
            simp only [List.length_singleton] at hlt
            omega
        subst hrest_nil
        dsimp only
        refine ⟨semistandard_nil, by simp [insertLetter], by simp,
          by intro k r' r h1; simp at h1, rfl, ?_⟩
        intro row0 h0
        simp at h0; subst h0
        refine ⟨0, Nat.succ_pos _, rfl, fun _ => rfl, fun row' h' => by simp at h'⟩
      | cons a tl =>
        dsimp only
        let init' : List ℕ := a :: tl
        have hinit_ne : init' ≠ [] := by simp [init']
        have hinit_pw : init'.Pairwise (· ≤ ·) := by
          rw [List.pairwise_append] at hrow_pw
          exact hrow_pw.1
        have hinit_le_x : ∀ y ∈ init', y ≤ x := by
          rw [List.pairwise_append] at hrow_pw
          exact fun y hy => hrow_pw.2.2 y hy x (by simp)
        have hins_init : insertRow x init' = (init' ++ [x], none) := by
          have hall : ∀ (l : List ℕ), (∀ y ∈ l, y ≤ x) → insertRow x l = (l ++ [x], none) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons u us ihu =>
              have hux : u ≤ x := hl u (by simp)
              have hnot : ¬ x < u := by omega
              simp [insertRow, hnot, ihu (fun y hy => hl y (by simp [hy]))]
          exact hall init' hinit_le_x
        have hss' : semistandard (init' :: rest) := by
          rw [semistandard_cons_iff]
          refine ⟨⟨hinit_ne, hinit_pw⟩, hrest_ss, ?_⟩
          intro next tl' hrest
          obtain ⟨hlen, hcol⟩ := htop next tl' hrest
          have hlt := hcorner (init' ++ [x]) next rfl (by simp [hrest])
          simp only [List.length_append, List.length_singleton] at hlt
          refine ⟨by omega, ?_⟩
          intro j a' b' ha' hb'
          have hj : j < init'.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ha'
            cases ha'
          exact hcol j a' b' (by rw [List.getElem?_append_left hj]; exact ha') hb'
        have hins_let : insertLetter x (init' :: rest) = ((init' ++ [x]) :: rest, 0) := by
          simp [insertLetter, hins_init]
        have hperm : (x :: (init' :: rest).flatten).Perm ((init' ++ [x]) :: rest).flatten := by
          simp only [List.flatten_cons]
          exact (List.perm_append_singleton x init').symm.append_right rest.flatten
        refine ⟨hss', hins_let, hperm, ?_, rfl, ?_⟩
        · intro k r' r h1 h2 j a' b' ha' hb'
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            have hj : j < init'.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb'
              cases hb'
            rw [List.getElem?_append_left hj] at ha'
            rw [ha'] at hb'; cases hb'; exact le_rfl
          | succ k' =>
            simp only [List.getElem?_cons_succ] at h1 h2
            rw [h1] at h2; cases h2
            rw [ha'] at hb'; cases hb'; exact le_rfl
        · intro row0 h0
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
          subst h0
          refine ⟨init'.length, by simp [init'], by rw [List.getElem?_append_right le_rfl]; simp,
            fun h' => by simp at h', ?_⟩
          intro row' h' j hj c hc
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
          subst h'
          rw [List.getElem?_eq_none hj] at hc
          cases hc
    | succ r' =>
      have hr' : r' < rest.length := Nat.lt_of_succ_lt_succ hr
      have hcorner' : ∀ u l, rest[r']? = some u → rest[r' + 1]? = some l → l.length < u.length :=
        fun u l hu hl => hcorner u l (by simpa using hu) (by simpa using hl)
      cases rest with
      | nil => simp at hr'
      | cons next tl =>
        obtain ⟨hrest'_ss, hins_rest, hperm_rest, hmon_rest, hshape_rest, hj₁_spec⟩ :=
          ih hrest_ss hr' hcorner'
        rcases hrec : uninsertAt r' (next :: tl) with ⟨oldRest, y⟩
        rw [hrec] at hrest'_ss hins_rest hperm_rest hmon_rest hshape_rest hj₁_spec
        dsimp only at hrest'_ss hins_rest hperm_rest hmon_rest hshape_rest hj₁_spec
        obtain ⟨hlen_nt, hcol_nt⟩ := htop next tl rfl
        obtain ⟨j₁, hj₁_lt, hnext_j₁, hrest'_none, hrest'_gt⟩ := hj₁_spec next rfl
        have hj₁_lt_row : j₁ < row.length := lt_of_lt_of_le hj₁_lt hlen_nt
        have hrow_0_lt_y : ∃ a, row[0]? = some a ∧ a < y := by
          have h0_lt_row : 0 < row.length := Nat.lt_of_le_of_lt (Nat.zero_le j₁) hj₁_lt_row
          refine ⟨row[0], List.getElem?_eq_getElem h0_lt_row, ?_⟩
          have hle0 : row[0] ≤ row[j₁] := by
            by_cases hj10 : j₁ = 0
            · subst hj10; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp hrow_pw) 0 j₁ h0_lt_row hj₁_lt_row (Nat.pos_of_ne_zero hj10)
          have hlt_col := hcol_nt j₁ row[j₁] y (List.getElem?_eq_getElem hj₁_lt_row) hnext_j₁
          omega
        have hurow := uninsertRow_spec hrow_pw hrow_0_lt_y
        rcases huro : uninsertRow y row with ⟨oldRow, x⟩
        rw [huro] at hurow
        obtain ⟨hlen_old, hold_ne, hold_pw, hxy, hins_old, hperm_old, j₀, hj₀_lt, hrow_j₀, hold_j₀, hlt_j₀, hgt_j₀⟩ := hurow
        have hj₁_le_j₀ : j₁ ≤ j₀ := by
          by_contra hgt
          have hj₀_lt_j₁ : j₀ < j₁ := Nat.lt_of_not_ge hgt
          have hy_le := (hgt_j₀ j₁ hj₀_lt_j₁).2 row[j₁] (List.getElem?_eq_getElem hj₁_lt_row)
          have hlt_col := hcol_nt j₁ row[j₁] y (List.getElem?_eq_getElem hj₁_lt_row) hnext_j₁
          omega
        simp only [uninsertAt, popCell]
        rw [hrec]
        dsimp only
        rw [huro]
        dsimp only
        have hss_new : semistandard (oldRow :: oldRest) := by
          rw [semistandard_cons_iff]
          refine ⟨⟨hold_ne, hold_pw⟩, hrest'_ss, ?_⟩
          intro next' tl' holdRest_eq
          have hlen_next' : next'.length ≤ next.length := by
            have h0 := congrArg (·[0]?) hshape_rest
            rw [holdRest_eq] at h0
            simp only [List.map_cons, List.getElem?_cons_zero] at h0
            cases r' with
            | zero =>
              simp only [popCell] at h0
              cases hdl : next.dropLast with
              | nil =>
                have hnext1 : next.length = 1 := by
                  have hne := ((semistandard_cons_iff next tl).mp hrest_ss).1.1
                  have := congrArg List.length hdl; simp at this
                  have : 0 < next.length := List.length_pos_of_ne_nil hne
                  omega
                have hrest'_len_le : ∀ w ∈ oldRest, w.length ≤ next.length := by
                  intro w hw
                  cases hw_tl : tl with
                  | nil =>
                    rw [hw_tl, hdl] at h0; simp at h0
                  | cons n2 tl2 =>
                    have hlt_c := hcorner' next n2 rfl (by simp [hw_tl])
                    have hne2 := (((semistandard_cons_iff next (n2 :: tl2)).mp (hw_tl ▸ hrest_ss)).2.1.1 n2 (by simp)).1
                    have : 0 < n2.length := List.length_pos_of_ne_nil hne2
                    omega
                exact hrest'_len_le next' (by simp [holdRest_eq])
              | cons u us =>
                rw [hdl] at h0
                simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h0
                have hdl_len : (u :: us).length = next.length - 1 := by
                  rw [← hdl, List.length_dropLast]
                omega
            | succ r'' =>
              simp [popCell] at h0
              omega
          refine ⟨by rw [hlen_old]; exact le_trans hlen_next' hlen_nt, ?_⟩
          intro j a b ha hb
          by_cases hjeq : j = j₀
          · subst hjeq
            rw [hold_j₀] at ha; cases ha
            exact hrest'_gt next' (by simp [holdRest_eq]) j hj₁_le_j₀ b hb
          · have hrow_eq_j : oldRow[j]? = row[j]? := by
              rcases lt_or_gt_of_ne hjeq with hlt' | hgt'
              · exact hlt_j₀ j hlt'
              · exact (hgt_j₀ j hgt').1
            rw [hrow_eq_j] at ha
            have hj_lt_next : j < next.length := by
              have hj_lt_next' : j < next'.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb
                cases hb
              exact lt_of_lt_of_le hj_lt_next' hlen_next'
            have hlt_col := hcol_nt j a next[j] ha (List.getElem?_eq_getElem hj_lt_next)
            have hle_mon := hmon_rest 0 next' next (by simp [holdRest_eq]) rfl j next[j] b
              (List.getElem?_eq_getElem hj_lt_next) hb
            omega
        have hins_new : insertLetter x (oldRow :: oldRest) = (row :: next :: tl, r' + 1) := by
          simp only [insertLetter, hins_old, hins_rest]
        have hperm_new : (x :: (oldRow :: oldRest).flatten).Perm (row :: next :: tl).flatten := by
          simp only [List.flatten_cons]
          exact (hperm_old.append_right oldRest.flatten).trans
            (((List.perm_middle (l₁ := row) (l₂ := oldRest.flatten) (a := y)).symm).trans
              (List.Perm.append_left row hperm_rest))
        refine ⟨hss_new, hins_new, hperm_new, ?_, ?_, ?_⟩
        · intro k r1 r2 h1 h2 j a b ha hb
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            rcases lt_trichotomy j j₀ with hlt' | rfl | hgt'
            · rw [hlt_j₀ j hlt', ha] at hb; cases hb; exact le_rfl
            · rw [hrow_j₀] at ha; rw [hold_j₀] at hb; cases ha; cases hb; omega
            · rw [(hgt_j₀ j hgt').1, ha] at hb; cases hb; exact le_rfl
          | succ k' =>
            exact hmon_rest k' r1 r2 (by simpa using h1) (by simpa using h2) j a b ha hb
        · simp only [List.map_cons, hlen_old, hshape_rest]
        · intro row0 h0
          simp at h0; subst h0
          refine ⟨j₀, hj₀_lt, hrow_j₀, fun h' => by simp at h', ?_⟩
          intro row' h' j hj c hc
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
          subst h'
          rcases eq_or_lt_of_le hj with rfl | hjgt
          · rw [hold_j₀] at hc; cases hc; exact hxy
          · obtain ⟨heq, hyc⟩ := hgt_j₀ j hjgt
            rw [heq] at hc
            have := hyc c hc
            omega

private lemma popCell_rows_ok (r : ℕ) (q : Tableau) (hq : semistandard q) :
    ∀ row ∈ popCell r q, row ≠ [] ∧ row.Pairwise (· ≤ ·) := by
  induction q generalizing r with
  | nil => simp [popCell]
  | cons row rest ihq =>
    rw [semistandard_cons_iff] at hq
    cases r with
    | zero =>
      intro u hu
      dsimp [popCell] at hu
      cases hdl : row.dropLast with
      | nil =>
        rw [hdl] at hu
        exact hq.2.1.1 u hu
      | cons a tl =>
        rw [hdl] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · refine ⟨by simp, ?_⟩
          exact hq.1.2.sublist (hdl ▸ List.dropLast_sublist row)
        · exact hq.2.1.1 u hu'
    | succ r' =>
      intro u hu
      dsimp [popCell] at hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hq.1
      · exact ihq r' hq.2.1 u hu'

private lemma recordCell_popCell_eq (label r : ℕ) (q : Tableau) (qrow : List ℕ)
    (hq : semistandard q) (hqr : q[r]? = some qrow) (hlast : qrow.getLast? = some label)
    (hcorner : ∀ u l, q[r]? = some u → q[r + 1]? = some l → l.length < u.length) :
    recordCell label r (popCell r q) = q := by
  induction q generalizing r with
  | nil => simp at hqr
  | cons row rest ihq =>
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hqr
      subst hqr
      obtain ⟨init, y, hy⟩ := exists_concat_of_ne_nil (hq.1 row (by simp)).1
      rw [hy, List.getLast?_concat] at hlast
      cases hlast
      simp only [popCell, hy, List.dropLast_concat]
      cases hinit : init with
      | nil =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons next tl =>
            have hlt := hcorner [label] next (by simp [hy, hinit]) rfl
            have hne := (hq.1 next (by simp)).1
            have : 0 < next.length := List.length_pos_of_ne_nil hne
            simp only [List.length_singleton] at hlt
            omega
        subst hrest_nil
        simp [recordCell]
      | cons a tl =>
        simp [recordCell]
    | succ r' =>
      simp only [popCell, recordCell]
      congr 1
      exact ihq r' ((semistandard_cons_iff row rest).mp hq).2.1 (by simpa using hqr)
        (fun u l hu hl => hcorner u l (by simpa using hu) (by simpa using hl))

private lemma popCell_map_length (r : ℕ) (p q : Tableau)
    (hshape : p.map List.length = q.map List.length) :
    (popCell r p).map List.length = (popCell r q).map List.length := by
  induction p generalizing q r with
  | nil => cases q <;> simp at hshape ⊢
  | cons a ps ihs =>
    cases q with
    | nil => simp at hshape
    | cons b qs =>
      simp only [List.map_cons, List.cons.injEq] at hshape
      obtain ⟨hab, hpsqs⟩ := hshape
      cases r with
      | zero =>
        simp only [popCell]
        have hlen_dl : a.dropLast.length = b.dropLast.length := by simp [hab]
        cases ha : a.dropLast with
        | nil =>
          cases hb : b.dropLast with
          | nil => exact hpsqs
          | cons _ _ => rw [ha, hb] at hlen_dl; simp at hlen_dl
        | cons u us =>
          cases hb : b.dropLast with
          | nil => rw [ha, hb] at hlen_dl; simp at hlen_dl
          | cons v vs =>
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨by rw [← ha, ← hb]; exact hlen_dl, hpsqs⟩
      | succ r' =>
        simp only [popCell, List.map_cons, List.cons.injEq]
        exact ⟨hab, ihs r' qs hpsqs⟩

private lemma rsk_surj (n : ℕ) : Set.SurjOn rsk (words n) (tableauPairs n) := by
  intro pq hpq
  rcases pq with ⟨p, q⟩
  obtain ⟨hp_ss, hq_ss, hshape, hp_words, hq_perm⟩ := hpq
  suffices h : ∀ k : ℕ, ∀ (p q : Tableau),
      q.flatten.length = k →
      semistandard p → semistandard q →
      p.map List.length = q.map List.length →
      p.flatten ∈ words n →
      q.flatten.Perm (List.range' 1 k) →
      ∃ w ∈ words n, rsk w = (p, q) by
    exact h q.flatten.length p q rfl hp_ss hq_ss hshape hp_words hq_perm
  intro k
  induction k with
  | zero =>
    intro p q hlen hp_ss hq_ss hshape _ _
    have hq_nil : q = [] := by
      cases q with
      | nil => rfl
      | cons r rs =>
        have hne := (hq_ss.1 r (by simp)).1
        simp only [List.flatten_cons, List.length_append] at hlen
        have : 0 < r.length := List.length_pos_of_ne_nil hne
        omega
    subst hq_nil
    have hp_nil : p = [] := by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hshape
    subst hp_nil
    exact ⟨[], by simp [words], rfl⟩
  | succ m ih =>
    intro p q hlen hp_ss hq_ss hshape hp_words hq_perm
    have hm1_mem : m + 1 ∈ q.flatten := hq_perm.symm.subset (by simp [List.mem_range'_1])
    have hq_le : ∀ z ∈ q.flatten, z ≤ m + 1 := fun z hz => by
      have := hq_perm.subset hz
      rw [List.mem_range'_1] at this; omega
    have hq_nd : q.flatten.Nodup := hq_perm.nodup_iff.mpr (List.nodup_range')
    -- 找到包含 m + 1 的行 r
    obtain ⟨r, j_m, hqm⟩ := (mem_flatten_iff_exists_getElem? q (m + 1)).mp hm1_mem
    cases hqr : q[r]? with
    | none => simp [hqr] at hqm
    | some qrow =>
      rw [hqr, Option.bind_some] at hqm
      have hr_lt_q : r < q.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqr; cases hqr
      have hlen_pq : p.length = q.length := by
        have := congrArg List.length hshape; simpa using this
      have hr_lt_p : r < p.length := hlen_pq ▸ hr_lt_q
      have hqrow_mem : qrow ∈ q := List.mem_of_getElem? hqr
      have hqrow_pw : qrow.Pairwise (· ≤ ·) := (hq_ss.1 qrow hqrow_mem).2
      have hqrow_nd : qrow.Nodup := by
        have hsub : qrow.Sublist q.flatten := by
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hqrow_mem
          rw [hl, List.flatten_append, List.flatten_cons]
          exact (List.sublist_append_left qrow l₂.flatten).trans (List.sublist_append_right _ _)
        exact hq_nd.sublist hsub
      have hj_last : j_m + 1 = qrow.length := by
        have hj_lt : j_m < qrow.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hqm; cases hqm
        by_contra hne
        have hj1 : j_m + 1 < qrow.length := by omega
        have hle := (pairwise_le_iff_getElem? qrow).mp hqrow_pw j_m (j_m + 1) (m + 1) qrow[j_m + 1]
          (Nat.lt_succ_self _) hqm (List.getElem?_eq_getElem hj1)
        have hge := hq_le qrow[j_m + 1] (List.mem_flatten.mpr ⟨qrow, hqrow_mem, List.getElem_mem hj1⟩)
        have heq_val : qrow[j_m] = qrow[j_m + 1] := by
          rw [List.getElem?_eq_getElem hj_lt] at hqm
          have : qrow[j_m] = m + 1 := Option.some.inj hqm
          omega
        have := (List.Nodup.getElem_inj_iff hqrow_nd).mp heq_val
        omega
      have hqrow_last : qrow.getLast? = some (m + 1) := by
        rw [List.getLast?_eq_getElem?, show qrow.length - 1 = j_m by omega, hqm]
      have hcorner_q : ∀ u l, q[r]? = some u → q[r + 1]? = some l → l.length < u.length := by
        intro u l hu hl
        rw [hqr] at hu; cases hu
        obtain ⟨hle, hcol⟩ := hq_ss.2 r qrow l hqr hl
        by_contra hnot
        have hlen_eq : l.length = qrow.length := by omega
        have hj_lt_l : j_m < l.length := by omega
        have hlt_col := hcol j_m (m + 1) l[j_m] hqm (List.getElem?_eq_getElem hj_lt_l)
        have hl_le := hq_le l[j_m] (List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hl, List.getElem_mem hj_lt_l⟩)
        omega
      have hcorner_p : ∀ u l, p[r]? = some u → p[r + 1]? = some l → l.length < u.length := by
        intro u l hu hl
        have hmu : (p.map List.length)[r]? = some u.length := by rw [List.getElem?_map, hu]; rfl
        have hml : (p.map List.length)[r + 1]? = some l.length := by rw [List.getElem?_map, hl]; rfl
        rw [hshape, List.getElem?_map, hqr] at hmu
        rw [hshape, List.getElem?_map] at hml
        cases hqr1 : q[r + 1]? with
        | none => simp [hqr1] at hml
        | some qlo =>
          rw [hqr1] at hml
          simp only [Option.map_some, Option.some.injEq] at hmu hml
          rw [← hmu, ← hml]
          exact hcorner_q qrow qlo hqr hqr1
      -- 弹出 p 与 q 的角元素
      have hun := uninsertAt_spec hp_ss hr_lt_p hcorner_p
      rcases hup : uninsertAt r p with ⟨p', x⟩
      rw [hup] at hun
      obtain ⟨hp'_ss, hins_p, hperm_p, _, hshape_p', _⟩ := hun
      let q' := popCell r q
      have hq_rec : recordCell (m + 1) r q' = q :=
        recordCell_popCell_eq (m + 1) r q qrow hq_ss hqr hqrow_last hcorner_q
      have hq'_shape : p'.map List.length = q'.map List.length :=
        hshape_p'.trans (popCell_map_length r p q hshape)
      have hq'_ss : semistandard q' := by
        have hrows : ∀ row ∈ q', row ≠ [] ∧ row.Pairwise (· ≤ ·) := popCell_rows_ok r q hq_ss
        refine ⟨hrows, ?_⟩
        intro i u l hu hl
        have hlen_ul : l.length ≤ u.length := by
          have hmu : (p'.map List.length)[i]? = some u.length := by rw [hq'_shape, List.getElem?_map, hu]; rfl
          have hml : (p'.map List.length)[i + 1]? = some l.length := by rw [hq'_shape, List.getElem?_map, hl]; rfl
          rw [List.getElem?_map] at hmu hml
          cases hpi : p'[i]? with
          | none => simp [hpi] at hmu
          | some pu =>
            cases hpi1 : p'[i + 1]? with
            | none => simp [hpi1] at hml
            | some pl =>
              rw [hpi] at hmu; rw [hpi1] at hml
              simp only [Option.map_some, Option.some.injEq] at hmu hml
              rw [← hmu, ← hml]
              exact (hp'_ss.2 i pu pl hpi hpi1).1
        refine ⟨hlen_ul, ?_⟩
        intro j a b ha hb
        have hsub : IsSubtableau q' q := hq_rec ▸ recordCell_isSubtableau (m + 1) r q'
        have hqa := hsub i j a (by simp [hu, ha])
        have hqb := hsub (i + 1) j b (by simp [hl, hb])
        cases hqi : q[i]? with
        | none => simp [hqi] at hqa
        | some qup =>
          cases hqi1 : q[i + 1]? with
          | none => simp [hqi1] at hqb
          | some qlo =>
            rw [hqi, Option.bind_some] at hqa
            rw [hqi1, Option.bind_some] at hqb
            exact (hq_ss.2 i qup qlo hqi hqi1).2 j a b hqa hqb
      have hq'_perm : q'.flatten.Perm (List.range' 1 m) := by
        have hp1 : (q'.flatten ++ [m + 1]).Perm q.flatten := by
          rw [← hq_rec]
          exact (recordCell_flatten_perm (m + 1) r q').symm
        have hp2 : (q'.flatten ++ [m + 1]).Perm (List.range' 1 m ++ [m + 1]) := by
          have hrng : List.range' 1 (m + 1) = List.range' 1 m ++ [m + 1] := by
            rw [List.range'_concat]; simp [Nat.add_comm]
          exact hp1.trans (hrng ▸ hq_perm)
        exact (List.perm_append_right_iff [m + 1]).mp hp2
      have hq'_len : q'.flatten.length = m := by
        simpa [List.length_range'] using hq'_perm.length_eq
      have hp'_words : p'.flatten ∈ words n := fun z hz =>
        hp_words z (hperm_p.subset (by simp [hz]))
      have hx_words : 1 ≤ x ∧ x ≤ n :=
        hp_words x (hperm_p.subset (by simp))
      obtain ⟨w', hw', hrsk'⟩ := ih p' q' hq'_len hp'_ss hq'_ss hq'_shape hp'_words hq'_perm
      have hw'_len : w'.length = m := by
        have h1 := (rsk_props w').2.2.2.2.length_eq
        rw [hrsk'] at h1
        simpa [hq'_len, List.length_range'] using h1.symm
      refine ⟨w' ++ [x], ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz' | hz'
        · exact hw' z hz'
        · simp at hz'; subst hz'; exact hx_words
      · rw [rsk_append_singleton, hrsk', hw'_len]
        dsimp only
        rw [hins_p]
        dsimp only
        rw [hq_rec]

private lemma rsk_bijOn (n : ℕ) : Set.BijOn rsk (words n) (tableauPairs n) :=
  ⟨rsk_mapsTo n, fun w₁ _ w₂ _ h => rsk_inj w₁ w₂ h, rsk_surj n⟩

/-! ### 4. 正向证明：n ≤ 2 时完全唯一 -/

private lemma isSubtableau_f_append {n : ℕ} {yam : List ℕ → Prop} {f : Correspondence}
    (hf : SatisfiesConditions n yam f) {w ext : List ℕ}
    (hw : w ∈ words n) (hext : ext ∈ words n) :
    IsSubtableau (f w).2 (f (w ++ ext)).2 := by
  induction ext using List.reverseRecOn with
  | nil => simpa using isSubtableau_refl (f w).2
  | append_singleton ext x ih =>
    have hext' : ext ∈ words n := fun z hz => hext z (by simp [hz])
    have hx : 1 ≤ x ∧ x ≤ n := hext x (by simp)
    have hwe : w ++ ext ∈ words n := fun z hz => by
      rcases List.mem_append.mp hz with hz' | hz'
      · exact hw z hz'
      · exact hext' z hz'
    rw [← List.append_assoc]
    exact isSubtableau_trans (ih hext') (hf.2.2.1 (w ++ ext) hwe x hx.1 hx.2)

private lemma rightYamanouchi_append_ones {w : List ℕ} (hw : w ∈ words 2) :
    rightYamanouchi (w ++ List.replicate w.length 1) := by
  intro initial suffix hcat i hi
  by_cases hi1 : i = 1
  · subst hi1
    by_cases hlen : suffix.length ≤ w.length
    · -- suffix 为全 1 后缀
      have hall1 : ∀ z ∈ suffix, z = 1 := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
        have hcat_len : initial.length + suffix.length = w.length + w.length := by
          have := congrArg List.length hcat
          simpa using this.symm
        have hidx : initial.length + k < (w ++ List.replicate w.length 1).length := by
          rw [hcat, List.length_append]; omega
        have hget : suffix[k] = (w ++ List.replicate w.length 1)[initial.length + k] := by
          have := congrArg (·[initial.length + k]?) hcat
          rw [List.getElem?_eq_getElem hidx, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk] at this
          exact Option.some.inj this.symm
        rw [hget, List.getElem_append_right (by omega), List.getElem_replicate]
      have hcnt2 : suffix.count 2 = 0 := List.count_eq_zero.mpr fun h2 => by
        have := hall1 2 h2; omega
      change suffix.count 2 ≤ suffix.count 1
      omega
    · -- suffix 包含整个 replicate w.length 1
      have hsub_len : w.length ≤ suffix.length := Nat.le_of_not_ge hlen
      have hinit_le : initial.length ≤ w.length := by
        have := congrArg List.length hcat
        simp only [List.length_append, List.length_replicate] at this
        omega
      have hsuf_eq : suffix = w.drop initial.length ++ List.replicate w.length 1 := by
        have := congrArg (List.drop initial.length) hcat
        rw [List.drop_left, List.drop_append_of_le_length hinit_le] at this
        exact this.symm
      change suffix.count 2 ≤ suffix.count 1
      rw [hsuf_eq, List.count_append, List.count_append, List.count_replicate_self]
      have hcnt2_rep : (List.replicate w.length 1).count 2 = 0 :=
        List.count_eq_zero.mpr fun h2 => by have := List.eq_of_mem_replicate h2; omega
      have hcnt2_drop : (w.drop initial.length).count 2 ≤ w.length :=
        le_trans (List.count_le_length) (by simp)
      omega
  · -- i ≥ 2 时 i + 1 ≥ 3，词中无此字母
    have hi3 : 3 ≤ i + 1 := by omega
    have hnot : i + 1 ∉ suffix := by
      intro hm
      have hm' : i + 1 ∈ w ++ List.replicate w.length 1 := by rw [hcat]; simp [hm]
      rcases List.mem_append.mp hm' with hm1 | hm2
      · have := (hw (i + 1) hm1).2; omega
      · have := List.eq_of_mem_replicate hm2; omega
    rw [List.count_eq_zero.mpr hnot]
    exact Nat.zero_le _

private lemma semistandard_unique_words_two {p₁ p₂ : Tableau}
    (h1 : semistandard p₁) (h2 : semistandard p₂)
    (hshape : p₁.map List.length = p₂.map List.length)
    (hw1 : p₁.flatten ∈ words 2) (hw2 : p₂.flatten ∈ words 2)
    (hperm : p₁.flatten.Perm p₂.flatten) : p₁ = p₂ := by
  have hlen_le_two : ∀ p : Tableau, semistandard p → p.flatten ∈ words 2 → p.length ≤ 2 := by
    intro p hp hw
    by_contra hgt
    have h3 : 2 < p.length := Nat.lt_of_not_ge hgt
    have h0 : 0 < p.length := by omega
    have h1' : 1 < p.length := by omega
    have hr0_ne := (hp.1 p[0] (List.getElem_mem h0)).1
    have hr1_ne := (hp.1 p[1] (List.getElem_mem h1')).1
    have hr2_ne := (hp.1 p[2] (List.getElem_mem h3)).1
    have hp0 : 0 < p[0].length := List.length_pos_of_ne_nil hr0_ne
    have hp1 : 0 < p[1].length := List.length_pos_of_ne_nil hr1_ne
    have hp2 : 0 < p[2].length := List.length_pos_of_ne_nil hr2_ne
    have hlt01 := (hp.2 0 p[0] p[1] (List.getElem?_eq_getElem h0) (List.getElem?_eq_getElem h1')).2
      0 p[0][0] p[1][0] (List.getElem?_eq_getElem hp0) (List.getElem?_eq_getElem hp1)
    have hlt12 := (hp.2 1 p[1] p[2] (List.getElem?_eq_getElem h1') (List.getElem?_eq_getElem h3)).2
      0 p[1][0] p[2][0] (List.getElem?_eq_getElem hp1) (List.getElem?_eq_getElem hp2)
    have ha1 := (hw p[0][0] (List.mem_flatten.mpr ⟨p[0], List.getElem_mem h0, List.getElem_mem hp0⟩)).1
    have hc2 := (hw p[2][0] (List.mem_flatten.mpr ⟨p[2], List.getElem_mem h3, List.getElem_mem hp2⟩)).2
    omega
  have hl1 := hlen_le_two p₁ h1 hw1
  have hl2 := hlen_le_two p₂ h2 hw2
  have hlen_eq : p₁.length = p₂.length := by
    have := congrArg List.length hshape; simpa using this
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp at hshape
  | cons r₁ rest₁ =>
    cases p₂ with
    | nil => simp at hshape
    | cons r₂ rest₂ =>
      cases rest₁ with
      | nil =>
        cases rest₂ with
        | nil =>
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
          congr 1
          exact list_eq_of_perm_pairwise hperm (h1.1 r₁ (by simp)).2 (h2.1 r₂ (by simp)).2
        | cons _ _ => simp at hshape
      | cons s₁ tail₁ =>
        cases rest₂ with
        | nil => simp at hshape
        | cons s₂ tail₂ =>
          have ht1 : tail₁ = [] := by
            cases tail₁ with
            | nil => rfl
            | cons _ _ => simp at hl1
          have ht2 : tail₂ = [] := by
            cases tail₂ with
            | nil => rfl
            | cons _ _ => simp at hl2
          subst ht1; subst ht2
          have hall2 : ∀ (r s : List ℕ), semistandard [r, s] → [r, s].flatten ∈ words 2 →
              s = List.replicate s.length 2 := by
            intro r s hs hw
            apply List.eq_replicate_iff.mpr
            refine ⟨rfl, ?_⟩
            intro b hb
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
            obtain ⟨hlen_sr, hcol⟩ := hs.2 0 r s rfl rfl
            have hjr : j < r.length := lt_of_lt_of_le hj hlen_sr
            have hlt := hcol j r[j] s[j] (List.getElem?_eq_getElem hjr) (List.getElem?_eq_getElem hj)
            have hr1 := (hw r[j] (by simp [List.flatten_cons, List.getElem_mem hjr])).1
            have hs2 := (hw s[j] (by simp [List.flatten_cons, List.getElem_mem hj])).2
            omega
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hshape
          have hs_eq : s₁ = s₂ := by
            rw [hall2 r₁ s₁ h1 hw1, hall2 r₂ s₂ h2 hw2, hshape.2]
          subst hs_eq
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hperm
          have hr_perm : r₁.Perm r₂ := (List.perm_append_right_iff s₁).mp hperm
          have hr_eq : r₁ = r₂ :=
            list_eq_of_perm_pairwise hr_perm (h1.1 r₁ (by simp)).2 (h2.1 r₂ (by simp)).2
          rw [hr_eq]

private lemma forward_le_two {n : ℕ} (hn : n ≤ 2) (f : Correspondence)
    (hf : SatisfiesConditions n rightYamanouchi f) (w : List ℕ) (hw : w ∈ words n) :
    f w = rsk w := by
  by_cases hn0 : n = 0
  · subst hn0
    have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => have := hw a (by simp); omega
    subst hw_nil
    exact hf.2.2.2 [] hw (fun init suf h i _ => by
      have : suf = [] := by
        have := congrArg List.length h; simp at this; exact List.length_eq_zero_iff.mp (by omega)
      simp [this])
  · have hn1 : 1 ≤ n := by omega
    have hw2 : w ∈ words 2 := fun x hx => ⟨(hw x hx).1, le_trans (hw x hx).2 hn⟩
    let ext := List.replicate w.length 1
    have hext_n : ext ∈ words n := fun z hz => by
      have := List.eq_of_mem_replicate hz; subst this; exact ⟨le_rfl, hn1⟩
    have hwe_n : w ++ ext ∈ words n := fun z hz => by
      rcases List.mem_append.mp hz with hz' | hz'
      · exact hw z hz'
      · exact hext_n z hz'
    have hyam : rightYamanouchi (w ++ ext) := rightYamanouchi_append_ones hw2
    have hfe : f (w ++ ext) = rsk (w ++ ext) := hf.2.2.2 (w ++ ext) hwe_n hyam
    have hsub_f : IsSubtableau (f w).2 (rsk (w ++ ext)).2 := hfe ▸ isSubtableau_f_append hf hw hext_n
    have hsub_r : IsSubtableau (rsk w).2 (rsk (w ++ ext)).2 := rsk_isSubtableau_append w ext
    have hpair_f := hf.1.mapsTo hw
    have hpair_r := rsk_mapsTo n hw
    have hf_perm : (f w).1.flatten.Perm w := hf.2.1 w hw
    have hf_len2 : (f w).2.flatten.length = w.length := by
      have h1 : (f w).1.flatten.length = (f w).2.flatten.length := by
        rw [List.length_flatten, List.length_flatten, hpair_f.2.2.1]
      rw [← h1, hf_perm.length_eq]
    have hf_q_perm : (f w).2.flatten.Perm (List.range' 1 w.length) := by
      simpa [hf_len2] using hpair_f.2.2.2.2
    have hr_q_perm : (rsk w).2.flatten.Perm (List.range' 1 w.length) := (rsk_props w).2.2.2.2
    have hq_nd : (rsk (w ++ ext)).2.flatten.Nodup :=
      (rsk_props (w ++ ext)).2.2.2.2.nodup_iff.mpr List.nodup_range'
    have hq_eq : (f w).2 = (rsk w).2 :=
      eq_of_isSubtableau_of_mem_iff
        (fun r hr => (hpair_f.2.1.1 r hr).1)
        (fun r hr => (hpair_r.2.1.1 r hr).1)
        hsub_f hsub_r hq_nd
        (fun x => by rw [hf_q_perm.mem_iff, hr_q_perm.mem_iff])
    have hshape_p : (f w).1.map List.length = (rsk w).1.map List.length := by
      rw [hpair_f.2.2.1, hq_eq, ← hpair_r.2.2.1]
    have hp_perm_eq : (f w).1.flatten.Perm (rsk w).1.flatten :=
      hf_perm.trans (rsk_props w).2.2.2.1.symm
    have hp1_w2 : (f w).1.flatten ∈ words 2 := fun x hx =>
      ⟨(hpair_f.2.2.2.1 x hx).1, le_trans (hpair_f.2.2.2.1 x hx).2 hn⟩
    have hp2_w2 : (rsk w).1.flatten ∈ words 2 := fun x hx =>
      ⟨(hpair_r.2.2.2.1 x hx).1, le_trans (hpair_r.2.2.2.1 x hx).2 hn⟩
    have hp_eq : (f w).1 = (rsk w).1 :=
      semistandard_unique_words_two hpair_f.1 hpair_r.1 hshape_p hp1_w2 hp2_w2 hp_perm_eq
    exact Prod.ext hp_eq hq_eq

/-! ### 5. 反向构造：n ≥ 3 时的显式反例 -/

private def swapWord (w : List ℕ) : List ℕ :=
  if w = [2, 1, 3] then [3, 1, 2]
  else if w = [3, 1, 2] then [2, 1, 3]
  else w

private lemma swapWord_invol (w : List ℕ) : swapWord (swapWord w) = w := by
  unfold swapWord
  split_ifs <;> simp_all

private lemma swapWord_mem_words {n : ℕ} (hn : 3 ≤ n) {w : List ℕ} (hw : w ∈ words n) :
    swapWord w ∈ words n := by
  unfold swapWord
  split_ifs
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
  · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
  · exact hw

private lemma swapWord_perm (w : List ℕ) : (swapWord w).Perm w := by
  unfold swapWord
  split_ifs with h1 h2
  · subst h1
    exact (List.Perm.swap 1 3 [2]).trans
      (((List.Perm.swap 2 3 []).cons 1).trans (List.Perm.swap 2 1 [3]))
  · subst h2
    exact (List.Perm.swap 1 2 [3]).trans
      (((List.Perm.swap 3 2 []).cons 1).trans (List.Perm.swap 3 1 [2]))
  · exact List.Perm.refl w

private lemma rsk_snd_swapWord (w : List ℕ) : (rsk (swapWord w)).2 = (rsk w).2 := by
  unfold swapWord
  split_ifs with h1 h2
  · subst h1; decide
  · subst h2; decide
  · rfl

private lemma not_rightYamanouchi_213 : ¬ rightYamanouchi [2, 1, 3] := by
  intro h
  have h1 := h [2, 1] [3] rfl 2 (by omega)
  simp at h1

private lemma not_rightYamanouchi_312 : ¬ rightYamanouchi [3, 1, 2] := by
  intro h
  have h1 := h [3, 1] [2] rfl 1 (by omega)
  simp at h1

private lemma counterexample_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
        ∀ w ∈ words n, f w = rsk w) := by
  intro hall
  let f : Correspondence := fun w => rsk (swapWord w)
  have hf : SatisfiesConditions n rightYamanouchi f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hbij := rsk_bijOn n
      refine ⟨fun w hw => hbij.mapsTo (swapWord_mem_words hn hw),
        fun w₁ hw₁ w₂ hw₂ heq => ?_,
        fun pq hpq => ?_⟩
      · have hsw := hbij.injOn (swapWord_mem_words hn hw₁) (swapWord_mem_words hn hw₂) heq
        calc w₁ = swapWord (swapWord w₁) := (swapWord_invol w₁).symm
          _ = swapWord (swapWord w₂) := congrArg swapWord hsw
          _ = w₂ := swapWord_invol w₂
      · obtain ⟨w, hw, rfl⟩ := hbij.surjOn hpq
        exact ⟨swapWord w, swapWord_mem_words hn hw, by simp [f, swapWord_invol]⟩
    · intro w _
      exact (rsk_props (swapWord w)).2.2.2.1.trans (swapWord_perm w)
    · intro w _ i _ _
      simp only [f, rsk_snd_swapWord]
      exact rsk_isSubtableau_append_singleton w i
    · intro w _ hyam
      change rsk (swapWord w) = rsk w
      unfold swapWord
      split_ifs with h1 h2
      · subst h1; exact False.elim (not_rightYamanouchi_213 hyam)
      · subst h2; exact False.elim (not_rightYamanouchi_312 hyam)
      · rfl
  have h213 : [2, 1, 3] ∈ words n := by
    intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
  have heq := hall f hf [2, 1, 3] h213
  have hne : rsk [3, 1, 2] ≠ rsk [2, 1, 3] := by decide
  exact hne (by simpa [f, swapWord] using heq)

end OMA.Proof_mo_242067_R1_H2

theorem OMA.solution : OMA.R_mo_242067_R1.H2 := by
  intro n
  constructor
  · intro hall
    by_contra hgt
    exact OMA.Proof_mo_242067_R1_H2.counterexample_ge_three (by omega) hall
  · intro hn f hf w hw
    exact OMA.Proof_mo_242067_R1_H2.forward_le_two hn f hf w hw
