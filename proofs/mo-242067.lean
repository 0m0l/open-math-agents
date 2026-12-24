import OMAStatements.S_mo_242067
import Mathlib
-- Credit: @pankajarm
-- Proof: RSK bijectivity via reverse bumping on the list-based tableaux, then explicit
-- counterexample correspondences rsk ∘ σ for the iff directions.

namespace OMA.S_mo_242067

def Below (u l : List ℕ) : Prop :=
  l.length ≤ u.length ∧ ∀ (j a b : ℕ), u[j]? = some a → l[j]? = some b → a < b

def RowOk (r : List ℕ) : Prop := r ≠ [] ∧ r.Pairwise (· ≤ ·)

def SSu : List ℕ → Tableau → Prop
  | _, [] => True
  | u, r :: rest => Below u r ∧ RowOk r ∧ SSu r rest

def SS : Tableau → Prop
  | [] => True
  | r :: rest => RowOk r ∧ SSu r rest

theorem semistandard_cons (r : List ℕ) (rest : Tableau) :
    semistandard (r :: rest) ↔
      RowOk r ∧ (∀ l, rest.head? = some l → Below r l) ∧ semistandard rest := by
  unfold semistandard
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 r (by simp), ?_, ⟨fun row hr => h1 row (by simp [hr]),
      fun i u l hu hl => h2 (i+1) u l (by simpa using hu) (by simpa using hl)⟩⟩
    intro l hl
    cases rest with
    | nil => simp at hl
    | cons l' rest' =>
      simp at hl; subst hl
      exact h2 0 r l' rfl rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩
    · intro row hrow
      simp only [List.mem_cons] at hrow
      rcases hrow with rfl | hrow
      · exact h1
      · exact h3 row hrow
    · intro i u l hu hl
      cases i with
      | zero =>
        simp at hu; subst hu
        apply h2
        cases rest with
        | nil => simp at hl
        | cons a b => simpa using hl
      | succ i => exact h4 i u l (by simpa using hu) (by simpa using hl)

theorem semistandard_nil : semistandard [] := by
  unfold semistandard; simp

theorem ssu_iff (u : List ℕ) : ∀ (p : Tableau),
    SSu u p ↔ (∀ l, p.head? = some l → Below u l) ∧ SS p
  | [] => by simp [SSu, SS]
  | r :: rest => by simp [SSu, SS]

theorem ss_iff : ∀ p : Tableau, semistandard p ↔ SS p
  | [] => by simp [SS, semistandard_nil]
  | r :: rest => by
    rw [semistandard_cons, ss_iff rest, SS, ssu_iff]

theorem sorted_le {l : List ℕ} (h : l.Pairwise (· ≤ ·)) {i j a b : ℕ} (hij : i ≤ j)
    (ha : l[i]? = some a) (hb : l[j]? = some b) : a ≤ b := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · rw [ha] at hb; cases hb; exact le_refl _
  · rw [List.pairwise_iff_getElem] at h
    rw [List.getElem?_eq_some_iff] at ha hb
    obtain ⟨hi, rfl⟩ := ha
    obtain ⟨hj, rfl⟩ := hb
    exact h i j hi hj hlt

theorem getElem?_isSome_of_le {l : List ℕ} {i j b : ℕ} (hij : i ≤ j) (hb : l[j]? = some b) :
    ∃ a, l[i]? = some a := by
  rw [List.getElem?_eq_some_iff] at hb
  obtain ⟨hj, _⟩ := hb
  exact ⟨l[i], by simp⟩

theorem below_append_upper {r l : List ℕ} (s : List ℕ) (h : Below r l) : Below (r ++ s) l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  intro j a b ha hb
  have hj : j < l.length := by
    rw [List.getElem?_eq_some_iff] at hb; exact hb.1
  rw [List.getElem?_append_left (by omega)] at ha
  exact h2 j a b ha hb

theorem getElem?_mid (A B : List ℕ) (x y k : ℕ) :
    (A ++ x :: B)[k]? = if k = A.length then some x else (A ++ y :: B)[k]? := by
  rcases lt_trichotomy k A.length with h | h | h
  · rw [if_neg (by omega), List.getElem?_append_left h, List.getElem?_append_left h]
  · subst h; simp
  · rw [if_neg (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - A.length = m + 1 := ⟨k - A.length - 1, by omega⟩
    rw [hm]; simp

theorem below_mid_smaller {A B l : List ℕ} {x y : ℕ} (h : Below (A ++ y :: B) l) (hxy : x ≤ y) :
    Below (A ++ x :: B) l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  intro j a b ha hb
  rw [getElem?_mid A B x y] at ha
  split_ifs at ha with hj
  · cases ha
    have := h2 j y b (by subst hj; simp) hb
    omega
  · exact h2 j a b ha hb

theorem below_mid_larger {A B u : List ℕ} {x y : ℕ} (h : Below u (A ++ y :: B))
    (hx : ∀ a, u[A.length]? = some a → a < x) :
    Below u (A ++ x :: B) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  intro j a b ha hb
  rw [getElem?_mid A B x y] at hb
  split_ifs at hb with hj
  · cases hb; subst hj; exact hx a ha
  · exact h2 j a b ha hb

theorem insertRow_le (x : ℕ) : ∀ row : List ℕ, (∀ a ∈ row, a ≤ x) →
    insertRow x row = (row ++ [x], none)
  | [], _ => rfl
  | y :: rest, h => by
    have hy : ¬ x < y := by have := h y (by simp); omega
    have ih := insertRow_le x rest (fun a ha => h a (by simp [ha]))
    simp only [insertRow, hy, if_false, ih]
    rfl

theorem insertRow_split (x y : ℕ) (B : List ℕ) : ∀ A : List ℕ, (∀ a ∈ A, a ≤ x) → x < y →
    insertRow x (A ++ y :: B) = (A ++ x :: B, some y)
  | [], _, hxy => by simp [insertRow, hxy]
  | c :: A, h, hxy => by
    have hc : ¬ x < c := by have := h c (by simp); omega
    have ih := insertRow_split x y B A (fun a ha => h a (by simp [ha])) hxy
    simp only [List.cons_append, insertRow, hc, if_false, ih]

theorem row_cases (x : ℕ) : ∀ row : List ℕ, (∀ a ∈ row, a ≤ x) ∨
    ∃ A y B, row = A ++ y :: B ∧ (∀ a ∈ A, a ≤ x) ∧ x < y
  | [] => Or.inl (by simp)
  | c :: rest => by
    by_cases hc : x < c
    · exact Or.inr ⟨[], c, rest, rfl, by simp, hc⟩
    · rcases row_cases x rest with h | ⟨A, y, B, rfl, hA, hxy⟩
      · left; intro a ha; simp at ha; rcases ha with rfl | ha
        · omega
        · exact h a ha
      · right; refine ⟨c :: A, y, B, rfl, ?_, hxy⟩
        intro a ha; simp at ha; rcases ha with rfl | ha
        · omega
        · exact hA a ha

theorem insertLetter_none (x : ℕ) (row : List ℕ) (rest : Tableau) (h : ∀ a ∈ row, a ≤ x) :
    insertLetter x (row :: rest) = ((row ++ [x]) :: rest, 0) := by
  simp only [insertLetter, insertRow_le x row h]

theorem insertLetter_some (x y : ℕ) (A B : List ℕ) (rest : Tableau) (hA : ∀ a ∈ A, a ≤ x)
    (hxy : x < y) : insertLetter x ((A ++ y :: B) :: rest) =
      ((A ++ x :: B) :: (insertLetter y rest).1, (insertLetter y rest).2 + 1) := by
  simp only [insertLetter, insertRow_split x y B A hA hxy]

def Good (u : List ℕ) (x : ℕ) (r : List ℕ) : Prop :=
  ∃ j a : ℕ, u[j]? = some a ∧ a < x ∧ ∀ k b : ℕ, j ≤ k → r[k]? = some b → x < b

theorem rowOk_append {r : List ℕ} {x : ℕ} (h : RowOk r) (hx : ∀ a ∈ r, a ≤ x) :
    RowOk (r ++ [x]) := by
  refine ⟨by simp, ?_⟩
  rw [List.pairwise_append]
  exact ⟨h.2, by simp, fun a ha b hb => by simp at hb; subst hb; exact hx a ha⟩

theorem rowOk_mid {A B : List ℕ} {x y : ℕ} (h : RowOk (A ++ y :: B)) (hA : ∀ a ∈ A, a ≤ x)
    (hxy : x < y) : RowOk (A ++ x :: B) := by
  refine ⟨by simp, ?_⟩
  have h2 := h.2
  rw [List.pairwise_append, List.pairwise_cons] at h2 ⊢
  obtain ⟨hA', ⟨hyB, hB⟩, hAB⟩ := h2
  refine ⟨hA', ⟨fun b hb => by have := hyB b hb; omega, hB⟩, ?_⟩
  intro a ha b hb
  simp at hb
  rcases hb with rfl | hb
  · exact hA a ha
  · have := hA a ha; have := hyB b hb; omega

theorem below_ss_mono : ∀ {r r' : List ℕ} (rest : Tableau),
    (∀ l, Below r l → Below r' l) → SSu r rest → SSu r' rest
  | _, _, [], _, _ => trivial
  | _, _, l :: rest, hm, ⟨h1, h2, h3⟩ => ⟨hm l h1, h2, h3⟩

theorem ins_ssu : ∀ (p : Tableau) (x : ℕ) (u : List ℕ), SSu u p → u.Pairwise (· ≤ ·) →
    Good u x (p.headD []) → SSu u (insertLetter x p).1
  | [], x, u, _, hu, ⟨j, a, hja, hax, _⟩ => by
    show Below u [x] ∧ RowOk [x] ∧ True
    refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, trivial⟩
    · obtain ⟨a0, ha0⟩ := getElem?_isSome_of_le (Nat.zero_le j) hja
      have : 0 < u.length := by
        rw [List.getElem?_eq_some_iff] at ha0; exact ha0.1
      simp; omega
    · intro k c b hc hb
      cases k with
      | succ k => simp at hb
      | zero =>
        simp at hb; subst hb
        have := sorted_le hu (Nat.zero_le j) hc hja
        omega
  | r :: rest, x, u, ⟨hb, hr, hs⟩, hu, ⟨j, a, hja, hax, hk⟩ => by
    rcases row_cases x r with hle | ⟨A, y, B, rfl, hA, hxy⟩
    · rw [insertLetter_none x r rest hle]
      have hjr : r.length ≤ j := by
        by_contra hcon
        push Not at hcon
        have := hk j r[j] le_rfl (by simp [hcon])
        have := hle r[j] (by simp)
        omega
      refine ⟨⟨?_, ?_⟩, rowOk_append hr hle, below_ss_mono rest
        (fun l h => below_append_upper [x] h) hs⟩
      · have : j < u.length := by
          rw [List.getElem?_eq_some_iff] at hja; exact hja.1
        simp; omega
      · intro k c b hc hb'
        rw [List.getElem?_append] at hb'
        split_ifs at hb' with hkr
        · exact hb.2 k c b hc hb'
        · have hk' : k = r.length := by
            rw [List.getElem?_eq_some_iff] at hb'; simp at hb'; omega
          subst hk'
          simp at hb'; subst hb'
          have := sorted_le hu hjr hc hja
          omega
    · rw [insertLetter_some x y A B rest hA hxy]
      have hAj : A.length ≤ j := by
        by_contra hcon
        push Not at hcon
        obtain ⟨hlt, _⟩ : 0 < A.length ∧ True := ⟨by omega, trivial⟩
        have h1 : (A ++ y :: B)[A.length - 1]? = some A[A.length - 1] := by
          rw [List.getElem?_append_left (by omega)]; simp
        have := hk (A.length - 1) _ (by omega) h1
        have := hA A[A.length - 1] (by simp)
        omega
      have hrow' : RowOk (A ++ x :: B) := rowOk_mid hr hA hxy
      refine ⟨below_mid_larger hb ?_, hrow', ?_⟩
      · intro c hc
        have := sorted_le hu hAj hc hja
        omega
      · apply ins_ssu rest y (A ++ x :: B)
        · exact below_ss_mono rest (fun l h => below_mid_smaller h (le_of_lt hxy)) hs
        · exact hrow'.2
        · refine ⟨A.length, x, by simp, hxy, ?_⟩
          intro k b hkA hb'
          cases rest with
          | nil => simp at hb'
          | cons l rest' =>
            simp only [List.headD_cons] at hb'
            obtain ⟨hbl, _, _⟩ := hs
            have hkl : k < l.length := by
              rw [List.getElem?_eq_some_iff] at hb'; exact hb'.1
            have hkr : k < (A ++ y :: B).length := lt_of_lt_of_le hkl hbl.1
            have hc : (A ++ y :: B)[k]? = some (A ++ y :: B)[k] :=
              List.getElem?_eq_getElem hkr
            have h1 := hbl.2 k _ b hc hb'
            have h2 := sorted_le hr.2 hkA (by simp : (A ++ y :: B)[A.length]? = some y) hc
            omega

theorem ins_ss (x : ℕ) : ∀ p : Tableau, SS p → SS (insertLetter x p).1
  | [], _ => by
    show RowOk [x] ∧ SSu [x] []
    exact ⟨⟨by simp, by simp⟩, trivial⟩
  | r :: rest, ⟨hr, hs⟩ => by
    rcases row_cases x r with hle | ⟨A, y, B, rfl, hA, hxy⟩
    · rw [insertLetter_none x r rest hle]
      exact ⟨rowOk_append hr hle, below_ss_mono rest (fun l h => below_append_upper [x] h) hs⟩
    · rw [insertLetter_some x y A B rest hA hxy]
      have hrow' : RowOk (A ++ x :: B) := rowOk_mid hr hA hxy
      refine ⟨hrow', ?_⟩
      apply ins_ssu rest y (A ++ x :: B)
      · exact below_ss_mono rest (fun l h => below_mid_smaller h (le_of_lt hxy)) hs
      · exact hrow'.2
      · refine ⟨A.length, x, by simp, hxy, ?_⟩
        intro k b hkA hb'
        cases rest with
        | nil => simp at hb'
        | cons l rest' =>
          simp only [List.headD_cons] at hb'
          obtain ⟨hbl, _, _⟩ := hs
          have hkl : k < l.length := by
            rw [List.getElem?_eq_some_iff] at hb'; exact hb'.1
          have hkr : k < (A ++ y :: B).length := lt_of_lt_of_le hkl hbl.1
          have hc : (A ++ y :: B)[k]? = some (A ++ y :: B)[k] :=
            List.getElem?_eq_getElem hkr
          have h1 := hbl.2 k _ b hc hb'
          have h2 := sorted_le hr.2 hkA (by simp : (A ++ y :: B)[A.length]? = some y) hc
          omega

end OMA.S_mo_242067
namespace OMA.S_mo_242067

theorem insertRow_content (x : ℕ) : ∀ row : List ℕ,
    ((insertRow x row).1 ++ (insertRow x row).2.toList).Perm (x :: row)
  | [] => by simp [insertRow]
  | y :: rest => by
    by_cases h : x < y
    · simp only [insertRow, h, if_true]
      simp only [Option.toList_some, List.cons_append]
      exact List.Perm.cons x (List.perm_append_singleton y rest)
    · have ih := insertRow_content x rest
      simp only [insertRow, h, if_false]
      simp only [List.cons_append]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y rest)

theorem insertRow_len (x : ℕ) : ∀ row : List ℕ,
    (insertRow x row).1.length = row.length + (if (insertRow x row).2 = none then 1 else 0)
  | [] => by simp [insertRow]
  | y :: rest => by
    by_cases h : x < y
    · simp [insertRow, h]
    · have ih := insertRow_len x rest
      simp only [insertRow, h, if_false, List.length_cons]
      omega

theorem insertLetter_content (x : ℕ) : ∀ p : Tableau,
    (insertLetter x p).1.flatten.Perm (x :: p.flatten)
  | [] => by simp [insertLetter]
  | row :: rest => by
    have hc := insertRow_content x row
    rcases hb : (insertRow x row) with ⟨newRow, _ | y⟩
    · rw [hb] at hc
      simp only [insertLetter, hb, List.flatten_cons]
      simp at hc
      exact (hc.append_right _).trans (by simp)
    · rw [hb] at hc
      have ih := insertLetter_content y rest
      simp only [insertLetter, hb, List.flatten_cons]
      simp at hc
      have h1 : newRow ++ y :: rest.flatten = (newRow ++ [y]) ++ rest.flatten := by simp
      have h2 := hc.append_right rest.flatten
      rw [← h1] at h2
      exact (List.Perm.append_left _ ih).trans (by simpa using h2)

theorem ins_shape (x lab : ℕ) : ∀ (p q : Tableau), p.map List.length = q.map List.length →
    (insertLetter x p).1.map List.length =
      (recordCell lab (insertLetter x p).2 q).map List.length
  | [], [], _ => by simp [insertLetter, recordCell]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | row :: rest, qr :: qrest, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hl := insertRow_len x row
    rcases hb : (insertRow x row) with ⟨newRow, _ | y⟩
    · rw [hb] at hl
      simp only [insertLetter, hb, recordCell, List.map_cons, List.length_append,
        List.length_singleton]
      simp at hl
      rw [hl, h.1, h.2]
    · rw [hb] at hl
      have ih := ins_shape y lab rest qrest h.2
      simp only [insertLetter, hb, recordCell, List.map_cons]
      simp at hl
      rw [hl, h.1, ih]

theorem ins_bound (x : ℕ) : ∀ p : Tableau, (insertLetter x p).2 ≤ p.length
  | [] => by simp [insertLetter]
  | row :: rest => by
    rcases hb : (insertRow x row) with ⟨newRow, _ | y⟩
    · simp [insertLetter, hb]
    · have ih := ins_bound y rest
      simp only [insertLetter, hb, List.length_cons]
      omega

def revRow (y : ℕ) (row : List ℕ) : List ℕ × ℕ :=
  (row.set (row.countP (· < y) - 1) y, row.getD (row.countP (· < y) - 1) 0)

def deleteLetter : Tableau → ℕ → Tableau × ℕ
  | [], _ => ([], 0)
  | row :: rest, 0 => (if row.dropLast = [] then rest else row.dropLast :: rest, row.getLastD 0)
  | row :: rest, i + 1 =>
      ((revRow (deleteLetter rest i).2 row).1 :: (deleteLetter rest i).1,
        (revRow (deleteLetter rest i).2 row).2)

theorem setAt_mid (A B : List ℕ) (x y : ℕ) : (A ++ x :: B).set A.length y = A ++ y :: B := by
  simp

theorem revRow_split (y z : ℕ) (A B : List ℕ) (hA : ∀ a ∈ A, a < y) (hz : z < y)
    (hB : ∀ b ∈ B, y ≤ b) : revRow y (A ++ z :: B) = (A ++ y :: B, z) := by
  have hc : (A ++ z :: B).countP (· < y) = A.length + 1 := by
    rw [List.countP_append, List.countP_cons, List.countP_eq_length.mpr (by simpa using hA),
      List.countP_eq_zero.mpr (by intro b hb; have := hB b hb; simp; omega)]
    simp [hz]
  simp only [revRow, hc, Nat.add_sub_cancel]
  rw [setAt_mid]
  simp [List.getD_eq_getElem?_getD]

theorem del_ins (x : ℕ) : ∀ p : Tableau, (∀ row ∈ p, RowOk row) →
    deleteLetter (insertLetter x p).1 (insertLetter x p).2 = (p, x)
  | [], _ => by simp [insertLetter, deleteLetter]
  | row :: rest, hp => by
    have hr : RowOk row := hp row (by simp)
    rcases row_cases x row with hle | ⟨A, y, B, rfl, hA, hxy⟩
    · rw [insertLetter_none x row rest hle]
      simp only [deleteLetter, List.dropLast_concat, List.getLastD_eq_getLast?,
        List.getLast?_concat, Option.getD_some]
      rw [if_neg hr.1]
    · rw [insertLetter_some x y A B rest hA hxy]
      have ih := del_ins y rest (fun r h => hp r (by simp [h]))
      simp only [deleteLetter, ih]
      have hs := hr.2
      rw [List.pairwise_append, List.pairwise_cons] at hs
      rw [revRow_split y x A B (fun a ha => by have := hA a ha; omega) hxy
        (fun b hb => hs.2.1.1 b hb)]

end OMA.S_mo_242067
namespace OMA.S_mo_242067

def Corner (p : Tableau) (r : ℕ) : Prop :=
  ∃ h, p[r]? = some h ∧ ∀ l, p[r+1]? = some l → l.length < h.length

def Info (p p' : Tableau) (x : ℕ) : Prop :=
  ∃ h, p.head? = some h ∧ ∃ j : ℕ, h[j]? = some x ∧ (p'.headD []).length ≤ h.length ∧
    ∀ k b : ℕ, (p'.headD [])[k]? = some b → (k ≠ j → h[k]? = some b) ∧ (j ≤ k → x < b)

theorem split_lt (x : ℕ) : ∀ u : List ℕ, u.Pairwise (· ≤ ·) → (∃ a ∈ u, a < x) →
    ∃ A z B, u = A ++ z :: B ∧ (∀ a ∈ A, a < x) ∧ z < x ∧ ∀ b ∈ B, x ≤ b
  | [], _, ⟨a, ha, _⟩ => by simp at ha
  | a :: rest, hs, hex => by
    rw [List.pairwise_cons] at hs
    by_cases h : ∃ b ∈ rest, b < x
    · obtain ⟨A, z, B, rfl, hA, hz, hB⟩ := split_lt x rest hs.2 h
      obtain ⟨b, hb, hbx⟩ := h
      refine ⟨a :: A, z, B, rfl, ?_, hz, hB⟩
      intro c hc; simp at hc; rcases hc with rfl | hc
      · have := hs.1 b hb; omega
      · exact hA c hc
    · push Not at h
      refine ⟨[], a, rest, rfl, by simp, ?_, h⟩
      obtain ⟨b, hb, hbx⟩ := hex
      simp at hb; rcases hb with rfl | hb
      · exact hbx
      · have := h b hb; omega

theorem mem_of_mid_right {A B : List ℕ} {x k b : ℕ} (hk : A.length < k)
    (h : (A ++ x :: B)[k]? = some b) : b ∈ B := by
  rw [List.getElem?_append_right (by omega)] at h
  obtain ⟨m, hm⟩ : ∃ m, k - A.length = m + 1 := ⟨k - A.length - 1, by omega⟩
  rw [hm] at h
  simp at h
  exact List.mem_of_getElem? h

theorem ins_del : ∀ (p : Tableau) (r : ℕ), SS p → Corner p r →
    SS (deleteLetter p r).1 ∧ insertLetter (deleteLetter p r).2 (deleteLetter p r).1 = (p, r) ∧
      Info p (deleteLetter p r).1 (deleteLetter p r).2
  | [], r, _, ⟨h, hh, _⟩ => by simp at hh
  | h :: rest, 0, ⟨hr, hs⟩, ⟨h', hh', hc⟩ => by
    simp at hh'; subst hh'
    have hne := hr.1
    rcases List.eq_nil_or_concat' h with hnil | ⟨h0, a, rfl⟩
    · exact absurd hnil hne
    have hsort := hr.2
    rw [List.pairwise_append] at hsort
    have hle : ∀ c ∈ h0, c ≤ a := fun c hc => hsort.2.2 c hc a (by simp)
    by_cases hd : h0 = []
    · subst hd
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons l rest' =>
          have h1 := hc l (by simp)
          obtain ⟨_, hl, _⟩ := hs
          have h2 := List.length_pos_of_ne_nil hl.1
          simp only [List.nil_append, List.length_singleton] at h1
          omega
      subst hrest
      refine ⟨by simp [deleteLetter, SS], by simp [deleteLetter, insertLetter], ?_⟩
      refine ⟨[a], by simp, 0, by simp [deleteLetter], ?_⟩
      simp [deleteLetter]
    · simp only [deleteLetter, List.dropLast_concat, if_neg hd, List.getLastD_eq_getLast?,
        List.getLast?_concat, Option.getD_some]
      refine ⟨⟨⟨hd, hsort.1⟩, ?_⟩, insertLetter_none a h0 rest hle, ?_⟩
      · cases rest with
        | nil => trivial
        | cons l rest' =>
          obtain ⟨hbl, hl, hs'⟩ := hs
          refine ⟨⟨?_, ?_⟩, hl, hs'⟩
          · have := hc l (by simp); simp at this; omega
          · intro k c b hc' hb'
            exact hbl.2 k c b (by rw [List.getElem?_append_left
              (by rw [List.getElem?_eq_some_iff] at hc'; exact hc'.1)]; exact hc') hb'
      · refine ⟨h0 ++ [a], by simp, h0.length, by simp, by simp, ?_⟩
        intro k b hb
        simp only [List.headD_cons] at hb
        have hk : k < h0.length := by rw [List.getElem?_eq_some_iff] at hb; exact hb.1
        refine ⟨fun _ => by rw [List.getElem?_append_left hk]; exact hb, fun h => by omega⟩
  | u :: p0, r + 1, ⟨hu, hs⟩, ⟨h', hh', hc⟩ => by
    rw [ssu_iff] at hs
    obtain ⟨hbel, hss0⟩ := hs
    have hcor : Corner p0 r := ⟨h', by simpa using hh', fun l hl => hc l (by simpa using hl)⟩
    have ih := ins_del p0 r hss0 hcor
    rcases hd : deleteLetter p0 r with ⟨p', x⟩
    rw [hd] at ih
    obtain ⟨hss', hins, h, hh, j, hj, hlen, hk⟩ := ih
    have hbu := hbel h hh
    have hjh : j < h.length := by rw [List.getElem?_eq_some_iff] at hj; exact hj.1
    have hju : j < u.length := lt_of_lt_of_le hjh hbu.1
    have huj : u[j] < x := hbu.2 j u[j] x (by simp [hju]) hj
    obtain ⟨A, z, B, rfl, hA, hz, hB⟩ := split_lt x u hu.2 ⟨u[j], by simp, huj⟩
    have hjA : j ≤ A.length := by
      by_contra hcon
      push Not at hcon
      have := hB _ (mem_of_mid_right hcon (List.getElem?_eq_getElem hju))
      omega
    have hsort := hu.2
    rw [List.pairwise_append, List.pairwise_cons] at hsort
    have hAz : ∀ a ∈ A, a ≤ z := fun a ha => hsort.2.2 a ha z (by simp)
    simp only [deleteLetter, hd]
    rw [revRow_split x z A B hA hz hB]
    refine ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hsort.1, ⟨hB, hsort.2.1.2⟩, ?_⟩
      intro a ha b hb
      simp at hb
      rcases hb with rfl | hb
      · exact le_of_lt (hA a ha)
      · exact hsort.2.2 a ha b (by simp [hb])
    · rw [ssu_iff]
      refine ⟨?_, hss'⟩
      intro l hl
      have hl' : p'.headD [] = l := by
        cases p' with
        | nil => simp at hl
        | cons a b => simp at hl; simp [hl]
      rw [hl'] at hlen hk
      refine ⟨?_, ?_⟩
      · have := hbu.1; simp at this ⊢; omega
      · intro k a b ha hb
        have hkb := hk k b hb
        rw [getElem?_mid A B x z] at ha
        split_ifs at ha with hkA
        · cases ha; exact hkb.2 (by omega)
        · by_cases hkj : k = j
          · subst hkj
            have : a = (A ++ z :: B)[k] := by
              rw [List.getElem?_eq_getElem hju] at ha; cases ha; rfl
            have := hkb.2 le_rfl
            omega
          · exact hbu.2 k a b ha (hkb.1 hkj)
    · rw [insertLetter_some z x A B p' hAz hz, hins]
    · refine ⟨A ++ z :: B, by simp, A.length, by simp, by simp, ?_⟩
      intro k b hb
      simp only [List.headD_cons] at hb
      refine ⟨fun hne => ?_, fun hle => ?_⟩
      · rw [getElem?_mid A B x z, if_neg hne] at hb; exact hb
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · subst heq; simp at hb; omega
        · have := hB b (mem_of_mid_right hlt hb); omega

end OMA.S_mo_242067
namespace OMA.S_mo_242067

def rskS (w : List ℕ) : Tableau × Tableau × ℕ :=
  w.foldl (fun (s : Tableau × Tableau × ℕ) x =>
    ((insertLetter x s.1).1, recordCell (s.2.2 + 1) (insertLetter x s.1).2 s.2.1, s.2.2 + 1))
    ([], [], 0)

theorem rsk_eq_S (w : List ℕ) : rsk w = ((rskS w).1, (rskS w).2.1) := rfl

theorem rskS_snoc (w : List ℕ) (x : ℕ) : rskS (w ++ [x]) =
    ((insertLetter x (rskS w).1).1,
      recordCell ((rskS w).2.2 + 1) (insertLetter x (rskS w).1).2 (rskS w).2.1,
      (rskS w).2.2 + 1) := by
  simp [rskS, List.foldl_append]

theorem rskS_len (w : List ℕ) : (rskS w).2.2 = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih => rw [rskS_snoc]; simp [ih]

theorem rsk_nil : rsk [] = ([], []) := rfl

theorem rsk_snoc (w : List ℕ) (x : ℕ) : rsk (w ++ [x]) =
    ((insertLetter x (rsk w).1).1,
      recordCell (w.length + 1) (insertLetter x (rsk w).1).2 (rsk w).2) := by
  rw [rsk_eq_S, rsk_eq_S, rskS_snoc, rskS_len]

theorem rc_get (L : ℕ) : ∀ (q : Tableau) (r i : ℕ), r ≤ q.length →
    (recordCell L r q)[i]? = if i = r then some ((q[i]?).getD [] ++ [L]) else q[i]?
  | [], r, i, hr => by
    have : r = 0 := by simpa using hr
    subst this
    cases i <;> simp [recordCell]
  | row :: rest, 0, i, _ => by
    cases i <;> simp [recordCell]
  | row :: rest, s + 1, i, hr => by
    cases i with
    | zero => simp [recordCell]
    | succ i =>
      have := rc_get L rest s i (by simpa using hr)
      simp only [recordCell, List.getElem?_cons_succ, this]
      simp

theorem mem_flat_of_get {q : Tableau} {i j a : ℕ} {row : List ℕ} (h1 : q[i]? = some row)
    (h2 : row[j]? = some a) : a ∈ q.flatten :=
  List.mem_flatten.2 ⟨row, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem rc_ss (L : ℕ) (q P : Tableau) (r : ℕ) (hr : r ≤ q.length) (hq : semistandard q)
    (hL : ∀ a ∈ q.flatten, a < L) (hP : semistandard P)
    (hsh : P.map List.length = (recordCell L r q).map List.length) :
    semistandard (recordCell L r q) := by
  have hg := rc_get L q r
  have hshape : ∀ (i : ℕ) (row : List ℕ), (recordCell L r q)[i]? = some row →
      ∃ pr : List ℕ, P[i]? = some pr ∧ pr.length = row.length := by
    intro i row h
    have := congrArg (fun s => s[i]?) hsh
    simp only [List.getElem?_map, h] at this
    rcases hp : P[i]? with _ | pr
    · rw [hp] at this; simp at this
    · rw [hp] at this; simp at this; exact ⟨pr, rfl, this⟩
  refine ⟨?_, ?_⟩
  · intro row hrow
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrow
    rw [hg i hr] at hi
    split_ifs at hi with hir
    · cases hi
      refine ⟨by simp, ?_⟩
      rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · rcases hqi : q[i]? with _ | qr
        · simp
        · simpa using (hq.1 qr (List.mem_of_getElem? hqi)).2
      · intro a ha b hb
        simp at hb; subst hb
        rcases hqi : q[i]? with _ | qr
        · rw [hqi] at ha; simp at ha
        · rw [hqi] at ha
          simp at ha
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
          exact le_of_lt (hL a (mem_flat_of_get hqi hj))
    · exact hq.1 row (List.mem_of_getElem? hi)
  · intro i upper lower hu hl
    refine ⟨?_, ?_⟩
    · obtain ⟨pu, hpu, hpul⟩ := hshape i upper hu
      obtain ⟨pl, hpl, hpll⟩ := hshape (i+1) lower hl
      have := (hP.2 i pu pl hpu hpl).1
      omega
    · intro j a b ha hb
      rw [hg i hr] at hu
      rw [hg (i+1) hr] at hl
      split_ifs at hu hl with h1 h2 h2
      · omega
      · -- upper is the modified row r = i, lower is q row
        cases hu
        have hqr : ∃ qr, q[i]? = some qr := by
          rcases hqi : q[i]? with _ | qr
          · exfalso
            have : i + 1 < q.length := by
              rw [List.getElem?_eq_some_iff] at hl; exact hl.1
            rw [List.getElem?_eq_none_iff] at hqi; omega
          · exact ⟨qr, rfl⟩
        obtain ⟨qr, hqr⟩ := hqr
        rw [hqr] at ha
        simp only [Option.getD_some] at ha
        have hql := hq.2 i qr lower hqr hl
        have hjl : j < lower.length := by
          rw [List.getElem?_eq_some_iff] at hb; exact hb.1
        rw [List.getElem?_append_left (by omega)] at ha
        exact hql.2 j a b ha hb
      · -- lower is modified row r = i+1
        cases hl
        rcases hqi : q[i+1]? with _ | ql
        · rw [hqi] at hb
          simp only [Option.getD_none, List.nil_append] at hb
          have hbL : b = L := List.mem_singleton.1 (List.mem_of_getElem? hb)
          subst hbL
          exact hL a (mem_flat_of_get hu ha)
        · rw [hqi] at hb
          simp only [Option.getD_some] at hb
          rw [List.getElem?_append] at hb
          split_ifs at hb with hjl
          · exact (hq.2 i upper ql hu hqi).2 j a b ha hb
          · rw [List.getElem?_eq_some_iff] at hb
            obtain ⟨h1, h2⟩ := hb
            have hb' : b = L := by
              rw [← h2]; simp
            subst hb'
            exact hL a (mem_flat_of_get hu ha)
      · exact (hq.2 i upper lower hu hl).2 j a b ha hb

theorem rc_flat (L : ℕ) : ∀ (r : ℕ) (q : Tableau), (recordCell L r q).flatten.Perm (q.flatten ++ [L])
  | _, [] => by simp [recordCell]
  | 0, row :: rest => by
    simp only [recordCell, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm)
  | s + 1, row :: rest => by
    simp only [recordCell, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left _ (rc_flat L s rest)

theorem rc_sub (L : ℕ) : ∀ (r : ℕ) (q : Tableau), IsSubtableau q (recordCell L r q)
  | _, [] => by intro i j x h; simp at h
  | 0, row :: rest => by
    intro i j x h
    cases i with
    | zero =>
      simp [recordCell] at h ⊢
      rw [List.getElem?_append_left (by rw [List.getElem?_eq_some_iff] at h; exact h.1)]
      exact h
    | succ i => simpa [recordCell] using h
  | s + 1, row :: rest => by
    intro i j x h
    cases i with
    | zero => simpa [recordCell] using h
    | succ i =>
      have := rc_sub L s rest i j x (by simpa using h)
      simpa [recordCell] using this

theorem rc_len_le (L : ℕ) : ∀ (r : ℕ) (q : Tableau), q.length ≤ (recordCell L r q).length
  | _, [] => by simp [recordCell]
  | 0, row :: rest => by simp [recordCell]
  | s + 1, row :: rest => by have := rc_len_le L s rest; simp [recordCell]; omega

end OMA.S_mo_242067
namespace OMA.S_mo_242067

theorem rowsOk_of_ss {p : Tableau} (h : semistandard p) : ∀ row ∈ p, RowOk row := h.1

theorem range'_snoc (m : ℕ) : List.range' 1 (m + 1) = List.range' 1 m ++ [m + 1] := by
  rw [List.range'_concat]; congr 2; omega

theorem rsk_inv (w : List ℕ) : semistandard (rsk w).1 ∧ semistandard (rsk w).2 ∧
    (rsk w).1.map List.length = (rsk w).2.map List.length ∧ (rsk w).1.flatten.Perm w ∧
    (rsk w).2.flatten.Perm (List.range' 1 w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk_nil, semistandard_nil]
  | append_singleton w x ih =>
    obtain ⟨hP, hQ, hsh, hc, hq⟩ := ih
    rw [rsk_snoc]
    have hlen : (rsk w).1.length = (rsk w).2.length := by
      have := congrArg List.length hsh; simpa using this
    have hP' : semistandard (insertLetter x (rsk w).1).1 :=
      (ss_iff _).2 (ins_ss x _ ((ss_iff _).1 hP))
    have hsh' := ins_shape x (w.length + 1) (rsk w).1 (rsk w).2 hsh
    refine ⟨hP', ?_, hsh', ?_, ?_⟩
    · apply rc_ss _ _ (insertLetter x (rsk w).1).1 _ _ hQ _ hP' hsh'
      · have := ins_bound x (rsk w).1; omega
      · intro a ha
        have := List.mem_range'.1 (hq.subset ha)
        omega
    · exact (insertLetter_content x _).trans
        ((List.Perm.cons x hc).trans (List.perm_append_singleton x w).symm)
    · refine (rc_flat _ _ _).trans ?_
      rw [List.length_append, List.length_singleton, range'_snoc]
      exact hq.append_right _

theorem rsk_maps (n : ℕ) : Set.MapsTo rsk (words n) (tableauPairs n) := by
  intro w hw
  obtain ⟨hP, hQ, hsh, hc, hq⟩ := rsk_inv w
  refine ⟨hP, hQ, hsh, fun a ha => hw a (hc.subset ha), ?_⟩
  rw [hq.length_eq, List.length_range']
  exact hq

theorem rsk_chain (w : List ℕ) (i : ℕ) : IsSubtableau (rsk w).2 (rsk (w ++ [i])).2 := by
  rw [rsk_snoc]; exact rc_sub _ _ _

theorem rc_inj (L : ℕ) : ∀ (A B : Tableau) (r r' : ℕ), r ≤ A.length → r' ≤ B.length →
    (∀ row ∈ A, row ≠ []) → (∀ row ∈ B, row ≠ []) → L ∉ A.flatten → L ∉ B.flatten →
    recordCell L r A = recordCell L r' B → r = r' ∧ A = B
  | [], [], r, r', hr, hr', _, _, _, _, _ => by
    simp only [List.length_nil, Nat.le_zero] at hr hr'; simp [hr, hr']
  | [], b :: bs, r, r', hr, hr', _, hB, _, hLB, h => by
    simp at hr; subst hr
    cases r' with
    | zero =>
      simp [recordCell] at h
      exact absurd h.1 (hB b (by simp))
    | succ s =>
      simp [recordCell] at h
      exact absurd (by simp [← h.1]) hLB
  | a :: as, [], r, r', hr, hr', hA, _, hLA, _, h => by
    simp at hr'; subst hr'
    cases r with
    | zero =>
      simp [recordCell] at h
      exact absurd h.1 (hA a (by simp))
    | succ s =>
      simp [recordCell] at h
      exact absurd (by simp [h.1]) hLA
  | a :: as, b :: bs, r, r', hr, hr', hA, hB, hLA, hLB, h => by
    cases r with
    | zero =>
      cases r' with
      | zero =>
        simp [recordCell] at h
        exact ⟨rfl, by rw [h.1, h.2]⟩
      | succ s =>
        simp [recordCell] at h
        exact absurd (by simp [← h.1]) hLB
    | succ s =>
      cases r' with
      | zero =>
        simp [recordCell] at h
        exact absurd (by simp [h.1]) hLA
      | succ s' =>
        simp only [recordCell, List.cons.injEq] at h
        have := rc_inj L as bs s s' (by simpa using hr) (by simpa using hr')
          (fun row hrow => hA row (by simp [hrow])) (fun row hrow => hB row (by simp [hrow]))
          (fun hh => hLA (by simp at hh ⊢; tauto)) (fun hh => hLB (by simp at hh ⊢; tauto)) h.2
        exact ⟨by rw [this.1], by rw [h.1, this.2]⟩

theorem rsk_len_eq {w w' : List ℕ} (h : rsk w = rsk w') : w.length = w'.length := by
  have h1 := (rsk_inv w).2.2.2.2
  have h2 := (rsk_inv w').2.2.2.2
  rw [h] at h1
  have := h1.symm.trans h2
  simpa using this.length_eq

theorem rsk_inj_aux : ∀ (m : ℕ) (w w' : List ℕ), w.length = m → rsk w = rsk w' → w = w'
  | 0, w, w', hm, h => by
    have := rsk_len_eq h
    rw [List.length_eq_zero_iff.1 hm, List.length_eq_zero_iff.1 (by omega : w'.length = 0)]
  | m + 1, w, w', hm, h => by
    have hm' := rsk_len_eq h
    rcases List.eq_nil_or_concat' w with rfl | ⟨v, x, rfl⟩
    · simp at hm
    rcases List.eq_nil_or_concat' w' with rfl | ⟨v', x', rfl⟩
    · simp at hm'
    simp at hm hm'
    rw [rsk_snoc, rsk_snoc] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hP, hQ, hsh, _, hq⟩ := rsk_inv v
    obtain ⟨hP', hQ', hsh', _, hq'⟩ := rsk_inv v'
    have hl1 : (rsk v).1.length = (rsk v).2.length := by
      have := congrArg List.length hsh; simpa using this
    have hl2 : (rsk v').1.length = (rsk v').2.length := by
      have := congrArg List.length hsh'; simpa using this
    have hb1 := ins_bound x (rsk v).1
    have hb2 := ins_bound x' (rsk v').1
    rw [show v'.length = v.length by omega] at h2
    have hri := rc_inj (v.length + 1) _ _ _ _ (by omega) (by omega)
      (fun row h => (hQ.1 row h).1) (fun row h => (hQ'.1 row h).1)
      (fun h => by have := List.mem_range'.1 (hq.subset h); omega)
      (fun h => by have := List.mem_range'.1 (hq'.subset h); rw [← hm', hm] at this; omega) h2
    have hins : insertLetter x (rsk v).1 = insertLetter x' (rsk v').1 := Prod.ext h1 hri.1
    have d1 := del_ins x (rsk v).1 (rowsOk_of_ss hP)
    have d2 := del_ins x' (rsk v').1 (rowsOk_of_ss hP')
    rw [hins, d2] at d1
    simp only [Prod.mk.injEq] at d1
    have hv : rsk v = rsk v' := Prod.ext d1.1.symm hri.2
    rw [rsk_inj_aux m v v' hm hv, d1.2]

theorem rsk_inj (w w' : List ℕ) (h : rsk w = rsk w') : w = w' :=
  rsk_inj_aux w.length w w' rfl h

end OMA.S_mo_242067
namespace OMA.S_mo_242067

theorem below_prefix {u l : List ℕ} (s : List ℕ) (h : Below u (l ++ s)) : Below u l := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp at h1; omega, ?_⟩
  intro j a b ha hb
  exact h2 j a b ha (by
    rw [List.getElem?_append_left (by rw [List.getElem?_eq_some_iff] at hb; exact hb.1)]
    exact hb)

theorem find_max (L : ℕ) : ∀ Q : Tableau, SS Q → Q.flatten.Nodup → (∀ a ∈ Q.flatten, a ≤ L) →
    L ∈ Q.flatten → ∃ r Q', r ≤ Q'.length ∧ Q = recordCell L r Q' ∧ Corner Q r ∧ SS Q'
  | [], _, _, _, hL => by simp at hL
  | row :: rest, ⟨hr, hs⟩, hnd, hle, hL => by
    simp only [List.flatten_cons, List.nodup_append] at hnd
    by_cases hLr : L ∈ row
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem hLr
      have hB : B = [] := by
        cases B with
        | nil => rfl
        | cons b B' =>
          exfalso
          have hs2 := hr.2
          rw [List.pairwise_append, List.pairwise_cons] at hs2
          have h1 : L ≤ b := hs2.2.1.1 b (by simp)
          have h2 : b ≤ L := hle b (by simp)
          have hbL : b = L := by omega
          subst hbL
          have := hnd.1
          rw [List.nodup_append, List.nodup_cons] at this
          exact this.2.1.1 (by simp)
      subst hB
      have hsA : A.Pairwise (· ≤ ·) := (List.pairwise_append.1 hr.2).1
      have hcor2 : ∀ l, rest[0]? = some l → l.length < (A ++ [L]).length := by
        intro l hl
        cases rest with
        | nil => simp at hl
        | cons l' rest' =>
          simp at hl; subst hl
          obtain ⟨hbl, _, _⟩ := hs
          by_contra hcon
          push Not at hcon
          have hlA : A.length < l'.length := by simp at hcon; omega
          have := hbl.2 A.length L l'[A.length] (by simp) (by simp [hlA])
          have := hle l'[A.length] (List.mem_flatten.2 ⟨l', by simp, by simp⟩)
          omega
      have hcorner : Corner ((A ++ [L]) :: rest) 0 :=
        ⟨A ++ [L], rfl, fun l hl => hcor2 l (by simpa using hl)⟩
      by_cases hA : A = []
      · subst hA
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons l rest' =>
            have h1 := hcor2 l (by simp)
            obtain ⟨_, hl, _⟩ := hs
            have h2 := List.length_pos_of_ne_nil hl.1
            simp only [List.nil_append, List.length_singleton] at h1
            omega
        subst hrest
        exact ⟨0, [], le_rfl, rfl, hcorner, trivial⟩
      · refine ⟨0, A :: rest, by simp, rfl, hcorner, ⟨hA, hsA⟩, ?_⟩
        cases rest with
        | nil => trivial
        | cons l rest' =>
          obtain ⟨hbl, hl, hs'⟩ := hs
          refine ⟨⟨?_, ?_⟩, hl, hs'⟩
          · have := hcor2 l (by simp)
            simp at this; omega
          · intro k c b hc' hb'
            exact hbl.2 k c b (by rw [List.getElem?_append_left
              (by rw [List.getElem?_eq_some_iff] at hc'; exact hc'.1)]; exact hc') hb'
    · have hLrest : L ∈ rest.flatten := by
        simp only [List.flatten_cons, List.mem_append] at hL; tauto
      rw [ssu_iff] at hs
      obtain ⟨hhead, hss⟩ := hs
      obtain ⟨r', Q'', hr', hrest, hc, hss''⟩ := find_max L rest hss hnd.2.1
        (fun a ha => hle a (by simp only [List.flatten_cons, List.mem_append]; right; exact ha))
        hLrest
      refine ⟨r' + 1, row :: Q'', by simp; omega, by rw [hrest]; rfl, ?_, hr, ?_⟩
      · obtain ⟨h, hh, hc'⟩ := hc
        exact ⟨h, by simpa using hh, fun l hl => hc' l (by simpa using hl)⟩
      · rw [ssu_iff]
        refine ⟨?_, hss''⟩
        intro h' hh'
        have hg := rc_get L Q'' r' 0 hr'
        rw [← hrest] at hg
        have hh0 : Q''[0]? = some h' := by rw [← List.head?_eq_getElem?]; exact hh'
        rw [hh0] at hg
        split_ifs at hg with h0
        · have := hhead _ (by rw [List.head?_eq_getElem?]; exact hg)
          exact below_prefix [L] (by simpa using this)
        · exact hhead _ (by rw [List.head?_eq_getElem?]; exact hg)

theorem rc_shape_inj (L : ℕ) : ∀ (A B : Tableau) (r : ℕ), r ≤ A.length → r ≤ B.length →
    (∀ row ∈ A, row ≠ []) → (∀ row ∈ B, row ≠ []) →
    (recordCell L r A).map List.length = (recordCell L r B).map List.length →
    A.map List.length = B.map List.length
  | [], [], _, _, _, _, _, _ => rfl
  | [], b :: bs, r, hr, _, _, hB, h => by
    simp at hr; subst hr
    simp [recordCell] at h
    exact absurd h.1 (hB b (by simp))
  | a :: as, [], r, _, hr, hA, _, h => by
    simp at hr; subst hr
    simp [recordCell] at h
    exact absurd h.1 (hA a (by simp))
  | a :: as, b :: bs, 0, _, _, _, _, h => by
    simp [recordCell] at h
    simp [h.1, h.2]
  | a :: as, b :: bs, s + 1, hr, hr', hA, hB, h => by
    simp only [recordCell, List.map_cons, List.cons.injEq] at h
    have := rc_shape_inj L as bs s (by simpa using hr) (by simpa using hr')
      (fun row hrow => hA row (by simp [hrow])) (fun row hrow => hB row (by simp [hrow])) h.2
    simp [h.1, this]

theorem rsk_surj_aux (n : ℕ) : ∀ (m : ℕ) (P Q : Tableau), Q.flatten.length = m →
    (P, Q) ∈ tableauPairs n → ∃ w ∈ words n, rsk w = (P, Q)
  | 0, P, Q, hm, ⟨hP, hQ, hsh, _, _⟩ => by
    have hQ0 : Q = [] := by
      cases Q with
      | nil => rfl
      | cons q qs =>
        have := (hQ.1 q (by simp)).1
        simp at hm; exact absurd hm.1 this
    subst hQ0
    have hP0 : P = [] := by simpa using hsh
    subst hP0
    exact ⟨[], by intro x hx; simp at hx, rfl⟩
  | m + 1, P, Q, hm, ⟨hP, hQ, hsh, hw, hq⟩ => by
    rw [hm] at hq
    have hnd : Q.flatten.Nodup := hq.nodup_iff.2 List.nodup_range'
    obtain ⟨r, Q', hr, rfl, hcQ, hss'⟩ := find_max (m + 1) Q ((ss_iff Q).1 hQ) hnd
      (fun a ha => by have := List.mem_range'.1 (hq.subset ha); omega)
      (hq.symm.subset (by simp))
    rw [range'_snoc] at hq
    have hcP : Corner P r := by
      obtain ⟨h, hh, hc⟩ := hcQ
      have e1 := congrArg (fun s => s[r]?) hsh
      have e2 := congrArg (fun s => s[r+1]?) hsh
      simp only [List.getElem?_map, hh] at e1 e2
      rcases hpr : P[r]? with _ | pr
      · rw [hpr] at e1; simp at e1
      · rw [hpr] at e1
        refine ⟨pr, hpr, fun l hl => ?_⟩
        rw [hl] at e2
        simp at e1
        rcases hq1 : (recordCell (m + 1) r Q')[r + 1]? with _ | l'
        · rw [hq1] at e2; simp at e2
        · rw [hq1] at e2; simp at e2
          have := hc l' hq1
          omega
    obtain ⟨hssP', hins, _⟩ := ins_del P r ((ss_iff P).1 hP) hcP
    set P' := (deleteLetter P r).1
    set x := (deleteLetter P r).2
    have hP' : semistandard P' := (ss_iff _).2 hssP'
    have hQ' : semistandard Q' := (ss_iff _).2 hss'
    have hshP := ins_shape x (m + 1) P' P' rfl
    rw [hins] at hshP
    have hshape : P'.map List.length = Q'.map List.length := by
      apply rc_shape_inj (m + 1) P' Q' r _ hr (fun row h => (hP'.1 row h).1)
        (fun row h => (hQ'.1 row h).1)
      · rw [← hshP, hsh]
      · have := ins_bound x P'; rw [hins] at this; exact this
    have hqf : Q'.flatten.Perm (List.range' 1 m) :=
      (List.perm_append_right_iff _).1 ((rc_flat (m + 1) r Q').symm.trans hq)
    have hcont := insertLetter_content x P'
    rw [hins] at hcont
    have hP'w : P'.flatten ∈ words n := fun a ha => hw a (hcont.symm.subset (by simp [ha]))
    have hxw : 1 ≤ x ∧ x ≤ n := hw x (hcont.symm.subset (by simp))
    obtain ⟨w', hw', hrw⟩ := rsk_surj_aux n m P' Q' (by simpa using hqf.length_eq)
      ⟨hP', hQ', hshape, hP'w, by rw [hqf.length_eq]; simpa using hqf⟩
    have hlw : w'.length = m := by
      have := (rsk_inv w').2.2.2.2
      rw [hrw] at this
      have := this.length_eq.symm.trans hqf.length_eq
      simpa using this
    refine ⟨w' ++ [x], ?_, ?_⟩
    · intro a ha
      simp at ha
      rcases ha with ha | rfl
      · exact hw' a ha
      · exact hxw
    · rw [rsk_snoc, hrw, hlw]
      simp only [hins]

theorem rsk_bij (n : ℕ) : Set.BijOn rsk (words n) (tableauPairs n) := by
  refine ⟨rsk_maps n, fun w _ w' _ h => rsk_inj w w' h, ?_⟩
  intro pq hpq
  obtain ⟨w, hw, h⟩ := rsk_surj_aux n pq.2.flatten.length pq.1 pq.2 rfl hpq
  exact ⟨w, hw, h⟩

end OMA.S_mo_242067
namespace OMA.S_mo_242067

theorem sub_trans {a b c : Tableau} (h1 : IsSubtableau a b) (h2 : IsSubtableau b c) :
    IsSubtableau a c := fun i j x h => h2 i j x (h1 i j x h)

theorem f_chain {n : ℕ} {Y : List ℕ → Prop} {f : Correspondence} (hf : SatisfiesConditions n Y f)
    (w : List ℕ) (hw : w ∈ words n) : ∀ u : List ℕ, u ∈ words n →
    IsSubtableau (f w).2 (f (w ++ u)).2 := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _; rw [List.append_nil]; exact fun i j x h => h
  | append_singleton u i ih =>
    intro hu
    have hu' : u ∈ words n := fun a ha => hu a (by simp [ha])
    have hi := hu i (by simp)
    have hwu : w ++ u ∈ words n := by
      intro a ha; simp at ha; rcases ha with ha | ha
      · exact hw a ha
      · exact hu' a ha
    have := hf.2.2.1 (w ++ u) hwu i hi.1 hi.2
    rw [← List.append_assoc]
    exact sub_trans (ih hu') this

theorem rsk_chain' (w : List ℕ) : ∀ u : List ℕ, IsSubtableau (rsk w).2 (rsk (w ++ u)).2 := by
  intro u
  induction u using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact fun i j x h => h
  | append_singleton u i ih =>
    rw [← List.append_assoc]
    exact sub_trans ih (rsk_chain _ _)

theorem nodup_get_inj {l : List ℕ} (hnd : l.Nodup) {i j x : ℕ} (h1 : l[i]? = some x)
    (h2 : l[j]? = some x) : i = j := by
  rw [List.getElem?_eq_some_iff] at h1 h2
  obtain ⟨hi, h1⟩ := h1
  obtain ⟨hj, h2⟩ := h2
  exact (hnd.getElem_inj_iff).1 (h1.trans h2.symm)

theorem pos_uniq : ∀ (R : Tableau), R.flatten.Nodup → ∀ (i j i' j' x : ℕ),
    ((R[i]?).bind (fun row => row[j]?)) = some x →
    ((R[i']?).bind (fun row => row[j']?)) = some x → i = i' ∧ j = j'
  | [], _, i, j, _, _, _, h, _ => by simp at h
  | row :: rest, hnd, i, j, i', j', x, h1, h2 => by
    simp only [List.flatten_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases i' with
      | zero =>
        simp at h1 h2
        exact ⟨rfl, nodup_get_inj hnd.1 h1 h2⟩
      | succ i' =>
        exfalso
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.bind_eq_some_iff] at h1 h2
        obtain ⟨r2, hr2, hx2⟩ := h2
        exact hnd.2.2 x (List.mem_of_getElem? h1) x
          (List.mem_flatten.2 ⟨r2, List.mem_of_getElem? hr2, List.mem_of_getElem? hx2⟩) rfl
    | succ i =>
      cases i' with
      | zero =>
        exfalso
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.bind_eq_some_iff] at h1 h2
        obtain ⟨r1, hr1, hx1⟩ := h1
        exact hnd.2.2 x (List.mem_of_getElem? h2) x
          (List.mem_flatten.2 ⟨r1, List.mem_of_getElem? hr1, List.mem_of_getElem? hx1⟩) rfl
      | succ i' =>
        have := pos_uniq rest hnd.2.1 i j i' j' x (by simpa using h1) (by simpa using h2)
        exact ⟨by rw [this.1], this.2⟩

theorem mem_flat_iff_pos (a : Tableau) (x : ℕ) :
    x ∈ a.flatten ↔ ∃ i j : ℕ, ((a[i]?).bind (fun row => row[j]?)) = some x := by
  constructor
  · intro h
    obtain ⟨row, hrow, hx⟩ := List.mem_flatten.1 h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrow
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact ⟨i, j, by simp [hi, hj]⟩
  · rintro ⟨i, j, h⟩
    rcases hi : a[i]? with _ | row
    · rw [hi] at h; simp at h
    · rw [hi] at h; simp at h
      exact mem_flat_of_get hi h

theorem sub_of_common {a b R : Tableau} (ha : IsSubtableau a R) (hb : IsSubtableau b R)
    (hnd : R.flatten.Nodup) (hp : ∀ x ∈ a.flatten, x ∈ b.flatten) : IsSubtableau a b := by
  intro i j x h
  obtain ⟨i', j', h'⟩ := (mem_flat_iff_pos b x).1 (hp x ((mem_flat_iff_pos a x).2 ⟨i, j, h⟩))
  obtain ⟨rfl, rfl⟩ := pos_uniq R hnd i j i' j' x (ha i j x h) (hb i' j' x h')
  exact h'

theorem sub_antisymm {a b : Tableau} (h1 : IsSubtableau a b) (h2 : IsSubtableau b a)
    (ha : ∀ row ∈ a, row ≠ []) (hb : ∀ row ∈ b, row ≠ []) : a = b := by
  have key : ∀ (a b : Tableau), IsSubtableau a b → (∀ row ∈ a, row ≠ []) →
      ∀ (i : ℕ) (ra : List ℕ), a[i]? = some ra → ∃ rb : List ℕ, b[i]? = some rb := by
    intro a b h ha i ra hra
    have hne := ha ra (List.mem_of_getElem? hra)
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := h i 0 x (by simp [hra])
    rcases hb' : b[i]? with _ | rb
    · rw [hb'] at this; simp at this
    · exact ⟨rb, rfl⟩
  apply List.ext_getElem?
  intro i
  rcases hai : a[i]? with _ | ra
  · rcases hbi : b[i]? with _ | rb
    · rfl
    · obtain ⟨_, h⟩ := key b a h2 hb i rb hbi
      rw [hai] at h; cases h
  · obtain ⟨rb, hrb⟩ := key a b h1 ha i ra hai
    rw [hrb]
    congr 1
    apply List.ext_getElem?
    intro j
    rcases hj : ra[j]? with _ | x
    · rcases hj' : rb[j]? with _ | y
      · rfl
      · have := h2 i j y (by simp [hrb, hj'])
        rw [hai] at this; simp [hj] at this
    · have := h1 i j x (by simp [hai, hj])
      rw [hrb] at this; simp at this; rw [this]

def stair (c N : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => List.replicate (c * (N - (k + 1))) (k + 1) ++ stair c N k

theorem stair_count (c N : ℕ) : ∀ k j : ℕ, (stair c N k).count j =
    if 1 ≤ j ∧ j ≤ k then c * (N - j) else 0
  | 0, j => by simp [stair]; omega
  | k + 1, j => by
    rw [stair, List.count_append, stair_count c N k j, List.count_replicate]
    by_cases h : j = k + 1
    · subst h; simp
    · have : (k + 1 == j) = false := by simp; omega
      rw [this]
      by_cases h2 : 1 ≤ j ∧ j ≤ k
      · rw [if_pos h2, if_pos (show 1 ≤ j ∧ j ≤ k + 1 by omega)]; simp
      · rw [if_neg h2, if_neg (show ¬(1 ≤ j ∧ j ≤ k + 1) by omega)]; simp

theorem stair_mem (c N : ℕ) : ∀ k x : ℕ, x ∈ stair c N k → 1 ≤ x ∧ x ≤ k
  | 0, x, h => by simp [stair] at h
  | k + 1, x, h => by
    rw [stair, List.mem_append] at h
    rcases h with h | h
    · have := List.eq_of_mem_replicate h; omega
    · have := stair_mem c N k x h; omega

theorem yam_append {x y : List ℕ} (hy : rightYamanouchi y)
    (h : ∀ i, 1 ≤ i → x.count (i + 1) + y.count (i + 1) ≤ y.count i) :
    rightYamanouchi (x ++ y) := by
  intro initial suffix hxy i hi
  rcases List.append_eq_append_iff.1 hxy with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · exact hy as suffix h2 i hi
  · subst h2
    have hsub : bs.Sublist x := by rw [h1]; exact List.sublist_append_right _ _
    have := hsub.count_le (i + 1)
    have := h i hi
    rw [List.count_append, List.count_append]
    omega

theorem stair_yam (c N : ℕ) : ∀ k, k ≤ N → rightYamanouchi (stair c N k)
  | 0, _ => by
    intro initial suffix h i _
    have : suffix = [] := by
      have := congrArg List.length h; simp [stair] at this; exact List.length_eq_zero_iff.1 (by omega)
    subst this; simp
  | k + 1, hk => by
    rw [stair]
    apply yam_append (stair_yam c N k (by omega))
    intro i hi
    rw [stair_count, stair_count, List.count_replicate]
    by_cases h : i = k
    · subst h
      simp only [BEq.rfl, if_true, show ¬(1 ≤ i + 1 ∧ i + 1 ≤ i) by omega, if_false,
        Nat.add_zero, show 1 ≤ i ∧ i ≤ i by omega]
      have : N - i = (N - (i + 1)) + 1 := by omega
      rw [this, Nat.mul_succ]; simp
    · have : (k + 1 == i + 1) = false := by simp; omega
      rw [this]
      simp only [Bool.false_eq_true, if_false, Nat.zero_add]
      by_cases h2 : i + 1 ≤ k
      · rw [if_pos (show 1 ≤ i + 1 ∧ i + 1 ≤ k by omega), if_pos (show 1 ≤ i ∧ i ≤ k by omega)]
        exact Nat.mul_le_mul_left _ (by omega)
      · rw [if_neg (show ¬(1 ≤ i + 1 ∧ i + 1 ≤ k) by omega)]; omega

theorem yam_ext (n : ℕ) (w : List ℕ) (hw : w ∈ words n) :
    rightYamanouchi (w ++ stair w.length n n) := by
  apply yam_append (stair_yam _ _ n le_rfl)
  intro i hi
  rw [stair_count, stair_count]
  by_cases h : i + 1 ≤ n
  · rw [if_pos (show 1 ≤ i + 1 ∧ i + 1 ≤ n by omega), if_pos (show 1 ≤ i ∧ i ≤ n by omega)]
    have h1 := List.count_le_length (a := i + 1) (l := w)
    have : n - i = (n - (i + 1)) + 1 := by omega
    rw [this, Nat.mul_succ]; omega
  · rw [if_neg (show ¬(1 ≤ i + 1 ∧ i + 1 ≤ n) by omega)]
    have : w.count (i + 1) = 0 := by
      rw [List.count_eq_zero]; intro hm; have := hw _ hm; omega
    omega

theorem flat_len_of_shape {p q : Tableau} (h : p.map List.length = q.map List.length) :
    p.flatten.length = q.flatten.length := by
  rw [List.length_flatten, List.length_flatten, h]

theorem part1 (n : ℕ) (f : Correspondence) (hf : SatisfiesConditions n rightYamanouchi f)
    (w : List ℕ) (hw : w ∈ words n) : (f w).2 = (rsk w).2 := by
  set u := stair w.length n n
  have hu : u ∈ words n := fun x hx => by have := stair_mem _ _ n x hx; omega
  have hwu : w ++ u ∈ words n := by
    intro a ha; simp at ha; rcases ha with ha | ha
    · exact hw a ha
    · exact hu a ha
  have hfe := hf.2.2.2 (w ++ u) hwu (yam_ext n w hw)
  have h1 := f_chain hf w hw u hu
  rw [hfe] at h1
  have h2 := rsk_chain' w u
  have hR := (rsk_inv (w ++ u)).2.2.2.2
  have hnd : (rsk (w ++ u)).2.flatten.Nodup := hR.nodup_iff.2 List.nodup_range'
  obtain ⟨hP, hQ, hsh, _, hq⟩ := hf.1.1 hw
  have hc := hf.2.1 w hw
  obtain ⟨_, hQr, _, _, hqr⟩ := rsk_inv w
  have hlen : (f w).2.flatten.length = w.length := by
    rw [← flat_len_of_shape hsh, hc.length_eq]
  rw [hlen] at hq
  have hp1 : ∀ x ∈ (f w).2.flatten, x ∈ (rsk w).2.flatten :=
    fun x hx => hqr.symm.subset (hq.subset hx)
  have hp2 : ∀ x ∈ (rsk w).2.flatten, x ∈ (f w).2.flatten :=
    fun x hx => hq.symm.subset (hqr.subset hx)
  exact sub_antisymm (sub_of_common h1 h2 hnd hp1) (sub_of_common h2 h1 hnd hp2)
    (fun row h => (hQ.1 row h).1) (fun row h => (hQr.1 row h).1)

end OMA.S_mo_242067
namespace OMA.S_mo_242067

theorem comp_sat (n : ℕ) (Y : List ℕ → Prop) (σ : List ℕ → List ℕ)
    (hw : ∀ w ∈ words n, σ w ∈ words n) (hinv : ∀ w, σ (σ w) = w)
    (hp : ∀ w ∈ words n, (σ w).Perm w)
    (hc : ∀ w ∈ words n, ∀ i, 1 ≤ i → i ≤ n →
      IsSubtableau (rsk (σ w)).2 (rsk (σ (w ++ [i]))).2)
    (hy : ∀ w ∈ words n, Y w → σ w = w) :
    SatisfiesConditions n Y (fun w => rsk (σ w)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hc, ?_⟩
  · intro w h; exact rsk_maps n (hw w h)
  · intro w _ w' _ e
    have := rsk_inj _ _ e
    rw [← hinv w, this, hinv]
  · intro pq hpq
    obtain ⟨v, hv, e⟩ := (rsk_bij n).2.2 hpq
    exact ⟨σ v, hw v hv, by simp only; rw [hinv]; exact e⟩
  · intro w h; exact (rsk_inv (σ w)).2.2.2.1.trans (hp w h)
  · intro w h hY; simp only; rw [hy w h hY]

theorem perm_sorted_eq {a b : List ℕ} (h : a.Perm b) (ha : a.Pairwise (· ≤ ·))
    (hb : b.Pairwise (· ≤ ·)) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) ha hb h

theorem struct2 (p : Tableau) (hp : semistandard p) (hb : ∀ a ∈ p.flatten, 1 ≤ a ∧ a ≤ 2) :
    p = [] ∨ (∃ r0, p = [r0]) ∨ (∃ r0 r1, p = [r0, r1] ∧ ∀ b ∈ r1, b = 2) := by
  rcases p with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
  · left; rfl
  · right; left; exact ⟨r0, rfl⟩
  · right; right
    have h01 := hp.2 0 r0 r1 rfl rfl
    have hr1 : ∀ b ∈ r1, b = 2 := by
      intro b hbm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hbm
      have hjl : j < r1.length := by rw [List.getElem?_eq_some_iff] at hj; exact hj.1
      have hj0 : r0[j]? = some r0[j] := List.getElem?_eq_getElem (by omega)
      have := h01.2 j _ b hj0 hj
      have := hb r0[j] (List.mem_flatten.2 ⟨r0, by simp, by simp⟩)
      have := hb b (List.mem_flatten.2 ⟨r1, by simp, hbm⟩)
      omega
    refine ⟨r0, r1, ?_, hr1⟩
    cases rest with
    | nil => rfl
    | cons r2 rest' =>
      exfalso
      have h12 := hp.2 1 r1 r2 rfl rfl
      have hne := (hp.1 r2 (by simp)).1
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hl : 0 < r1.length := by have := h12.1; simp at this; omega
      have := h12.2 0 r1[0] c (by simp [hl]) (by simp)
      have := hr1 r1[0] (by simp)
      have := hb c (List.mem_flatten.2 ⟨c :: cs, by simp, by simp⟩)
      omega

theorem uniq12 (p p' : Tableau) (hp : semistandard p) (hp' : semistandard p')
    (hsh : p.map List.length = p'.map List.length) (hperm : p.flatten.Perm p'.flatten)
    (hb : ∀ a ∈ p.flatten, 1 ≤ a ∧ a ≤ 2) : p = p' := by
  have hb' : ∀ a ∈ p'.flatten, 1 ≤ a ∧ a ≤ 2 := fun a ha => hb a (hperm.symm.subset ha)
  have hs : ∀ (r : List ℕ), r ∈ p → r.Pairwise (· ≤ ·) := fun r h => (hp.1 r h).2
  have hs' : ∀ (r : List ℕ), r ∈ p' → r.Pairwise (· ≤ ·) := fun r h => (hp'.1 r h).2
  rcases struct2 p hp hb with rfl | ⟨r0, rfl⟩ | ⟨r0, r1, rfl, h1⟩ <;>
  rcases struct2 p' hp' hb' with rfl | ⟨r0', rfl⟩ | ⟨r0', r1', rfl, h1'⟩ <;>
  simp at hsh
  · rfl
  · simp at hperm
    rw [perm_sorted_eq hperm (hs r0 (by simp)) (hs' r0' (by simp))]
  · have e1 : r1 = r1' := by
      rw [List.eq_replicate_iff.2 ⟨rfl, h1⟩, List.eq_replicate_iff.2 ⟨rfl, h1'⟩, hsh.2]
    subst e1
    simp at hperm
    have := (List.perm_append_right_iff r1).1 hperm
    rw [perm_sorted_eq this (hs r0 (by simp)) (hs' r0' (by simp))]

theorem qforced (n : ℕ) (P Q : Tableau) (h : (P, Q) ∈ tableauPairs n) (hn : n ≤ 1) :
    Q = if Q.flatten.length = 0 then [] else [List.range' 1 Q.flatten.length] := by
  obtain ⟨hP, hQ, hsh, hw, hq⟩ := h
  have hPl : P.length ≤ 1 := by
    rcases P with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
    · simp
    · simp
    · exfalso
      have h01 := hP.2 0 r0 r1 rfl rfl
      have hne := (hP.1 r1 (by simp)).1
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hl : 0 < r0.length := by have := h01.1; simp at this; omega
      have := h01.2 0 r0[0] c (by simp [hl]) (by simp)
      have := hw r0[0] (List.mem_flatten.2 ⟨r0, by simp, by simp⟩)
      have := hw c (List.mem_flatten.2 ⟨c :: cs, by simp, by simp⟩)
      omega
  have hQl : Q.length ≤ 1 := by
    have := congrArg List.length hsh; simp at this; omega
  rcases Q with _ | ⟨q0, _ | ⟨q1, rest⟩⟩
  · simp
  · have hne := (hQ.1 q0 (by simp)).1
    have hlen : q0.length ≠ 0 := by simpa using hne
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hq ⊢
    rw [if_neg hlen]
    congr 1
    exact perm_sorted_eq hq (hQ.1 q0 (by simp)).2
      List.pairwise_le_range'
  · simp at hQl

end OMA.S_mo_242067
namespace OMA.S_mo_242067

def swapA (w : List ℕ) : List ℕ :=
  if w = [1, 3, 2] then [2, 3, 1] else if w = [2, 3, 1] then [1, 3, 2] else w

theorem swapA_inv (w : List ℕ) : swapA (swapA w) = w := by
  unfold swapA
  split_ifs <;> simp_all

theorem swapA_Q (w : List ℕ) : (rsk (swapA w)).2 = (rsk w).2 := by
  unfold swapA
  split_ifs with h1 h2
  · subst h1; decide
  · subst h2; decide
  · rfl

theorem not_ry_132 : ¬ rightYamanouchi [1, 3, 2] := by
  intro h
  have := h [1, 3] [2] rfl 1 le_rfl
  simp at this

theorem not_ry_231 : ¬ rightYamanouchi [2, 3, 1] := by
  intro h
  have := h [2] [3, 1] rfl 2 (by norm_num)
  simp at this

theorem part2_neg (n : ℕ) (hn : 3 ≤ n) :
    ¬ (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
      ∀ w ∈ words n, f w = rsk w) := by
  intro H
  have hs : SatisfiesConditions n rightYamanouchi (fun w => rsk (swapA w)) := by
    apply comp_sat n _ swapA
    · intro w hw
      unfold swapA
      split_ifs
      · intro x hx; simp at hx; omega
      · intro x hx; simp at hx; omega
      · exact hw
    · exact swapA_inv
    · intro w _
      unfold swapA
      split_ifs with h1 h2
      · subst h1; decide
      · subst h2; decide
      · exact List.Perm.refl _
    · intro w _ i _ _
      rw [swapA_Q, swapA_Q]
      exact rsk_chain w i
    · intro w _ hy
      unfold swapA
      split_ifs with h1 h2
      · subst h1; exact absurd hy not_ry_132
      · subst h2; exact absurd hy not_ry_231
      · rfl
  have := H _ hs [1, 3, 2] (by intro x hx; simp at hx; omega)
  revert this
  decide

def swapB (w : List ℕ) : List ℕ :=
  if w.take 3 = [1, 2, 2] then [2, 2, 1] ++ w.drop 3
  else if w.take 3 = [2, 2, 1] then [1, 2, 2] ++ w.drop 3 else w

theorem swapB_inv (w : List ℕ) : swapB (swapB w) = w := by
  by_cases h1 : w.take 3 = [1, 2, 2]
  · obtain ⟨d, rfl⟩ : ∃ d, w = [1, 2, 2] ++ d := ⟨w.drop 3, by rw [← h1, List.take_append_drop]⟩
    simp [swapB]
  by_cases h2 : w.take 3 = [2, 2, 1]
  · obtain ⟨d, rfl⟩ : ∃ d, w = [2, 2, 1] ++ d := ⟨w.drop 3, by rw [← h2, List.take_append_drop]⟩
    simp [swapB]
  unfold swapB
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]

theorem swapB_snoc (w : List ℕ) (i : ℕ) :
    swapB (w ++ [i]) = swapB w ++ [i] ∨ (w = [1, 2] ∧ i = 2) ∨ (w = [2, 2] ∧ i = 1) := by
  by_cases h3 : 3 ≤ w.length
  · left
    have ht : (w ++ [i]).take 3 = w.take 3 := List.take_append_of_le_length h3
    have hd : (w ++ [i]).drop 3 = w.drop 3 ++ [i] := List.drop_append_of_le_length h3
    unfold swapB
    rw [ht, hd]
    split_ifs <;> simp
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · left; simp [swapB]
    · left; simp [swapB]
    · have e0 : swapB [a, b] = [a, b] := by simp [swapB]
      by_cases e1 : a = 1 ∧ b = 2 ∧ i = 2
      · right; left; obtain ⟨rfl, rfl, rfl⟩ := e1; simp
      by_cases e2 : a = 2 ∧ b = 2 ∧ i = 1
      · right; right; obtain ⟨rfl, rfl, rfl⟩ := e2; simp
      left
      rw [e0]
      have : [a, b] ++ [i] = [a, b, i] := rfl
      rw [this]
      unfold swapB
      rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    · simp at h3

theorem not_ly_122 (d : List ℕ) : ¬ leftYamanouchi ([1, 2, 2] ++ d) := by
  intro h
  have := h d.reverse [2, 2, 1] (by simp) 1 le_rfl
  simp at this

theorem not_ly_221 (d : List ℕ) : ¬ leftYamanouchi ([2, 2, 1] ++ d) := by
  intro h
  have := h d.reverse [1, 2, 2] (by simp) 1 le_rfl
  simp at this

theorem part3_neg (n : ℕ) (hn : 2 ≤ n) :
    ¬ (∀ f : Correspondence, SatisfiesConditions n leftYamanouchi f →
      ∀ w ∈ words n, (f w).2 = (rsk w).2) := by
  intro H
  have hs : SatisfiesConditions n leftYamanouchi (fun w => rsk (swapB w)) := by
    apply comp_sat n _ swapB
    · intro w hw
      unfold swapB
      split_ifs
      · intro x hx; simp at hx
        rcases hx with hx | hx | hx
        · omega
        · omega
        · exact hw x (List.mem_of_mem_drop hx)
      · intro x hx; simp at hx
        rcases hx with hx | hx | hx
        · omega
        · omega
        · exact hw x (List.mem_of_mem_drop hx)
      · exact hw
    · exact swapB_inv
    · intro w _
      unfold swapB
      split_ifs with h1 h2
      · conv => rhs; rw [← List.take_append_drop 3 w, h1]
        exact List.Perm.append_right _ (by decide)
      · conv => rhs; rw [← List.take_append_drop 3 w, h2]
        exact List.Perm.append_right _ (by decide)
      · exact List.Perm.refl _
    · intro w _ i _ _
      rcases swapB_snoc w i with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h]; exact rsk_chain _ i
      · have e : (rsk (swapB [1, 2])).2 = (rsk [2, 2]).2 := by decide
        rw [e]
        have e2 : swapB ([1, 2] ++ [2]) = [2, 2] ++ [1] := by decide
        rw [e2]
        exact rsk_chain _ 1
      · have e : (rsk (swapB [2, 2])).2 = (rsk [1, 2]).2 := by decide
        rw [e]
        have e2 : swapB ([2, 2] ++ [1]) = [1, 2] ++ [2] := by decide
        rw [e2]
        exact rsk_chain _ 2
    · intro w _ hy
      unfold swapB
      split_ifs with h1 h2
      · exfalso
        rw [← List.take_append_drop 3 w, h1] at hy
        exact not_ly_122 _ hy
      · exfalso
        rw [← List.take_append_drop 3 w, h2] at hy
        exact not_ly_221 _ hy
      · rfl
  have := H _ hs [1, 2, 2] (by intro x hx; simp at hx; omega)
  revert this
  decide

theorem part2_pos (n : ℕ) (hn : n ≤ 2) (f : Correspondence)
    (hf : SatisfiesConditions n rightYamanouchi f) (w : List ℕ) (hw : w ∈ words n) :
    f w = rsk w := by
  have hQ := part1 n f hf w hw
  obtain ⟨hP, hQf, hsh, hwf, _⟩ := hf.1.1 hw
  obtain ⟨hPr, _, hshr, hcr, _⟩ := rsk_inv w
  have hc := hf.2.1 w hw
  refine Prod.ext ?_ hQ
  apply uniq12 _ _ hP hPr (by rw [hsh, hQ, hshr]) (hc.trans hcr.symm)
  intro a ha
  have := hwf a ha
  omega

theorem part3_pos (n : ℕ) (hn : n ≤ 1) (f : Correspondence)
    (hf : SatisfiesConditions n leftYamanouchi f) (w : List ℕ) (hw : w ∈ words n) :
    (f w).2 = (rsk w).2 := by
  have h1 := qforced n (f w).1 (f w).2 (hf.1.1 hw) hn
  have h2 := qforced n (rsk w).1 (rsk w).2 (rsk_maps n hw) hn
  obtain ⟨_, _, hsh, _, _⟩ := hf.1.1 hw
  obtain ⟨_, _, hshr, hcr, _⟩ := rsk_inv w
  have hc := hf.2.1 w hw
  have e1 : (f w).2.flatten.length = w.length := by
    rw [← flat_len_of_shape hsh, hc.length_eq]
  have e2 : (rsk w).2.flatten.length = w.length := by
    rw [← flat_len_of_shape hshr, hcr.length_eq]
  rw [h1, h2, e1, e2]

theorem solution_aux : type_of% @main := by
  refine ⟨fun n f hf w hw => part1 n f hf w hw, fun n => ⟨fun H => ?_, fun hn f hf w hw =>
    part2_pos n hn f hf w hw⟩, fun n => ⟨fun H => ?_, fun hn f hf w hw =>
    part3_pos n hn f hf w hw⟩⟩
  · by_contra hcon
    exact part2_neg n (by omega) H
  · by_contra hcon
    exact part3_neg n (by omega) H

end OMA.S_mo_242067

theorem OMA.solution : type_of% @OMA.S_mo_242067.main := OMA.S_mo_242067.solution_aux
