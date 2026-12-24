import OMAReductions.R_mse_3200433_R1_H2_R1
import Mathlib

namespace MSE3200433Aux

def P : ℕ := 1000000000039

inductive BucketTrie
  | empty
  | leaf (items : List (ℕ × ℕ × ℕ))
  | node (left right : BucketTrie)

def get : ℕ → ℕ → BucketTrie → List (ℕ × ℕ × ℕ)
  | _, _, .empty => []
  | 0, _, .leaf items => items
  | 0, _, .node _ _ => []
  | _ + 1, _, .leaf _ => []
  | d + 1, key, .node l r =>
    if key % 2 == 0 then get d (key / 2) l else get d (key / 2) r

def insert : ℕ → ℕ → (ℕ × ℕ × ℕ) → BucketTrie → BucketTrie
  | 0, _, v, .empty => .leaf [v]
  | 0, _, v, .leaf items => .leaf (v :: items)
  | 0, _, v, .node _ _ => .leaf [v]
  | d + 1, key, v, .empty =>
    if key % 2 == 0 then .node (insert d (key / 2) v .empty) .empty
    else .node .empty (insert d (key / 2) v .empty)
  | d + 1, key, v, .node l r =>
    if key % 2 == 0 then .node (insert d (key / 2) v l) r
    else .node l (insert d (key / 2) v r)
  | d + 1, key, v, .leaf _ =>
    if key % 2 == 0 then .node (insert d (key / 2) v .empty) .empty
    else .node .empty (insert d (key / 2) v .empty)

lemma mem_get_insert : ∀ (d key key' : ℕ) (v : ℕ × ℕ × ℕ) (t : BucketTrie) (x : ℕ × ℕ × ℕ),
    x ∈ get d key' t → x ∈ get d key' (insert d key v t)
  | 0, _, _, _, .empty, _, hx => by simp [get] at hx
  | 0, _, _, v, .leaf items, x, hx => by simp [get, insert] at hx ⊢; right; exact hx
  | 0, _, _, _, .node _ _, _, hx => by simp [get] at hx
  | d + 1, _, _, _, .empty, _, hx => by simp [get] at hx
  | d + 1, _, _, _, .leaf _, _, hx => by simp [get] at hx
  | d + 1, key, key', v, .node l r, x, hx => by
    dsimp only [insert]
    by_cases h1 : (key % 2 == 0) = true <;> by_cases h2 : (key' % 2 == 0) = true
    · rw [if_pos h1]; dsimp only [get] at hx ⊢; rw [if_pos h2] at hx ⊢
      exact mem_get_insert d (key / 2) (key' / 2) v l x hx
    · rw [if_pos h1]; dsimp only [get] at hx ⊢; rw [if_neg h2] at hx ⊢; exact hx
    · rw [if_neg h1]; dsimp only [get] at hx ⊢; rw [if_pos h2] at hx ⊢; exact hx
    · rw [if_neg h1]; dsimp only [get] at hx ⊢; rw [if_neg h2] at hx ⊢
      exact mem_get_insert d (key / 2) (key' / 2) v r x hx

lemma self_mem_get_insert : ∀ (d key : ℕ) (v : ℕ × ℕ × ℕ) (t : BucketTrie),
    v ∈ get d key (insert d key v t)
  | 0, _, v, .empty => by simp [get, insert]
  | 0, _, v, .leaf _ => by simp [get, insert]
  | 0, _, v, .node _ _ => by simp [get, insert]
  | d + 1, key, v, .empty => by
    dsimp only [insert]
    by_cases h : (key % 2 == 0) = true
    · rw [if_pos h]; dsimp only [get]; rw [if_pos h]; exact self_mem_get_insert d (key / 2) v .empty
    · rw [if_neg h]; dsimp only [get]; rw [if_neg h]; exact self_mem_get_insert d (key / 2) v .empty
  | d + 1, key, v, .leaf _ => by
    dsimp only [insert]
    by_cases h : (key % 2 == 0) = true
    · rw [if_pos h]; dsimp only [get]; rw [if_pos h]; exact self_mem_get_insert d (key / 2) v .empty
    · rw [if_neg h]; dsimp only [get]; rw [if_neg h]; exact self_mem_get_insert d (key / 2) v .empty
  | d + 1, key, v, .node l r => by
    dsimp only [insert]
    by_cases h : (key % 2 == 0) = true
    · rw [if_pos h]; dsimp only [get]; rw [if_pos h]; exact self_mem_get_insert d (key / 2) v l
    · rw [if_neg h]; dsimp only [get]; rw [if_neg h]; exact self_mem_get_insert d (key / 2) v r

def allowed (n k m l : ℕ) : Bool :=
  (n ≤ 22) ||
  ((n == 56 && k == 2 && m == 22 && l == 3) ||
   (n == 120 && k == 2 && m == 36 && l == 3) ||
   (n == 153 && k == 2 && m == 19 && l == 5) ||
   (n == 221 && k == 2 && m == 17 && l == 8) ||
   (n == 78 && k == 2 && m == 15 && l == 5) ||
   (n == 78 && k == 2 && m == 14 && l == 6) ||
   (n == 104 && k == 39 && m == 103 && l == 40))

def nextHalfRow (n : ℕ) (r : List ℕ) : List ℕ :=
  if n % 2 == 0 then
    List.zipWith (fun a b => (a + b) % P) (0 :: r) r
  else
    List.zipWith (fun a b => (a + b) % P) (0 :: r) (r ++ [r.getLast?.getD 0])

def pascalHalfRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextHalfRow n (pascalHalfRow n)

lemma pascalHalfRow_length (n : ℕ) : (pascalHalfRow n).length = n / 2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pascalHalfRow, nextHalfRow]
    split_ifs with heven
    · have hn2 : n % 2 = 0 := by simpa using heven
      simp only [List.length_zipWith, List.length_cons, ih]
      omega
    · have hn2 : n % 2 ≠ 0 := by simpa using heven
      simp only [List.length_zipWith, List.length_cons, List.length_append,
        List.length_nil, ih]
      omega

lemma pascalHalfRow_getElem (n k : ℕ) (hk : 2 * k ≤ n) :
    (pascalHalfRow n)[k]'(by rw [pascalHalfRow_length]; omega) = Nat.choose n k % P := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    have hlen : (pascalHalfRow n).length = n / 2 + 1 := pascalHalfRow_length n
    by_cases heven : n % 2 == 0
    · have hn2 : n % 2 = 0 := by simpa using heven
      have hdef : pascalHalfRow (n + 1) =
          List.zipWith (fun a b => (a + b) % P) (0 :: pascalHalfRow n) (pascalHalfRow n) := by
        simp [pascalHalfRow, nextHalfRow, heven]
      simp only [hdef, List.getElem_zipWith]
      rcases k with _ | j
      · simp only [List.getElem_cons_zero, Nat.choose_zero_right]
        rw [ih 0 (by omega), Nat.choose_zero_right, Nat.zero_add, Nat.mod_mod]
      · rw [List.getElem_cons_succ]
        have hj1 : 2 * (j + 1) ≤ n := by omega
        rw [ih j (by omega), ih (j + 1) hj1, ← Nat.add_mod, Nat.choose_succ_succ]
    · have hn2 : n % 2 ≠ 0 := by simpa using heven
      have hne : pascalHalfRow n ≠ [] := by intro h; simp [h] at hlen
      let last := (pascalHalfRow n).getLast hne
      have hlast : (pascalHalfRow n).getLast?.getD 0 = last := by
        rw [List.getLast?_eq_some_getLast hne]; rfl
      have hlast_eq : last = (pascalHalfRow n)[n / 2]'(by rw [hlen]; omega) := by
        dsimp [last]
        rw [List.getLast_eq_getElem]
        congr 1; rw [hlen]; omega
      have hdef : pascalHalfRow (n + 1) =
          List.zipWith (fun a b => (a + b) % P) (0 :: pascalHalfRow n)
            (pascalHalfRow n ++ [last]) := by
        simp [pascalHalfRow, nextHalfRow, heven, hlast]
      simp only [hdef, List.getElem_zipWith]
      rcases k with _ | j
      · have h0 : (pascalHalfRow n ++ [last])[0]'(by simp [hlen]) =
            (pascalHalfRow n)[0]'(by rw [hlen]; omega) :=
          List.getElem_append_left (by rw [hlen]; omega)
        rw [List.getElem_cons_zero, h0, ih 0 (by omega), Nat.choose_zero_right,
          Nat.choose_zero_right, Nat.zero_add, Nat.mod_mod]
      · rw [List.getElem_cons_succ]
        have hj : 2 * j ≤ n := by omega
        rw [ih j hj]
        by_cases hlastj : j + 1 = n / 2 + 1
        · have hjq : j = n / 2 := by omega
          have hright : (pascalHalfRow n ++ [last])[j + 1]'(by simp [hlen, hjq]) = last := by
            rw [List.getElem_append_right (by rw [hlen, hjq])]
            simp [hlen, hjq]
          have hsym : Nat.choose n (j + 1) = Nat.choose n j := by
            calc Nat.choose n (j + 1) = Nat.choose n (n - j) := by congr 1; omega
              _ = Nat.choose n j := Nat.choose_symm (by omega)
          have hihq : (pascalHalfRow n)[n / 2]'(by rw [hlen]; omega) = Nat.choose n j % P :=
            (ih (n / 2) (by omega)).trans (congrArg (fun x => Nat.choose n x % P) hjq.symm)
          rw [hright, hlast_eq, hihq, ← Nat.add_mod]
          conv_rhs => rw [Nat.choose_succ_succ, hsym]
        · have hj1 : 2 * (j + 1) ≤ n := by omega
          have hright : (pascalHalfRow n ++ [last])[j + 1]'(by simp [hlen]; omega) =
              (pascalHalfRow n)[j + 1]'(by rw [hlen]; omega) :=
            List.getElem_append_left (by rw [hlen]; omega)
          rw [hright, ih (j + 1) hj1, ← Nat.add_mod, Nat.choose_succ_succ]

def checkElems (r n k : ℕ) : List ℕ → BucketTrie → Bool × BucketTrie
  | [], t => (true, t)
  | x :: xs, t =>
    if 2 ≤ k && 2 * k ≤ n && x % 8 == r then
      let ok1 := (get 8 (x / 8) t).all fun (h', m, l) =>
        if h' == x && m < n then allowed n k m l else true
      if ok1 then checkElems r n (k + 1) xs (insert 8 (x / 8) (x, n, k) t)
      else (false, t)
    else checkElems r n (k + 1) xs t

lemma checkElems_mem_of_mem (r n k : ℕ) (xs : List ℕ) (t : BucketTrie) (key : ℕ) (v : ℕ × ℕ × ℕ)
    (hv : v ∈ get 8 key t) : v ∈ get 8 key (checkElems r n k xs t).2 := by
  induction xs generalizing k t with
  | nil => exact hv
  | cons x xs ih =>
    simp only [checkElems]
    split_ifs
    · exact ih (k + 1) _ (mem_get_insert 8 (x / 8) key (x, n, k) t v hv)
    · exact hv
    · exact ih (k + 1) t hv

lemma checkElems_sound (r n k : ℕ) (xs : List ℕ) (t : BucketTrie)
    (hok : (checkElems r n k xs t).1 = true) :
    (∀ (j : ℕ) (hj : j < xs.length),
      let val := xs[j]
      2 ≤ k + j → 2 * (k + j) ≤ n → val % 8 = r →
      (∀ v ∈ get 8 (val / 8) t, v.1 = val → v.2.1 < n → allowed n (k + j) v.2.1 v.2.2 = true) ∧
      (val, n, k + j) ∈ get 8 (val / 8) (checkElems r n k xs t).2) := by
  induction xs generalizing k t with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    simp only [checkElems] at hok ⊢
    by_cases hact : (2 ≤ k && 2 * k ≤ n && x % 8 == r) = true
    · rw [if_pos hact] at hok ⊢
      by_cases hok1 : ((get 8 (x / 8) t).all fun (h', m, l) =>
          if h' == x && m < n then allowed n k m l else true) = true
      · rw [if_pos hok1] at hok ⊢
        have hind := ih (k + 1) _ hok
        intro j hj h2 h2k hmod
        rcases j with _ | j'
        · simp only [List.getElem_cons_zero, add_zero] at h2 h2k hmod ⊢
          constructor
          · intro v hv hv1 hvn
            simp only [List.all_eq_true, Prod.forall] at hok1
            have hokv := hok1 v.1 v.2.1 v.2.2 hv
            simp only [hv1, beq_self_eq_true, hvn, decide_true, Bool.and_self, ↓reduceIte] at hokv
            exact hokv
          · refine checkElems_mem_of_mem r n (k + 1) xs _ (x / 8) (x, n, k) ?_
            exact self_mem_get_insert 8 (x / 8) (x, n, k) t
        · simp only [List.getElem_cons_succ]
          have hj' : j' < xs.length := by simp at hj; omega
          have h2' : 2 ≤ (k + 1) + j' := by omega
          have h2k' : 2 * ((k + 1) + j') ≤ n := by omega
          have hj_res := hind j' hj' h2' h2k' hmod
          constructor
          · intro v hv hv1 hvn
            have hv' := mem_get_insert 8 (x / 8) (xs[j'] / 8) (x, n, k) t v hv
            have hres := hj_res.1 v hv' hv1 hvn
            rwa [show (k + 1) + j' = k + (j' + 1) by omega] at hres
          · have hmem := hj_res.2
            rwa [show (k + 1) + j' = k + (j' + 1) by omega] at hmem
      · rw [if_neg hok1] at hok; simp at hok
    · rw [if_neg hact] at hok ⊢
      have hind := ih (k + 1) t hok
      intro j hj h2 h2k hmod
      rcases j with _ | j'
      · simp only [List.getElem_cons_zero, add_zero] at h2 h2k hmod
        exfalso
        apply hact
        simp [h2, h2k, hmod]
      · simp only [List.getElem_cons_succ]
        have hj' : j' < xs.length := by simp at hj; omega
        have h2' : 2 ≤ (k + 1) + j' := by omega
        have h2k' : 2 * ((k + 1) + j') ≤ n := by omega
        have hj_res := hind j' hj' h2' h2k' hmod
        constructor
        · intro v hv hv1 hvn
          have hres := hj_res.1 v hv hv1 hvn
          rwa [show (k + 1) + j' = k + (j' + 1) by omega] at hres
        · have hmem := hj_res.2
          rwa [show (k + 1) + j' = k + (j' + 1) by omega] at hmem

def checkRun (r n : ℕ) (rPrev : List ℕ) (tPrev : BucketTrie) :
    ℕ → Bool × List ℕ × BucketTrie
  | 0 => (true, rPrev, tPrev)
  | s + 1 =>
    let rCur := nextHalfRow n rPrev
    let (okCur, tCur) := checkElems r (n + 1) 0 rCur tPrev
    if okCur then checkRun r (n + 1) rCur tCur s
    else (false, rCur, tCur)

def checkBatchK (r K : ℕ) : ℕ → Bool × List ℕ × BucketTrie
  | 0 => (true, [1], .empty)
  | m + 1 =>
    let (ok, row, t) := checkBatchK r K m
    if ok then checkRun r (K * m) row t K
    else (false, row, t)

lemma checkRun_spec (r n : ℕ) (rPrev : List ℕ) (tPrev : BucketTrie) (s : ℕ)
    (hr : rPrev = pascalHalfRow n)
    (ht_mem : ∀ m l : ℕ, m ≤ n → 2 ≤ l → 2 * l ≤ m → (Nat.choose m l % P) % 8 = r →
      (Nat.choose m l % P, m, l) ∈ get 8 ((Nat.choose m l % P) / 8) tPrev)
    (ht_col : ∀ a k m l : ℕ, a ≤ n → 2 ≤ k → 2 * k ≤ a → 2 ≤ l → 2 * l ≤ m →
      m < a → (Nat.choose a k % P) % 8 = r →
      Nat.choose a k % P = Nat.choose m l % P → allowed a k m l = true) :
    (checkRun r n rPrev tPrev s).1 = true →
    (checkRun r n rPrev tPrev s).2.1 = pascalHalfRow (n + s) ∧
    (∀ m l : ℕ, m ≤ n + s → 2 ≤ l → 2 * l ≤ m → (Nat.choose m l % P) % 8 = r →
      (Nat.choose m l % P, m, l) ∈ get 8 ((Nat.choose m l % P) / 8) (checkRun r n rPrev tPrev s).2.2) ∧
    (∀ a k m l : ℕ, a ≤ n + s → 2 ≤ k → 2 * k ≤ a → 2 ≤ l → 2 * l ≤ m →
      m < a → (Nat.choose a k % P) % 8 = r →
      Nat.choose a k % P = Nat.choose m l % P → allowed a k m l = true) := by
  induction s generalizing n rPrev tPrev with
  | zero =>
    intro _; exact ⟨hr, ht_mem, ht_col⟩
  | succ s ih =>
    intro hok_out
    simp only [checkRun] at hok_out ⊢
    by_cases hcur : (checkElems r (n + 1) 0 (nextHalfRow n rPrev) tPrev).1 = true
    · rw [if_pos hcur] at hok_out ⊢
      have hr_cur : nextHalfRow n rPrev = pascalHalfRow (n + 1) := by rw [hr]; rfl
      have hlen : (pascalHalfRow (n + 1)).length = (n + 1) / 2 + 1 := pascalHalfRow_length (n + 1)
      have hce := checkElems_sound r (n + 1) 0 (pascalHalfRow (n + 1)) tPrev (hr_cur ▸ hcur)
      have hres := ih (n + 1) (nextHalfRow n rPrev)
        (checkElems r (n + 1) 0 (nextHalfRow n rPrev) tPrev).2 hr_cur
        (fun m l hm hl h2l hmr => by
          rw [hr_cur]
          by_cases hmn : m ≤ n
          · exact checkElems_mem_of_mem r (n + 1) 0 (pascalHalfRow (n + 1)) tPrev
              ((Nat.choose m l % P) / 8) (Nat.choose m l % P, m, l) (ht_mem m l hmn hl h2l hmr)
          · have hm_eq : m = n + 1 := by omega
            subst hm_eq
            have hl_lt : l < (pascalHalfRow (n + 1)).length := by rw [hlen]; omega
            have hget := pascalHalfRow_getElem (n + 1) l (by omega)
            have hmem := (hce l hl_lt (by omega) (by omega) (by rwa [hget])).2
            simp only [zero_add] at hmem
            rwa [hget] at hmem)
        (fun a k m l ha hk h2k hl h2l hma har hmod => by
          by_cases han : a ≤ n
          · exact ht_col a k m l han hk h2k hl h2l hma har hmod
          · have ha_eq : a = n + 1 := by omega
            subst ha_eq
            have hk_lt : k < (pascalHalfRow (n + 1)).length := by rw [hlen]; omega
            have hget := pascalHalfRow_getElem (n + 1) k (by omega)
            have hmr : (Nat.choose m l % P) % 8 = r := by rw [← hmod, har]
            have hmem := ht_mem m l (by omega) hl h2l hmr
            have hcol := (hce k hk_lt (by omega) (by omega) (by rwa [hget])).1
              (Nat.choose m l % P, m, l)
            simp only [zero_add, hget] at hcol
            exact hcol (hmod ▸ hmem) hmod.symm hma)
        hok_out
      rw [show n + (s + 1) = (n + 1) + s by omega]
      exact hres
    · rw [if_neg hcur] at hok_out
      simp at hok_out

lemma checkBatchK_sound (r K M : ℕ) (hok : (checkBatchK r K M).1 = true) :
    ∀ a k m l : ℕ, a ≤ K * M → 2 ≤ k → 2 * k ≤ a → 2 ≤ l → 2 * l ≤ m →
      m < a → (Nat.choose a k % P) % 8 = r →
      Nat.choose a k % P = Nat.choose m l % P → allowed a k m l = true := by
  have hmain : ∀ B : ℕ, (checkBatchK r K B).1 = true →
      (checkBatchK r K B).2.1 = pascalHalfRow (K * B) ∧
      (∀ m l : ℕ, m ≤ K * B → 2 ≤ l → 2 * l ≤ m → (Nat.choose m l % P) % 8 = r →
        (Nat.choose m l % P, m, l) ∈ get 8 ((Nat.choose m l % P) / 8) (checkBatchK r K B).2.2) ∧
      (∀ a k m l : ℕ, a ≤ K * B → 2 ≤ k → 2 * k ≤ a → 2 ≤ l → 2 * l ≤ m →
        m < a → (Nat.choose a k % P) % 8 = r →
        Nat.choose a k % P = Nat.choose m l % P → allowed a k m l = true) := by
    intro B hB
    induction B with
    | zero =>
      simp only [checkBatchK, mul_zero]
      refine ⟨rfl, ?_, ?_⟩
      · intro m l hm hl h2l _; omega
      · intro a k m l ha _ _ _ _ hma _ _; omega
    | succ B ih =>
      simp only [checkBatchK] at hB ⊢
      by_cases hsub : (checkBatchK r K B).1 = true
      · rw [if_pos hsub] at hB ⊢
        obtain ⟨ih_r, ih_mem, ih_col⟩ := ih hsub
        have hstep := checkRun_spec r (K * B) (checkBatchK r K B).2.1
          (checkBatchK r K B).2.2 K ih_r ih_mem ih_col hB
        rw [show K * B + K = K * (B + 1) by ring] at hstep
        exact hstep
      · rw [if_neg hsub] at hB
        simp at hB
  exact (hmain M hok).2.2

theorem ok0 : (checkBatchK 0 13 17).1 = true := by decide
theorem ok1 : (checkBatchK 1 13 17).1 = true := by decide
theorem ok2 : (checkBatchK 2 13 17).1 = true := by decide
theorem ok3 : (checkBatchK 3 13 17).1 = true := by decide
theorem ok4 : (checkBatchK 4 13 17).1 = true := by decide
theorem ok5 : (checkBatchK 5 13 17).1 = true := by decide
theorem ok6 : (checkBatchK 6 13 17).1 = true := by decide
theorem ok7 : (checkBatchK 7 13 17).1 = true := by decide

end MSE3200433Aux

theorem OMA.solution : OMA.R_mse_3200433_R1_H2_R1.H1 := by
  intro n k m l hn22 hn221 hk h2k hl h2l hmn heq
  have hmod : Nat.choose n k % MSE3200433Aux.P = Nat.choose m l % MSE3200433Aux.P := by rw [heq]
  have hrem : (Nat.choose n k % MSE3200433Aux.P) % 8 = 0 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 1 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 2 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 3 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 4 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 5 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 6 ∨
      (Nat.choose n k % MSE3200433Aux.P) % 8 = 7 := by omega
  have hal : MSE3200433Aux.allowed n k m l = true := by
    rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr
    · exact MSE3200433Aux.checkBatchK_sound 0 13 17 MSE3200433Aux.ok0 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 1 13 17 MSE3200433Aux.ok1 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 2 13 17 MSE3200433Aux.ok2 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 3 13 17 MSE3200433Aux.ok3 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 4 13 17 MSE3200433Aux.ok4 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 5 13 17 MSE3200433Aux.ok5 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 6 13 17 MSE3200433Aux.ok6 n k m l (by omega) hk h2k hl h2l hmn hr hmod
    · exact MSE3200433Aux.checkBatchK_sound 7 13 17 MSE3200433Aux.ok7 n k m l (by omega) hk h2k hl h2l hmn hr hmod
  simp only [MSE3200433Aux.allowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hal
  rcases hal with hle22 | ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · omega
  · left; rcases h1 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · left; rcases h2 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · left; rcases h3 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · left; rcases h4 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · left; rcases h5 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · left; rcases h6 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp
  · right
    rcases h7 with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    refine ⟨2, by decide, ?_, ?_, rfl, rfl⟩ <;> norm_num [Nat.fib_add_two]
