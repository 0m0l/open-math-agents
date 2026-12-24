import OMAReductions.R_universal_gluing_smooth_words_R1

open OMA.S_universal_gluing_smooth_words

namespace SmoothFactorClosure

lemma lengths_ne_nil : ∀ w : List Nat, w ≠ [] → lengths w ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [lengths]
  | a :: b :: rest, _ => by
      simp only [lengths]
      split <;> simp

lemma lengths_pos : ∀ (w : List Nat) (k : Nat), k ∈ lengths w → 1 ≤ k
  | [], _, hk => by simp [lengths] at hk
  | [_], k, hk => by
      simp [lengths] at hk
      omega
  | a :: b :: rest, k, hk => by
      simp only [lengths] at hk
      have hne : lengths (b :: rest) ≠ [] := lengths_ne_nil (b :: rest) (by simp)
      cases hlen : lengths (b :: rest) with
      | nil => exact absurd hlen hne
      | cons m ms =>
          rw [hlen] at hk
          split at hk
          · simp only [List.headD_cons, List.tail_cons, List.mem_cons] at hk
            rcases hk with rfl | hmem
            · omega
            · exact lengths_pos (b :: rest) k (by rw [hlen]; exact List.mem_cons_of_mem m hmem)
          · simp only [List.mem_cons] at hk
            rcases hk with rfl | hmem
            · omega
            · exact lengths_pos (b :: rest) k (by rw [hlen]; simp [hmem])

lemma lengths_append_disj : ∀ (a b : List Nat) (kb : Nat) (sb : List Nat),
    b ≠ [] → lengths b = kb :: sb →
    lengths (a ++ b) = lengths a ++ kb :: sb ∨
    ∃ pa : List Nat, ∃ ka : Nat, 1 ≤ ka ∧ lengths a = pa ++ [ka] ∧
      lengths (a ++ b) = pa ++ (ka + kb) :: sb
  | [], b, kb, sb, _, hlb => Or.inl (by simp [lengths, hlb])
  | [x], b, kb, sb, hb, hlb => by
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys =>
          simp only [List.cons_append, List.nil_append, lengths]
          rw [hlb]
          split
          · right
            refine ⟨[], 1, Nat.le_refl 1, by simp, ?_⟩
            simp [Nat.add_comm]
          · left
            simp
  | x :: y :: rest, b, kb, sb, hb, hlb => by
      have ih := lengths_append_disj (y :: rest) b kb sb hb hlb
      have hne_yr : lengths (y :: rest) ≠ [] := lengths_ne_nil (y :: rest) (by simp)
      simp only [List.cons_append, lengths]
      rcases ih with h_eq | ⟨pa, ka, hka, h_yr, h_ab⟩
      · rw [← List.cons_append, h_eq]
        cases hlen : lengths (y :: rest) with
        | nil => exact absurd hlen hne_yr
        | cons m ms =>
            left
            by_cases hxy : x = y <;> simp [hxy]
      · rw [← List.cons_append, h_ab]
        cases pa with
        | nil =>
            simp only [List.nil_append] at h_yr h_ab ⊢
            rw [h_yr]
            split
            · right
              refine ⟨[], ka + 1, by omega, by simp, ?_⟩
              simp [Nat.add_assoc, Nat.add_comm]
            · right
              refine ⟨[1], ka, hka, by simp, by simp⟩
        | cons p ps =>
            simp only [List.cons_append] at h_yr h_ab ⊢
            rw [h_yr]
            split
            · right
              refine ⟨(p + 1) :: ps, ka, hka, by simp, by simp⟩
            · right
              refine ⟨1 :: p :: ps, ka, hka, by simp, by simp⟩

lemma lengths_append_suffix_le (a b : List Nat) (h : ∀ k ∈ lengths (a ++ b), k ≤ 2) :
    ∀ k ∈ lengths b, k ≤ 2 := by
  by_cases hb : b = []
  · subst hb; simp [lengths]
  · have hne : lengths b ≠ [] := lengths_ne_nil b hb
    cases hlb : lengths b with
    | nil => exact absurd hlb hne
    | cons kb sb =>
        rcases lengths_append_disj a b kb sb hb hlb with heq | ⟨pa, ka, hka, _, hab⟩
        · intro k hk
          apply h k
          rw [heq]
          exact List.mem_append_right _ hk
        · intro k hk
          simp only [List.mem_cons] at hk
          rcases hk with rfl | hmem
          · have hsum : ka + k ≤ 2 := h (ka + k) (by rw [hab]; simp)
            omega
          · exact h k (by rw [hab]; simp [hmem])

lemma lengths_cons_cases (x : Nat) (w : List Nat) :
    (w = [] ∧ lengths (x :: w) = [1]) ∨
    (∃ k ks, lengths w = k :: ks ∧ (lengths (x :: w) = (k + 1) :: ks ∨ lengths (x :: w) = 1 :: k :: ks)) := by
  cases w with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons y ys =>
      have hne : lengths (y :: ys) ≠ [] := lengths_ne_nil (y :: ys) (by simp)
      cases hlen : lengths (y :: ys) with
      | nil => exact absurd hlen hne
      | cons k ks =>
          right
          refine ⟨k, ks, rfl, ?_⟩
          simp only [lengths, hlen]
          split
          · exact Or.inl (by simp)
          · exact Or.inr rfl

lemma lengths_append_exact : ∀ (a b : List Nat) (x y : Nat),
    a.getLast? = some x → b.head? = some y →
    (x = y → ∃ pa ka kb sb, lengths a = pa ++ [ka] ∧ lengths b = kb :: sb ∧
      lengths (a ++ b) = pa ++ (ka + kb) :: sb) ∧
    (x ≠ y → lengths (a ++ b) = lengths a ++ lengths b)
  | [], _, _, _, ha, _ => by simp at ha
  | [x0], b, x, y, ha, hb => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      cases b with
      | nil => simp at hb
      | cons y0 ys =>
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          have hne : lengths (y0 :: ys) ≠ [] := lengths_ne_nil (y0 :: ys) (by simp)
          cases hlen : lengths (y0 :: ys) with
          | nil => exact absurd hlen hne
          | cons kb sb =>
              constructor
              · intro hxy
                subst hxy
                refine ⟨[], 1, kb, sb, by simp [lengths], rfl, ?_⟩
                simp [lengths, hlen, Nat.add_comm]
              · intro hxy
                simp [lengths, hxy, hlen]
  | u :: v :: rest, b, x, y, ha, hb => by
      have ha' : (v :: rest).getLast? = some x := by simpa using ha
      have ih := lengths_append_exact (v :: rest) b x y ha' hb
      have hne_vr : lengths (v :: rest) ≠ [] := lengths_ne_nil (v :: rest) (by simp)
      constructor
      · intro hxy
        rcases ih.1 hxy with ⟨pa, ka, kb, sb, h_vr, h_b, h_ab⟩
        simp only [List.cons_append] at h_ab
        simp only [List.cons_append, lengths]
        rw [h_vr, h_ab]
        cases pa with
        | nil =>
            simp only [List.nil_append]
            split
            · refine ⟨[], ka + 1, kb, sb, by simp, h_b, ?_⟩
              simp only [List.headD_cons, List.tail_cons, List.nil_append, List.cons.injEq, and_true]
              omega
            · refine ⟨[1], ka, kb, sb, by simp, h_b, by simp⟩
        | cons p ps =>
            simp only [List.cons_append]
            split
            · refine ⟨(p + 1) :: ps, ka, kb, sb, by simp, h_b, by simp⟩
            · refine ⟨1 :: p :: ps, ka, kb, sb, by simp, h_b, by simp⟩
      · intro hxy
        have h_ab := ih.2 hxy
        simp only [List.cons_append] at h_ab
        simp only [List.cons_append, lengths]
        rw [h_ab]
        cases hlen : lengths (v :: rest) with
        | nil => exact absurd hlen hne_vr
        | cons m ms =>
            by_cases huv : u = v <;> simp [huv]

lemma lengths_reverse : ∀ w : List Nat, lengths w.reverse = (lengths w).reverse
  | [] => by simp [lengths]
  | [x] => by simp [lengths]
  | x :: y :: rest => by
      have ih := lengths_reverse (y :: rest)
      have hlast : (y :: rest).reverse.getLast? = some y := by simp
      have hhead : [x].head? = some x := rfl
      have hex := lengths_append_exact (y :: rest).reverse [x] y x hlast hhead
      have hrev_eq : (x :: y :: rest).reverse = (y :: rest).reverse ++ [x] := by simp
      rw [hrev_eq]
      by_cases hxy : x = y
      · subst hxy
        rcases hex.1 rfl with ⟨pa, ka, kb, sb, h_rev, h_x, h_app⟩
        simp [lengths] at h_x
        rcases h_x with ⟨hkb, rfl⟩
        subst hkb
        rw [h_app]
        have h_yr : lengths (x :: rest) = ka :: pa.reverse := by
          have h1 := congrArg List.reverse ih
          rw [List.reverse_reverse, h_rev] at h1
          simpa using h1.symm
        simp [lengths, h_yr]
      · have h_app := hex.2 (Ne.symm hxy)
        rw [h_app, ih]
        simp [lengths, hxy]

lemma trim_append_of_ne_nil : ∀ (p q : List Nat), p ≠ [] → trim (p ++ q) = trim p ++ q
  | [], _, h => absurd rfl h
  | x :: xs, q, _ => by
      unfold trim
      simp only [List.cons_append, List.head?_cons, List.tail_cons]
      by_cases hx : x = 1 <;> simp [hx]

lemma rtrim_append_of_ne_nil (p q : List Nat) (hq : q ≠ []) :
    (trim (p ++ q).reverse).reverse = p ++ (trim q.reverse).reverse := by
  rw [List.reverse_append, trim_append_of_ne_nil q.reverse p.reverse (by simpa using hq)]
  simp

lemma trim_rtrim_comm (l : List Nat) :
    (trim (trim l).reverse).reverse = trim (trim l.reverse).reverse := by
  cases l with
  | nil => simp [trim]
  | cons x xs =>
      cases xs with
      | nil =>
          by_cases hx : x = 1 <;> simp [trim, hx]
      | cons y ys =>
          have hne_y : (y :: ys) ≠ [] := by simp
          have hsplit : x :: y :: ys = [x] ++ (y :: ys) := rfl
          rw [hsplit]
          rw [rtrim_append_of_ne_nil [x] (y :: ys) hne_y]
          by_cases hx : x = 1
          · subst hx
            have h1 : trim ([1] ++ (y :: ys)) = y :: ys := by simp [trim]
            have h2 : trim ([1] ++ (trim (y :: ys).reverse).reverse) = (trim (y :: ys).reverse).reverse := by
              simp [trim]
            rw [h1, h2]
          · have h1 : trim ([x] ++ (y :: ys)) = [x] ++ (y :: ys) := by simp [trim, hx]
            have h2 : trim ([x] ++ (trim (y :: ys).reverse).reverse) = [x] ++ (trim (y :: ys).reverse).reverse := by
              simp [trim, hx]
            rw [h1, h2, rtrim_append_of_ne_nil [x] (y :: ys) hne_y]

lemma trim_lengths_suffix (a b : List Nat) (h : ∀ k ∈ lengths (a ++ b), k ≤ 2) :
    ∃ p : List Nat, trim (lengths (a ++ b)) = p ++ trim (lengths b) := by
  by_cases hb : b = []
  · subst hb
    exact ⟨trim (lengths (a ++ [])), by simp [lengths, trim]⟩
  · have hne_b : lengths b ≠ [] := lengths_ne_nil b hb
    cases hlb : lengths b with
    | nil => exact absurd hlb hne_b
    | cons kb sb =>
        have hkb_pos : 1 ≤ kb := lengths_pos b kb (by rw [hlb]; simp)
        rcases lengths_append_disj a b kb sb hb hlb with heq | ⟨pa, ka, hka, _, hab⟩
        · rw [heq]
          by_cases ha : a = []
          · subst ha
            exact ⟨[], by simp [lengths]⟩
          · have hne_a : lengths a ≠ [] := lengths_ne_nil a ha
            rw [trim_append_of_ne_nil (lengths a) (kb :: sb) hne_a]
            by_cases hkb1 : kb = 1
            · subst hkb1
              refine ⟨trim (lengths a) ++ [1], ?_⟩
              simp [trim]
            · refine ⟨trim (lengths a), ?_⟩
              simp [trim, hkb1]
        · rw [hab]
          have hsum : ka + kb ≤ 2 := h (ka + kb) (by rw [hab]; simp)
          have hkb1 : kb = 1 := by omega
          have hka1 : ka = 1 := by omega
          subst hkb1; subst hka1
          have htrim_b : trim (1 :: sb) = sb := by simp [trim]
          rw [htrim_b]
          cases pa with
          | nil =>
              refine ⟨[2], ?_⟩
              simp [trim]
          | cons p ps =>
              rw [trim_append_of_ne_nil (p :: ps) ((1 + 1) :: sb) (by simp)]
              refine ⟨trim (p :: ps) ++ [2], ?_⟩
              simp

lemma lengths_factor_le (a b c : List Nat) (h : ∀ k ∈ lengths (a ++ b ++ c), k ≤ 2) :
    ∀ k ∈ lengths b, k ≤ 2 := by
  have h1 : ∀ k ∈ lengths (b ++ c), k ≤ 2 := by
    have h' : ∀ k ∈ lengths (a ++ (b ++ c)), k ≤ 2 := by
      simpa [List.append_assoc] using h
    exact lengths_append_suffix_le a (b ++ c) h'
  have h1_rev : ∀ k ∈ lengths (c.reverse ++ b.reverse), k ≤ 2 := by
    intro k hk
    have hrev : lengths (c.reverse ++ b.reverse) = (lengths (b ++ c)).reverse := by
      rw [← List.reverse_append, lengths_reverse]
    rw [hrev, List.mem_reverse] at hk
    exact h1 k hk
  have hb_rev : ∀ k ∈ lengths b.reverse, k ≤ 2 :=
    lengths_append_suffix_le c.reverse b.reverse h1_rev
  intro k hk
  apply hb_rev k
  rw [lengths_reverse, List.mem_reverse]
  exact hk

lemma deriv_factor (a b c : List Nat) (h : ∀ k ∈ lengths (a ++ b ++ c), k ≤ 2) :
    ∃ a' c' : List Nat, deriv (a ++ b ++ c) = a' ++ deriv b ++ c' := by
  have h_assoc : ∀ k ∈ lengths (a ++ (b ++ c)), k ≤ 2 := by
    simpa [List.append_assoc] using h
  rcases trim_lengths_suffix a (b ++ c) h_assoc with ⟨p, hp⟩
  have h_bc : ∀ k ∈ lengths (b ++ c), k ≤ 2 := lengths_append_suffix_le a (b ++ c) h_assoc
  have h_cb_rev : ∀ k ∈ lengths (c.reverse ++ b.reverse), k ≤ 2 := by
    intro k hk
    have hrev : lengths (c.reverse ++ b.reverse) = (lengths (b ++ c)).reverse := by
      rw [← List.reverse_append, lengths_reverse]
    rw [hrev, List.mem_reverse] at hk
    exact h_bc k hk
  rcases trim_lengths_suffix c.reverse b.reverse h_cb_rev with ⟨q_rev, hq_rev⟩
  have h_rtrim_bc : (trim (lengths (b ++ c)).reverse).reverse =
      (trim (lengths b).reverse).reverse ++ q_rev.reverse := by
    have h1 : (lengths (b ++ c)).reverse = lengths (c.reverse ++ b.reverse) := by
      rw [← List.reverse_append, lengths_reverse]
    have h2 : (lengths b).reverse = lengths b.reverse := (lengths_reverse b).symm
    rw [h1, hq_rev, ← h2]
    simp
  by_cases hdb : deriv b = []
  · rw [hdb]
    exact ⟨[], deriv (a ++ b ++ c), by simp⟩
  · have htbc_ne : trim (lengths (b ++ c)) ≠ [] := by
      intro hnil
      have hlen_bc : deriv (b ++ c) = [] := by
        unfold deriv
        rw [hnil]
        rfl
      have h_comm : trim (trim (lengths (b ++ c)).reverse).reverse = [] := by
        rw [← trim_rtrim_comm]
        exact hlen_bc
      rw [h_rtrim_bc] at h_comm
      by_cases hrb : (trim (lengths b).reverse).reverse = []
      · have hdb0 : deriv b = [] := by
          unfold deriv
          rw [trim_rtrim_comm, hrb]
          rfl
        exact hdb hdb0
      · rw [trim_append_of_ne_nil _ _ hrb] at h_comm
        have hdb0 : deriv b = [] := by
          unfold deriv
          rw [trim_rtrim_comm]
          simp [List.append_eq_nil_iff] at h_comm
          exact h_comm.1
        exact hdb hdb0
    have hrb_ne : (trim (lengths b).reverse).reverse ≠ [] := by
      intro hnil
      have hdb0 : deriv b = [] := by
        unfold deriv
        rw [trim_rtrim_comm, hnil]
        rfl
      exact hdb hdb0
    refine ⟨p, q_rev.reverse, ?_⟩
    unfold deriv
    rw [List.append_assoc, hp, rtrim_append_of_ne_nil p (trim (lengths (b ++ c))) htbc_ne]
    rw [trim_rtrim_comm (lengths (b ++ c)), h_rtrim_bc]
    rw [trim_append_of_ne_nil _ _ hrb_ne]
    rw [← trim_rtrim_comm (lengths b)]
    simp [List.append_assoc]

lemma level_deriv (w : List Nat) : ∀ n : Nat, level (deriv w) n = level w (n + 1)
  | 0 => rfl
  | n + 1 => congrArg deriv (level_deriv w n)

lemma smooth_deriv {w : List Nat} (hw : Smooth w) : Smooth (deriv w) := by
  intro n
  rw [level_deriv w n]
  exact hw (n + 1)

lemma smooth_factor_level : ∀ (n : Nat) (a b c : List Nat), Smooth (a ++ b ++ c) →
    (∀ x ∈ level b n, x = 1 ∨ x = 2) ∧ ∀ k ∈ lengths (level b n), k ≤ 2
  | 0, a, b, c, hs => by
      have h0 := hs 0
      simp only [level] at h0 ⊢
      refine ⟨fun x hx => h0.1 x ?_, lengths_factor_le a b c h0.2⟩
      simp [hx]
  | n + 1, a, b, c, hs => by
      have h0 := hs 0
      simp only [level] at h0
      rcases deriv_factor a b c h0.2 with ⟨a', c', hfac⟩
      have hsd : Smooth (a' ++ deriv b ++ c') := by
        rw [← hfac]
        exact smooth_deriv hs
      have ih := smooth_factor_level n a' (deriv b) c' hsd
      rw [level_deriv b n] at ih
      exact ih

end SmoothFactorClosure

theorem OMA.solution : OMA.R_universal_gluing_smooth_words_R1.H2 := by
  intro a b c hs n
  exact SmoothFactorClosure.smooth_factor_level n a b c hs
