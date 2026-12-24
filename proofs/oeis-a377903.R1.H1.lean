import OMAReductions.R_oeis_a377903_R1

namespace OMA.Proof_oeis_a377903_R1_H1

open OMA.S_oeis_a377903

private lemma nine_mul_lt_ten_pow (t : ℕ) (ht : 1 ≤ t) : 9 * t < 10 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    rw [pow_succ]
    omega

private lemma decimal_lt_ten (x d : ℕ) (hd : d ∈ decimal x) : d < 10 := by
  unfold decimal at hd
  exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma decimal_head_ne_zero (x : ℕ) : (decimal x).head? ≠ some 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [decimal]
  · unfold decimal
    have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
    intro h
    exact Nat.getLast_digit_ne_zero 10 hx (Option.some.inj h)

private lemma decimal_ne_nil_of_pos {x : ℕ} (hx : 0 < x) : decimal x ≠ [] := by
  unfold decimal
  simp [Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)]

private lemma pos_of_decimal_ne_nil {x : ℕ} (h : decimal x ≠ []) : 0 < x := by
  by_contra hx
  have hx0 : x = 0 := by omega
  subst hx0
  exact h (by simp [decimal])

private lemma decimal_ofDigits_reverse (l : List ℕ) (hlt : ∀ d ∈ l, d < 10)
    (hhead : l.head? ≠ some 0) : decimal (Nat.ofDigits 10 l.reverse) = l := by
  unfold decimal
  have hdig : Nat.digits 10 (Nat.ofDigits 10 l.reverse) = l.reverse := by
    apply Nat.digits_ofDigits 10 (by norm_num) l.reverse
    · intro d hd
      exact hlt d (List.mem_reverse.mp hd)
    · intro hne hzero
      have h1 : l.reverse.getLast? = some (l.reverse.getLast hne) :=
        List.getLast?_eq_some_getLast hne
      rw [List.getLast?_reverse, hzero] at h1
      exact hhead h1
  rw [hdig, List.reverse_reverse]

private lemma ofDigits_append (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp
  | cons d t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ']
    ring

private lemma ofDigits_decimal_reverse (x : ℕ) : Nat.ofDigits 10 (decimal x).reverse = x := by
  simp [decimal, Nat.ofDigits_digits]

private lemma ten_pow_le_of_pos {x : ℕ} (hx : 0 < x) : 10 ^ ((decimal x).length - 1) ≤ x := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)
  have hlen : 1 ≤ (Nat.digits 10 x).length :=
    Nat.pos_of_ne_zero (by simpa [List.length_eq_zero_iff] using hne)
  have h := Nat.base_pow_length_digits_le 10 x (by norm_num) (Nat.ne_of_gt hx)
  have hpow : 10 ^ (Nat.digits 10 x).length = 10 * 10 ^ ((Nat.digits 10 x).length - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hlen]
  unfold decimal
  rw [List.length_reverse]
  omega

private lemma lt_ten_pow_decimal_length (x : ℕ) : x < 10 ^ (decimal x).length := by
  unfold decimal
  rw [List.length_reverse]
  exact Nat.lt_base_pow_length_digits (by norm_num)

private lemma decimal_length_mono {x y : ℕ} (h : x ≤ y) :
    (decimal x).length ≤ (decimal y).length := by
  by_contra hlt
  have hlt' : (decimal y).length < (decimal x).length := Nat.lt_of_not_ge hlt
  have hxne : decimal x ≠ [] := by
    intro hemp
    rw [hemp] at hlt'
    simp at hlt'
  have hxpos : 0 < x := pos_of_decimal_ne_nil hxne
  have h1 : 10 ^ ((decimal x).length - 1) ≤ x := ten_pow_le_of_pos hxpos
  have h2 : y < 10 ^ (decimal y).length := lt_ten_pow_decimal_length y
  have h3 : 10 ^ (decimal y).length ≤ 10 ^ ((decimal x).length - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma sum_le_nine_mul_length (l : List ℕ) (hlt : ∀ d ∈ l, d < 10) :
    l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons d t ih =>
    have hd : d < 10 := hlt d (by simp)
    have ht : t.sum ≤ 9 * t.length := ih (fun a ha => hlt a (by simp [ha]))
    simp only [List.sum_cons, List.length_cons]
    omega

private lemma ds_pos_of_pos {x : ℕ} (hx : 0 < x) : 0 < (decimal x).sum := by
  have hne : decimal x ≠ [] := decimal_ne_nil_of_pos hx
  cases hdec : decimal x with
  | nil => exact absurd hdec hne
  | cons d t =>
    have hd0 : d ≠ 0 := by
      intro h0
      apply decimal_head_ne_zero x
      simp [hdec, h0]
    simp only [List.sum_cons]
    omega

private lemma ten_mul_ofDigits_le_of_decimal_eq_append {n : ℕ} {p q : List ℕ}
    (h : decimal n = p ++ q) (hq : q ≠ []) :
    10 * Nat.ofDigits 10 p.reverse ≤ n := by
  have hn : n = Nat.ofDigits 10 (decimal n).reverse := (ofDigits_decimal_reverse n).symm
  rw [h, List.reverse_append, ofDigits_append] at hn
  have hqlen : 1 ≤ q.reverse.length := by
    rw [List.length_reverse]
    exact Nat.pos_of_ne_zero (by simpa [List.length_eq_zero_iff] using hq)
  have h10 : 10 ≤ 10 ^ q.reverse.length := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ q.reverse.length := Nat.pow_le_pow_right (by norm_num) hqlen
  have hmul : 10 * Nat.ofDigits 10 p.reverse ≤
      10 ^ q.reverse.length * Nat.ofDigits 10 p.reverse :=
    Nat.mul_le_mul_right _ h10
  omega

private lemma head_append_ne_zero {r s : List ℕ} (hr : r.head? ≠ some 0)
    (hs : s.head? ≠ some 0) : (r ++ s).head? ≠ some 0 := by
  cases r with
  | nil => simpa using hs
  | cons a t => simpa using hr

private lemma head_ne_zero_of_append {r s : List ℕ} (h : (r ++ s).head? ≠ some 0) :
    r.head? ≠ some 0 := by
  cases r with
  | nil => simp
  | cons a t => simpa using h

private lemma canAppend_iff {xs p : List ℕ}
    (hflat : xs.flatMap decimal = xs.flatMap (fun y => decimal (decimal y).sum) ++ p) (y : ℕ) :
    canAppend xs y = true ↔
      0 < y ∧ y ∉ xs ∧
      decimal (decimal y).sum <+: p ++ decimal y ∧
      ((p ++ decimal y).drop (decimal (decimal y).sum).length).head? ≠ some 0 := by
  unfold canAppend
  dsimp only
  set S := xs.flatMap (fun z => decimal (decimal z).sum)
  have hterms : (xs ++ [y]).flatMap decimal = S ++ (p ++ decimal y) := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hflat, List.append_assoc]
  have hsums : (xs ++ [y]).flatMap (fun z => decimal (decimal z).sum) =
      S ++ decimal (decimal y).sum := by
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, S]
  rw [hterms, hsums]
  have hdrop : (S ++ (p ++ decimal y)).drop (S ++ decimal (decimal y).sum).length =
      (p ++ decimal y).drop (decimal (decimal y).sum).length := by
    rw [List.length_append, ← List.drop_drop, List.drop_left]
  rw [hdrop]
  have hcont : xs.contains y = false ↔ y ∉ xs := by simp
  have hpref_iff : S ++ decimal (decimal y).sum <+: S ++ (p ++ decimal y) ↔
      decimal (decimal y).sum <+: p ++ decimal y := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [List.append_assoc] using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [List.append_assoc] using congrArg (S ++ ·) ht⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hcont,
    List.isPrefixOf_iff_prefix, hpref_iff, bne_iff_ne, ne_eq, and_assoc]

end OMA.Proof_oeis_a377903_R1_H1

theorem OMA.solution : OMA.R_oeis_a377903_R1.H1 := by
  open OMA.S_oeis_a377903 OMA.Proof_oeis_a377903_R1_H1 in
  intro xs p hgood
  rcases hgood with ⟨hflat, hp_len, hp_head, hp_lt, hxs_len⟩
  set ds : ℕ → ℕ := fun y => (decimal y).sum
  set V : ℕ := Nat.ofDigits 10 p.reverse
  have hdecV : decimal V = p := decimal_ofDigits_reverse p hp_lt hp_head
  have hV_pos : 0 < V := by
    apply pos_of_decimal_ne_nil
    rw [hdecV]
    intro hp0
    rw [hp0] at hp_len
    simp at hp_len
  have hV_ge : 10 ^ (p.length - 1) ≤ V := by
    have h := ten_pow_le_of_pos hV_pos
    rwa [hdecV] at h
  -- Construct the repunit R with V ones.
  set rep : List ℕ := List.replicate V 1
  have hrep_lt : ∀ d ∈ rep, d < 10 := by
    intro d hd
    have hd1 : d = 1 := List.eq_of_mem_replicate hd
    omega
  have hrep_head : rep.head? ≠ some 0 := by
    cases hV : V with
    | zero => omega
    | succ k => simp [rep, hV, List.replicate_succ]
  set R : ℕ := Nat.ofDigits 10 rep.reverse
  have hdecR : decimal R = rep := decimal_ofDigits_reverse rep hrep_lt hrep_head
  have hR_len : (decimal R).length = V := by
    simp [hdecR, rep]
  have hR_pos : 0 < R := by
    apply pos_of_decimal_ne_nil
    rw [hdecR]
    simp [rep, Nat.ne_of_gt hV_pos]
  have hdsR : (decimal R).sum = V := by
    simp [hdecR, rep]
  have hR_notMem : R ∉ xs := by
    intro hmem
    have hlt := hxs_len R hmem
    omega
  have hcanR : canAppend xs R = true := by
    rw [canAppend_iff hflat R]
    refine ⟨hR_pos, hR_notMem, ?_, ?_⟩
    · rw [hdsR, hdecV]
      exact List.prefix_append p (decimal R)
    · rw [hdsR, hdecV, List.drop_left]
      exact decimal_head_ne_zero R
  -- Let x be the sInf of admissible extensions.
  set x : ℕ := sInf {y | canAppend xs y = true}
  have hx_le_R : x ≤ R := Nat.sInf_le hcanR
  have hx_can : canAppend xs x = true :=
    Nat.sInf_mem (s := {y | canAppend xs y = true}) ⟨R, hcanR⟩
  have hx_len_le_V : (decimal x).length ≤ V := by
    calc (decimal x).length ≤ (decimal R).length := decimal_length_mono hx_le_R
      _ = V := hR_len
  -- Sufficient condition for canAppend from a valid prefix split of p.
  have hcan_of_prefix : ∀ y, 0 < y → y ∉ xs →
      (∃ r, p = decimal (ds y) ++ r ∧ r.head? ≠ some 0) → canAppend xs y = true := by
    intro y hy_pos hy_notMem ⟨r, hp_eq, hr_head⟩
    rw [canAppend_iff hflat y]
    refine ⟨hy_pos, hy_notMem, ?_, ?_⟩
    · rw [hp_eq, List.append_assoc]
      exact List.prefix_append _ _
    · rw [hp_eq, List.append_assoc, List.drop_left]
      exact head_append_ne_zero hr_head (decimal_head_ne_zero y)
  -- No-lookahead lemma for any admissible y ≤ R.
  have hno_lookahead : ∀ y, y ≤ R → canAppend xs y = true →
      ∃ r, p = decimal (ds y) ++ r ∧ r.head? ≠ some 0 := by
    intro y hy_le hcan
    rw [canAppend_iff hflat y] at hcan
    rcases hcan with ⟨_, _, hpref, hdrop⟩
    rcases hpref with ⟨t, ht⟩
    have hsplit := List.append_eq_append_iff.mp ht
    rcases hsplit with ⟨r, hp_eq, _⟩ | ⟨q, hdy_eq, _⟩
    · refine ⟨r, hp_eq, ?_⟩
      rw [hp_eq, List.append_assoc, List.drop_left] at hdrop
      exact head_ne_zero_of_append hdrop
    · by_cases hq : q = []
      · subst hq
        refine ⟨[], by simpa using hdy_eq.symm, by simp⟩
      · exfalso
        have hds_ge : 10 * V ≤ ds y := ten_mul_ofDigits_le_of_decimal_eq_append hdy_eq hq
        have hylen : (decimal y).length ≤ V := by
          calc (decimal y).length ≤ (decimal R).length := decimal_length_mono hy_le
            _ = V := hR_len
        have hds_le : ds y ≤ 9 * (decimal y).length :=
          sum_le_nine_mul_length (decimal y) (decimal_lt_ten y)
        omega
  -- Extract the prefix split for x.
  have hx_can' := hx_can
  rw [canAppend_iff hflat x] at hx_can'
  rcases hx_can' with ⟨hx_pos, hx_notMem, _, _⟩
  obtain ⟨r, hp_eq, hr_head⟩ := hno_lookahead x hx_le_R hx_can
  -- Prove the three conjuncts of H1.
  refine ⟨?_, hx_len_le_V, ?_⟩
  · -- Part 1: IsLeast {y | eligible xs p y} x
    refine ⟨?_, ?_⟩
    · refine ⟨hx_pos, hx_notMem, ⟨r, hp_eq, hr_head⟩, ?_⟩
      intro y hy_pos hy_lt hds_eq
      by_contra hy_notMem
      have hcan_y : canAppend xs y = true :=
        hcan_of_prefix y hy_pos hy_notMem ⟨r, by simpa [hds_eq] using hp_eq, hr_head⟩
      have hx_le_y : x ≤ y := Nat.sInf_le hcan_y
      omega
    · intro y hy_elig
      rcases hy_elig with ⟨hy_pos, hy_notMem, hpref_y, _⟩
      exact Nat.sInf_le (hcan_of_prefix y hy_pos hy_notMem hpref_y)
  · -- Part 3: good (xs ++ [x]) (p.drop (decimal (ds x)).length ++ decimal x)
    have hdrop_eq : p.drop (decimal (ds x)).length = r := by
      rw [hp_eq, List.drop_left]
    rw [hdrop_eq]
    set p' : List ℕ := r ++ decimal x
    -- Length inequalities: k ≤ m, L ≤ p'.length, m ≤ p'.length.
    set L := p.length
    set k := (decimal (ds x)).length
    set m := (decimal x).length
    have hL_eq : L = k + r.length := by
      simp [L, k, hp_eq]
    have hp'_len_eq : p'.length = r.length + m := by
      simp [p', m]
    have hm_pos : 1 ≤ m := by
      exact Nat.pos_of_ne_zero (by simpa [m, List.length_eq_zero_iff] using decimal_ne_nil_of_pos hx_pos)
    have hdsx_pos : 0 < ds x := ds_pos_of_pos hx_pos
    have hk_le_m : k ≤ m := by
      by_cases hk1 : k ≤ 1
      · omega
      · have hk2 : 1 ≤ k - 1 := by omega
        have h1 : 9 * (k - 1) < 10 ^ (k - 1) := nine_mul_lt_ten_pow (k - 1) hk2
        have h2 : 10 ^ (k - 1) ≤ ds x := ten_pow_le_of_pos hdsx_pos
        have h3 : ds x ≤ 9 * m := sum_le_nine_mul_length (decimal x) (decimal_lt_ten x)
        omega
    have hL_le_p' : L ≤ p'.length := by omega
    have hp'_ge2 : 2 ≤ p'.length := by omega
    refine ⟨?_, hp'_ge2, ?_, ?_, ?_⟩
    · -- flatMap equation
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hflat, hp_eq, p', List.append_assoc]
    · -- p'.head? ≠ some 0
      exact head_append_ne_zero hr_head (decimal_head_ne_zero x)
    · -- ∀ d ∈ p', d < 10
      intro d hd
      rcases List.mem_append.mp hd with hdr | hdx
      · exact hp_lt d (by rw [hp_eq]; exact List.mem_append_right _ hdr)
      · exact decimal_lt_ten x d hdx
    · -- ∀ y ∈ xs ++ [x], (decimal y).length < 10 ^ (p'.length - 1)
      intro y hy
      rcases List.mem_append.mp hy with hy_xs | hy_x
      · have h1 : (decimal y).length < 10 ^ (L - 1) := hxs_len y hy_xs
        have h2 : 10 ^ (L - 1) ≤ 10 ^ (p'.length - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hy_eq : y = x := List.mem_singleton.mp hy_x
        subst hy_eq
        by_cases hm1 : m = 1
        · have h10 : 10 ^ 1 ≤ 10 ^ (p'.length - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          change m < 10 ^ (p'.length - 1)
          omega
        · have hm2 : 1 ≤ m - 1 := by omega
          have h1 : 9 * (m - 1) < 10 ^ (m - 1) := nine_mul_lt_ten_pow (m - 1) hm2
          have h2 : 10 ^ (m - 1) ≤ 10 ^ (p'.length - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          change m < 10 ^ (p'.length - 1)
          omega
