import OMAReductions.R_oeis_a377903_R1

namespace OMA.P_oeis_a377903_R1_H1

open OMA.S_oeis_a377903

private lemma decimal_ne_nil {x : ℕ} (hx : 0 < x) : decimal x ≠ [] := by
  unfold decimal
  simpa using Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)

private lemma decimal_head_ne_zero {x : ℕ} (hx : 0 < x) : (decimal x).head? ≠ some 0 := by
  unfold decimal
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
  intro h
  exact hlast (Option.some.inj h)

private lemma decimal_lt_ten {x d : ℕ} (hd : d ∈ decimal x) : d < 10 := by
  unfold decimal at hd
  rw [List.mem_reverse] at hd
  exact Nat.digits_lt_base (by decide) hd

private lemma ofDigits_decimal_reverse (x : ℕ) :
    Nat.ofDigits 10 (decimal x).reverse = x := by
  unfold decimal
  rw [List.reverse_reverse]
  exact Nat.ofDigits_digits 10 x

private lemma decimal_ofDigits_reverse {p : List ℕ} (hp_ne : p ≠ [])
    (hp_head : p.head? ≠ some 0) (hp_dig : ∀ d ∈ p, d < 10) :
    decimal (Nat.ofDigits 10 p.reverse) = p := by
  unfold decimal
  have hrev_ne : p.reverse ≠ [] := by simpa using hp_ne
  have hlast : ∀ h : p.reverse ≠ [], p.reverse.getLast h ≠ 0 := by
    intro h hzero
    have h1 : p.reverse.getLast? = some 0 := by rw [List.getLast?_eq_some_getLast h, hzero]
    rw [List.getLast?_reverse] at h1
    exact hp_head h1
  have hdig : ∀ d ∈ p.reverse, d < 10 := fun d hd => hp_dig d (List.mem_reverse.mp hd)
  rw [Nat.digits_ofDigits 10 (by decide) p.reverse hdig hlast, List.reverse_reverse]

private lemma ofDigits_append_ge {a b : List ℕ} :
    Nat.ofDigits 10 (a ++ b) = Nat.ofDigits 10 a + 10 ^ a.length * Nat.ofDigits 10 b := by
  induction a with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ]
    ring

private lemma pow_le_ofDigits_reverse {p : List ℕ} (hp_ne : p ≠ [])
    (hp_head : p.head? ≠ some 0) :
    10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p.reverse := by
  cases p with
  | nil => exact absurd rfl hp_ne
  | cons d t =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at hp_head
    simp only [List.length_cons, Nat.add_sub_cancel, List.reverse_cons]
    rw [ofDigits_append_ge]
    simp only [List.length_reverse, Nat.ofDigits, mul_zero, add_zero]
    have hd1 : 1 ≤ d := by omega
    calc 10 ^ t.length = 10 ^ t.length * 1 := (mul_one _).symm
      _ ≤ 10 ^ t.length * d := Nat.mul_le_mul_left _ hd1
      _ ≤ Nat.ofDigits 10 t.reverse + 10 ^ t.length * d := Nat.le_add_left _ _

private lemma sum_decimal_le (x : ℕ) : (decimal x).sum ≤ 9 * (decimal x).length := by
  have h : ∀ l : List ℕ, (∀ d ∈ l, d < 10) → l.sum ≤ 9 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons d t ih =>
      simp only [List.sum_cons, List.length_cons]
      have hd : d ≤ 9 := by have := hl d (by simp); omega
      have ht := ih (fun e he => hl e (by simp [he]))
      omega
  exact h (decimal x) (fun d hd => decimal_lt_ten hd)

private lemma decimal_length_mono {x y : ℕ} (hxy : x ≤ y) :
    (decimal x).length ≤ (decimal y).length := by
  unfold decimal
  rw [List.length_reverse, List.length_reverse]
  by_cases hx : x = 0
  · subst hx; simp
  · have hy : y ≠ 0 := by omega
    rw [Nat.length_digits 10 x (by decide) hx, Nat.length_digits 10 y (by decide) hy]
    exact Nat.add_le_add_right (Nat.log_mono_right hxy) 1

private lemma nine_mul_lt_pow (m : ℕ) (hm : 1 ≤ m) : 9 * m < 10 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have ih' := ih (by omega)
      rw [pow_succ]
      have : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by decide)
      omega

private lemma lt_ten_pow_sub_one (m : ℕ) (hm : 2 ≤ m) : m < 10 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1; decide
    · have ih' := ih (by omega)
      have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, pow_succ]
      have : 1 ≤ 10 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
      omega

private lemma decimal_length_le_of_lt_pow {n m : ℕ} (hn : n < 10 ^ m) :
    (decimal n).length ≤ m := by
  unfold decimal
  rw [List.length_reverse]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.length_digits 10 n (by decide) h0]
    have hlog : Nat.log 10 n < m := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hn
    omega

private lemma decimal_length_sum_le {x : ℕ} (hx : 0 < x) :
    (decimal (decimal x).sum).length ≤ (decimal x).length := by
  have hlen : 1 ≤ (decimal x).length := by
    have hne := decimal_ne_nil hx
    cases h : decimal x with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hsum : (decimal x).sum ≤ 9 * (decimal x).length := sum_decimal_le x
  have hlt : (decimal x).sum < 10 ^ (decimal x).length :=
    lt_of_le_of_lt hsum (nine_mul_lt_pow _ hlen)
  exact decimal_length_le_of_lt_pow hlt

private lemma decimal_repunit (n : ℕ) (hn : 0 < n) :
    decimal (Nat.ofDigits 10 (List.replicate n 1)) = List.replicate n 1 := by
  have hne : List.replicate n 1 ≠ [] := by simp [Nat.ne_of_gt hn]
  have hhead : (List.replicate n 1).head? ≠ some 0 := by
    cases n with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have hdig : ∀ d ∈ List.replicate n 1, d < 10 := by
    intro d hd
    rw [List.mem_replicate] at hd
    omega
  have hrev : (List.replicate n 1).reverse = List.replicate n 1 := List.reverse_replicate
  have h := decimal_ofDigits_reverse hne hhead hdig
  rwa [hrev] at h

private lemma canAppend_of_prefix {xs p : List ℕ}
    (hstream : xs.flatMap decimal = xs.flatMap (fun x => decimal (decimal x).sum) ++ p)
    {y : ℕ} (hy0 : 0 < y) (hy_not : y ∉ xs)
    (hr : ∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) :
    canAppend xs y = true := by
  rcases hr with ⟨r, hr_eq, hr_head⟩
  unfold canAppend
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq]
  have hterms : (xs ++ [y]).flatMap decimal =
      xs.flatMap (fun x => decimal (decimal x).sum) ++ decimal (decimal y).sum ++ (r ++ decimal y) := by
    simp [List.flatMap_append, hstream, hr_eq, List.append_assoc]
  have hsums : (xs ++ [y]).flatMap (fun x => decimal (decimal x).sum) =
      xs.flatMap (fun x => decimal (decimal x).sum) ++ decimal (decimal y).sum := by
    simp [List.flatMap_append]
  refine ⟨⟨⟨hy0, by simpa [List.contains_iff_mem] using hy_not⟩, ?_⟩, ?_⟩
  · rw [hsums, hterms]
    exact List.isPrefixOf_iff_prefix.mpr ⟨r ++ decimal y, rfl⟩
  · rw [hsums, hterms, List.drop_left]
    cases r with
    | nil =>
      simpa using decimal_head_ne_zero hy0
    | cons d r' =>
      simpa using hr_head

private lemma prefix_of_canAppend {xs p : List ℕ}
    (hstream : xs.flatMap decimal = xs.flatMap (fun x => decimal (decimal x).sum) ++ p)
    (hp_ne : p ≠ []) (hp_head : p.head? ≠ some 0) (hp_dig : ∀ d ∈ p, d < 10)
    {y : ℕ} (hca : canAppend xs y = true)
    (hlen_le : (decimal y).length ≤ Nat.ofDigits 10 p.reverse) :
    0 < y ∧ y ∉ xs ∧ ∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0 := by
  unfold canAppend at hca
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at hca
  rcases hca with ⟨⟨⟨hy0, hy_not'⟩, hpref⟩, hdrop⟩
  have hy_not : y ∉ xs := by simpa [List.contains_iff_mem] using hy_not'
  have hpref' := List.isPrefixOf_iff_prefix.mp hpref
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hstream,
    List.append_assoc] at hpref' hdrop
  rcases hpref' with ⟨rest, hrest⟩
  have hcancel : decimal (decimal y).sum ++ rest = p ++ decimal y := by
    rw [List.append_assoc] at hrest
    exact List.append_cancel_left hrest
  have hdrop_eq : (xs.flatMap (fun x => decimal (decimal x).sum) ++ (p ++ decimal y)).drop
      (xs.flatMap (fun x => decimal (decimal x).sum) ++ decimal (decimal y).sum).length = rest := by
    rw [← hrest, List.drop_left]
  rw [hdrop_eq] at hdrop
  -- Show (decimal (decimal y).sum).length ≤ p.length
  set P := Nat.ofDigits 10 p.reverse
  have hP_pos : 0 < P := by
    have h1 := pow_le_ofDigits_reverse hp_ne hp_head
    have h2 : 0 < 10 ^ (p.length - 1) := by positivity
    omega
  have hsum_le : (decimal y).sum ≤ 9 * P := by
    exact (sum_decimal_le y).trans (Nat.mul_le_mul_left 9 hlen_le)
  have hlen_sum_le : (decimal (decimal y).sum).length ≤ p.length := by
    by_contra hlt
    push Not at hlt
    -- Then p is a proper prefix of decimal (decimal y).sum
    have hpre_p : p <+: decimal (decimal y).sum := by
      have htake := congrArg (List.take p.length) hcancel
      rw [List.take_left, List.take_append_of_le_length (by omega)] at htake
      exact ⟨(decimal (decimal y).sum).drop p.length, by nth_rewrite 1 [← htake]; exact List.take_append_drop _ _⟩
    rcases hpre_p with ⟨q, hq⟩
    have hq_len : 1 ≤ q.length := by
      have := congrArg List.length hq
      simp only [List.length_append] at this
      omega
    have hval : (decimal y).sum = Nat.ofDigits 10 q.reverse + 10 ^ q.length * P := by
      have h1 := ofDigits_decimal_reverse (decimal y).sum
      rw [← hq, List.reverse_append, ofDigits_append_ge, List.length_reverse] at h1
      exact h1.symm
    have h10 : 10 ^ 1 ≤ 10 ^ q.length := Nat.pow_le_pow_right (by decide) hq_len
    have hge : 10 * P ≤ (decimal y).sum := by
      calc 10 * P = 10 ^ 1 * P := by ring
        _ ≤ 10 ^ q.length * P := Nat.mul_le_mul_right P h10
        _ ≤ Nat.ofDigits 10 q.reverse + 10 ^ q.length * P := Nat.le_add_left _ _
        _ = (decimal y).sum := hval.symm
    omega
  -- Hence decimal (decimal y).sum is a prefix of p
  set r := p.drop (decimal (decimal y).sum).length
  have hp_eq : p = decimal (decimal y).sum ++ r := by
    have htake := congrArg (List.take (decimal (decimal y).sum).length) hcancel
    rw [List.take_left, List.take_append_of_le_length hlen_sum_le] at htake
    rw [htake, List.take_append_drop]
  have hrest_eq : rest = r ++ decimal y := by
    rw [hp_eq, List.append_assoc] at hcancel
    exact List.append_cancel_left hcancel
  have hr_head : r.head? ≠ some 0 := by
    cases hr_cases : r with
    | nil => simp
    | cons d r' =>
      rw [hrest_eq, hr_cases] at hdrop
      simpa using hdrop
  exact ⟨hy0, hy_not, r, hp_eq, hr_head⟩

end OMA.P_oeis_a377903_R1_H1

theorem OMA.solution : OMA.R_oeis_a377903_R1.H1 := by
  open OMA.S_oeis_a377903 OMA.P_oeis_a377903_R1_H1 in
  intro xs p ⟨hstream, hplen, hphead, hpdig, hbound⟩
  set P := Nat.ofDigits 10 p.reverse
  have hp_ne : p ≠ [] := by
    intro h; rw [h] at hplen; simp at hplen
  have hP_ge : 10 ^ (p.length - 1) ≤ P := pow_le_ofDigits_reverse hp_ne hphead
  have hP_pos : 0 < P := by
    have : 0 < 10 ^ (p.length - 1) := by positivity
    omega
  have hdecP : decimal P = p := decimal_ofDigits_reverse hp_ne hphead hpdig
  -- Construct repunit witness R = 111...1 (P ones)
  set R := Nat.ofDigits 10 (List.replicate P 1)
  have hdecR : decimal R = List.replicate P 1 := decimal_repunit P hP_pos
  have hR_len : (decimal R).length = P := by rw [hdecR, List.length_replicate]
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    rw [hR0] at hR_len
    simp [decimal] at hR_len
    omega
  have hR_sum : (decimal R).sum = P := by
    rw [hdecR, List.sum_replicate, smul_eq_mul, mul_one]
  have hR_not : R ∉ xs := by
    intro hmem
    have hlt := hbound R hmem
    rw [hR_len] at hlt
    omega
  have hR_ca : canAppend xs R = true := by
    apply canAppend_of_prefix hstream hR_pos hR_not
    refine ⟨[], ?_, by simp⟩
    rw [hR_sum, hdecP, List.append_nil]
  -- Let x = sInf {y | canAppend xs y = true}
  set x := sInf {y | canAppend xs y = true}
  have hx_ca : canAppend xs x = true :=
    Nat.sInf_mem (s := {y | canAppend xs y = true}) ⟨R, hR_ca⟩
  have hx_le_R : x ≤ R := Nat.sInf_le hR_ca
  have hx_len_le : (decimal x).length ≤ P := by
    exact (decimal_length_mono hx_le_R).trans_eq hR_len
  obtain ⟨hx_pos, hx_not, r, hr_eq, hr_head⟩ :=
    prefix_of_canAppend hstream hp_ne hphead hpdig hx_ca hx_len_le
  have hr_drop : p.drop (decimal (decimal x).sum).length = r := by
    rw [hr_eq, List.drop_left]
  -- Part 1: IsLeast {y | eligible xs p y} x
  have hleast : IsLeast
      {y | 0 < y ∧ y ∉ xs ∧ (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ xs} x := by
    constructor
    · refine ⟨hx_pos, hx_not, ⟨r, hr_eq, hr_head⟩, ?_⟩
      intro z hz_pos hz_lt hz_sum
      by_contra hz_not
      have hz_ca : canAppend xs z = true :=
        canAppend_of_prefix hstream hz_pos hz_not ⟨r, by rw [hz_sum]; exact hr_eq, hr_head⟩
      have hxz : x ≤ z := Nat.sInf_le hz_ca
      omega
    · intro y ⟨hy_pos, hy_not, hy_pre, _⟩
      have hy_ca : canAppend xs y = true := canAppend_of_prefix hstream hy_pos hy_not hy_pre
      exact Nat.sInf_le hy_ca
  -- Part 3: good (xs ++ [x]) (p.drop (decimal (decimal x).sum).length ++ decimal x)
  have hgood' :
      (xs ++ [x]).flatMap decimal =
        (xs ++ [x]).flatMap (fun y => decimal (decimal y).sum) ++
          (p.drop (decimal (decimal x).sum).length ++ decimal x) ∧
      2 ≤ (p.drop (decimal (decimal x).sum).length ++ decimal x).length ∧
      (p.drop (decimal (decimal x).sum).length ++ decimal x).head? ≠ some 0 ∧
      (∀ d ∈ p.drop (decimal (decimal x).sum).length ++ decimal x, d < 10) ∧
      ∀ y ∈ xs ++ [x], (decimal y).length <
        10 ^ ((p.drop (decimal (decimal x).sum).length ++ decimal x).length - 1) := by
    rw [hr_drop]
    have hkx : (decimal (decimal x).sum).length ≤ (decimal x).length :=
      decimal_length_sum_le hx_pos
    have hplen_eq : p.length = (decimal (decimal x).sum).length + r.length := by
      rw [hr_eq, List.length_append]
    have hp'_ge_p : p.length ≤ (r ++ decimal x).length := by
      rw [List.length_append]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hstream, hr_eq, List.append_assoc]
    · exact hplen.trans hp'_ge_p
    · cases hr_cases : r with
      | nil => simpa using decimal_head_ne_zero hx_pos
      | cons d r' =>
        rw [hr_cases] at hr_head
        simpa using hr_head
    · intro d hd
      rcases List.mem_append.mp hd with hdr | hdx
      · exact hpdig d (by rw [hr_eq]; exact List.mem_append_right _ hdr)
      · exact decimal_lt_ten hdx
    · intro y hy
      rcases List.mem_append.mp hy with hyx | hy_eq
      · have h1 := hbound y hyx
        have h2 : 10 ^ (p.length - 1) ≤ 10 ^ ((r ++ decimal x).length - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_lt_of_le h1 h2
      · simp only [List.mem_singleton] at hy_eq
        subst hy_eq
        by_cases hm1 : (decimal x).length ≤ 1
        · have h10 : 10 ^ 1 ≤ 10 ^ ((r ++ decimal x).length - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hlt := lt_ten_pow_sub_one (decimal x).length (by omega)
          have hpow : 10 ^ ((decimal x).length - 1) ≤ 10 ^ ((r ++ decimal x).length - 1) :=
            Nat.pow_le_pow_right (by decide) (by rw [List.length_append]; omega)
          exact lt_of_lt_of_le hlt hpow
  exact ⟨hleast, hx_len_le, hgood'⟩
