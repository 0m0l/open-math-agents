import OMAStatements.S_mo_221633

open Polynomial
open scoped BigOperators

namespace OMA.S_mo_221633
noncomputable section

/-! Conjunct 1: Karatsuba decoding and operation count -/

theorem decode_zip_add (h : ℕ) : ∀ (a b : Coeffs h),
    decode h (zipCoeffs (·+·) h a b) = decode h a + decode h b := by
  induction h with
  | zero => intro a b; simp only [decode, zipCoeffs]; exact C_add
  | succ h ih =>
    intro a b
    simp only [decode, zipCoeffs, ih]
    ring

theorem decode_zip_sub (h : ℕ) : ∀ (a b : Coeffs h),
    decode h (zipCoeffs (·-·) h a b) = decode h a - decode h b := by
  induction h with
  | zero => intro a b; simp only [decode, zipCoeffs]; exact C_sub
  | succ h ih =>
    intro a b
    simp only [decode, zipCoeffs, ih]
    ring

theorem c1_karatsuba : ∀ (h : ℕ) (a b : Coeffs h),
      decode (h+1) (multiply h a b).1 = decode h a * decode h b ∧
      (multiply h a b).2 + 8*2^h = 9*3^h := by
  intro h
  induction h with
  | zero =>
    intro a b
    refine ⟨?_, ?_⟩
    · simp only [multiply, decode, pow_zero, pow_one, map_zero, mul_zero, add_zero]
      exact C_mul
    · simp [multiply]
  | succ h ih =>
    intro a b
    obtain ⟨e1, n1⟩ := ih a.1 b.1
    obtain ⟨e2, n2⟩ := ih a.2 b.2
    obtain ⟨e3, n3⟩ := ih (zipCoeffs (·+·) h a.1 a.2) (zipCoeffs (·+·) h b.1 b.2)
    refine ⟨?_, ?_⟩
    · simp only [decode, decode_zip_add] at e1 e2 e3
      simp only [multiply, decode, zipCoeffs, decode_zip_add, decode_zip_sub]
      have hY : (X : Poly)^(2^(h+1)) = X^(2^h) * X^(2^h) := by
        rw [← pow_add, pow_succ, mul_two]
      rw [hY]
      rw [show (decode h a.1 + X^(2^h) * decode h a.2) * (decode h b.1 + X^(2^h) * decode h b.2)
          = decode h a.1 * decode h b.1 + X^(2^h) * ((decode h a.1 + decode h a.2) *
            (decode h b.1 + decode h b.2) - decode h a.1 * decode h b.1 - decode h a.2 * decode h b.2)
            + X^(2^h) * X^(2^h) * (decode h a.2 * decode h b.2) by ring]
      rw [← e1, ← e2, ← e3]
      ring
    · simp only [multiply]
      have h2 : 2^(h+1) = 2 * 2^h := by ring
      have h3 : 3^(h+1) = 3 * 3^h := by ring
      rw [h2, h3]
      omega

/-! Conjunct 2 helpers -/

/-- Decoding a packed coefficient function gives the truncated polynomial. -/
theorem decode_pack (h : ℕ) : ∀ (f : ℕ → ℝ),
    decode h (pack h f) = ∑ i ∈ Finset.range (2^h), monomial i (f i) := by
  induction h with
  | zero =>
      intro f
      simp [decode, pack]
  | succ h ih =>
      intro f
      simp only [pack, decode]
      rw [ih, ih, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.X_pow_mul_monomial, Nat.add_comm i (2 ^ h)]

namespace CodexW21963

theorem packed_eq (h : ℕ) (p : Poly)
    (hz : ∀ n, 2^h ≤ n → p.coeff n = 0) :
    decode h (pack h p.coeff) = p := by
  rw [decode_pack]
  ext n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n < 2^h
  · simp [hn]
  · simp [hn, hz n (Nat.le_of_not_gt hn)]

theorem group_zero (N : ℕ) (g : List ℕ)
    (hg : ∀ i ∈ g, i < N) (n : ℕ) (hn : N ≤ n) :
    (groupPoly g).coeff n = 0 := by
  induction g with
  | nil => simp [groupPoly]
  | cons i g ih =>
    have hi : n ≠ i := by
      have := hg i (by simp)
      omega
    have ht : ∀ j ∈ g, j < N := by
      intro j hj
      exact hg j (by simp [hj])
    simpa [groupPoly, Polynomial.coeff_X_pow, hi] using ih ht

theorem weight_coeff (k q : ℕ) (w : ℕ → ℝ) :
    (weightPoly k w).coeff q = if q < k then w (k-1-q) else 0 := by
  simp [weightPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

theorem product_coeff (k t : ℕ) (w : ℕ → ℝ) (g : List ℕ) (hk : 0 < k) :
    (groupPoly g * weightPoly k w).coeff (t+k-1) = mass (charge k t w) g := by
  induction g with
  | nil => simp [groupPoly, mass]
  | cons i g ih =>
    have hi : (X^i * weightPoly k w).coeff (t+k-1) = charge k t w i := by
      rw [Polynomial.coeff_X_pow_mul', weight_coeff]
      unfold charge
      by_cases hw : t ≤ i ∧ i < t+k
      · have ha : i ≤ t+k-1 := by omega
        have hb : t+k-1-i < k := by omega
        have hc : k-1-(t+k-1-i) = i-t := by omega
        simp [hw, ha, hb, hc]
      · by_cases ha : i ≤ t+k-1
        · have hb : ¬ t+k-1-i < k := by omega
          simp [hw, ha, hb]
        · simp [hw, ha]
    change ((X^i + groupPoly g) * weightPoly k w).coeff (t+k-1) =
      charge k t w i + mass (charge k t w) g
    rw [add_mul, Polynomial.coeff_add, hi, ih]

end CodexW21963

/-- The table entry at position t+k-1 is the window mass of the group. -/
theorem table_coeff (d k t : ℕ) (w : ℕ → ℝ) (g : List ℕ) (hk0 : 0 < k) (hk : k ≤ 4^d)
    (hg : ∀ i ∈ g, i < 2*4^d) :
    (groupTable (2*d+1) k w g).coeff (t+k-1) = mass (charge k t w) g := by
  have hp : (2:ℕ)^(2*d+1) = 2*4^d := by
    rw [pow_add, pow_mul]
    simp [Nat.mul_comm]
  have hg' : decode (2*d+1) (pack (2*d+1) (groupPoly g).coeff) = groupPoly g := by
    apply CodexW21963.packed_eq
    intro n hn
    apply CodexW21963.group_zero (2*4^d) g hg n
    simpa [hp] using hn
  have hw : decode (2*d+1) (pack (2*d+1) (weightPoly k w).coeff) = weightPoly k w := by
    apply CodexW21963.packed_eq
    intro n hn
    rw [CodexW21963.weight_coeff]
    have hn' : 2*4^d ≤ n := by simpa [hp] using hn
    have hnk : ¬ n < k := by omega
    simp [hnk]
  unfold groupTable
  rw [(c1_karatsuba _ _ _).1, hg', hw]
  exact CodexW21963.product_coeff k t w g hk0

/-- Scanning one group finds the first occurrence whose cumulative mass reaches the target. -/
theorem scan_spec (f : ℕ → ℝ) : ∀ (g : List ℕ) (target : ℝ),
    (∀ i ∈ g, 0 ≤ f i) → 0 < target → target ≤ mass f g →
    ∃ i pre suf, g = pre ++ i :: suf ∧ (scan f g target).1 = some i ∧
      mass f pre < target ∧ target ≤ mass f pre + f i ∧ (scan f g target).2 ≤ g.length := by
  intro g
  induction g with
  | nil =>
      intro target hf ht hm
      simp only [mass, List.map_nil, List.sum_nil] at hm
      linarith
  | cons j g ih =>
      intro target hf ht hm
      by_cases hj : target ≤ f j
      · refine ⟨j, [], g, rfl, ?_, ?_, ?_, ?_⟩
        · simp [scan, hj]
        · simpa [mass] using ht
        · simpa [mass] using hj
        · simp [scan, hj]
      · have hpos : 0 < target - f j := by linarith
        have hmass : target - f j ≤ mass f g := by
          simp only [mass, List.map_cons, List.sum_cons] at hm ⊢
          linarith
        have htail : ∀ i ∈ g, 0 ≤ f i := by
          intro i hi
          exact hf i (List.mem_cons_of_mem j hi)
        obtain ⟨i, pre, suf, heq, hscan, hpre, hreach, hcount⟩ :=
          ih (target - f j) htail hpos hmass
        refine ⟨i, j :: pre, suf, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.cons_append, heq]
        · simpa only [scan, if_neg hj] using hscan
        · simp only [mass, List.map_cons, List.sum_cons] at hpre ⊢
          linarith
        · simp only [mass, List.map_cons, List.sum_cons] at hreach ⊢
          linarith
        · simpa only [scan, if_neg hj, List.length_cons] using
            Nat.add_le_add_right hcount 1

/-- Group selection followed by a scan finds the first occurrence of the flattened list whose
cumulative mass reaches the target. -/
theorem chooseGroup_spec (f : ℕ → ℝ) (table : List ℕ → ℝ) (W : ℕ) :
    ∀ (gs : List (List ℕ)) (target : ℝ),
    (∀ g ∈ gs, table g = mass f g) → (∀ g ∈ gs, ∀ i ∈ g, 0 ≤ f i) →
    (∀ g ∈ gs, g.length ≤ W) → 0 < target → target ≤ mass f gs.flatten →
    ∃ i pre suf, gs.flatten = pre ++ i :: suf ∧ (chooseGroup f table gs target).1 = some i ∧
      mass f pre < target ∧ target ≤ mass f pre + f i ∧
      (chooseGroup f table gs target).2 ≤ gs.length + W := by
  have hadd (a b : List ℕ) : mass f (a ++ b) = mass f a + mass f b := by
    simp [mass, List.map_append, List.sum_append]
  intro gs
  induction gs with
  | nil =>
      intro target ht hf hw hpos hbound
      simp [mass] at hbound
      linarith
  | cons g gs ih =>
      intro target ht hf hw hpos hbound
      have hg : table g = mass f g := ht g (by simp)
      have hfg : ∀ i ∈ g, 0 ≤ f i := hf g (by simp)
      have hwg : g.length ≤ W := hw g (by simp)
      by_cases htarget : target ≤ table g
      · obtain ⟨i, pre, suf, heq, hscan, hlt, hle, hcount⟩ :=
          scan_spec f g target hfg hpos (by simpa [hg] using htarget)
        refine ⟨i, pre, suf ++ gs.flatten, ?_, ?_, hlt, hle, ?_⟩
        · simp only [List.flatten_cons, heq, List.append_assoc, List.cons_append]
        · simpa only [chooseGroup, if_pos htarget] using hscan
        · simp only [chooseGroup, if_pos htarget, List.length_cons]
          omega
      · have hpos' : 0 < target - table g := by linarith
        have hbound' : target - table g ≤ mass f gs.flatten := by
          rw [List.flatten_cons, hadd] at hbound
          linarith
        obtain ⟨i, pre, suf, heq, hchoose, hlt, hle, hcount⟩ :=
          ih (target - table g)
            (fun a ha => ht a (by simp [ha]))
            (fun a ha => hf a (by simp [ha]))
            (fun a ha => hw a (by simp [ha])) hpos' hbound'
        refine ⟨i, g ++ pre, suf, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatten_cons, heq, List.append_assoc]
        · simpa only [chooseGroup, if_neg htarget] using hchoose
        · rw [hadd]
          linarith
        · rw [hadd]
          linarith
        · simp only [chooseGroup, if_neg htarget, List.length_cons]
          omega

theorem buckets_flatten : ∀ (c w : ℕ) (xs : List ℕ), xs.length ≤ c * w →
    (buckets c w xs).flatten = xs := by
  intro c
  induction c with
  | zero =>
    intro w xs hx
    simp at hx
    subst hx
    simp [buckets]
  | succ c ih =>
    intro w xs hx
    simp only [buckets, List.flatten_cons]
    rw [ih w (xs.drop w) (by simp; rw [Nat.succ_mul] at hx; omega)]
    exact List.take_append_drop w xs

theorem buckets_length_le : ∀ (c w : ℕ) (xs : List ℕ), ∀ g ∈ buckets c w xs, g.length ≤ w := by
  intro c
  induction c with
  | zero => intro w xs g hg; simp [buckets] at hg
  | succ c ih =>
    intro w xs g hg
    simp only [buckets, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp
    · exact ih w _ g hg

theorem buckets_length : ∀ (c w : ℕ) (xs : List ℕ), (buckets c w xs).length = c := by
  intro c
  induction c with
  | zero => intro w xs; simp [buckets]
  | succ c ih => intro w xs; simp [buckets, ih]

theorem mass_charge_range (k t m : ℕ) (w : ℕ → ℝ) (hm : t + k ≤ m) :
    mass (charge k t w) (List.range m) = ∑ j ∈ Finset.range k, w j := by
  have hr : ∀ n : ℕ, mass (charge k t w) (List.range n) = ∑ i ∈ Finset.range n, charge k t w i := by
    intro n
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [List.range_succ, Finset.sum_range_succ, ← ih]
      simp [mass]
  rw [hr]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range t, charge k t w i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [charge]
      rw [if_neg (by omega)]
  have h2 : ∑ j ∈ Finset.range e, charge k t w (t + k + j) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp only [charge]
      rw [if_neg (by omega)]
  have h3 : ∀ j ∈ Finset.range k, charge k t w (t + j) = w j := fun j hj => by
    simp only [Finset.mem_range] at hj
    simp only [charge]
    rw [if_pos (by omega)]
    congr 1
    omega
  rw [h1, h2, Finset.sum_congr rfl h3]
  ring

theorem groupCount_cover (d : ℕ) : 2 * 4^d < groupCount d * 3^d := by
  unfold groupCount
  have hpos : 0 < 3^d := by positivity
  have h1 := Nat.div_add_mod (2*4^d) (3^d)
  have h2 := Nat.mod_lt (2*4^d) hpos
  rw [Nat.add_mul, one_mul]
  nlinarith

/-- A sorted arrangement and a crossing position give a lower weighted median. -/
theorem sorted_lowerMedian (x f : ℕ → ℝ) (l L pre suf : List ℕ) (i : ℕ) (target : ℝ)
    (hsort : L.Pairwise (fun a b => x a ≤ x b)) (hperm : L.Perm l) (hf : ∀ j, 0 ≤ f j)
    (hL : L = pre ++ i :: suf) (h1 : mass f pre < target) (h2 : target ≤ mass f pre + f i) :
    lowerMedian x f l target (x i) := by
  have hmass_app : ∀ (g : ℕ → ℝ) (a b : List ℕ), mass g (a ++ b) = mass g a + mass g b := by
    intro g a b; simp [mass, List.sum_append]
  have hmass_cons : ∀ (g : ℕ → ℝ) (a : ℕ) (b : List ℕ), mass g (a :: b) = g a + mass g b := by
    intro g a b; simp [mass]
  have hmass_perm : ∀ (g : ℕ → ℝ), mass g L = mass g l := by
    intro g; unfold mass; exact (hperm.map g).sum_eq
  have hmass_le : ∀ (g₁ g₂ : ℕ → ℝ) (s : List ℕ), (∀ j ∈ s, g₁ j ≤ g₂ j) → mass g₁ s ≤ mass g₂ s := by
    intro g₁ g₂ s hs
    induction s with
    | nil => simp [mass]
    | cons a s ih =>
      rw [hmass_cons, hmass_cons]
      have := hs a (by simp)
      have := ih (fun j hj => hs j (by simp [hj]))
      linarith
  have hzero : ∀ s : List ℕ, mass (fun _ => (0:ℝ)) s = 0 := by
    intro s; simp [mass]
  subst hL
  have hpre : ∀ a ∈ pre, x a ≤ x i := by
    intro a ha
    exact (List.pairwise_append.1 hsort).2.2 a ha i (by simp)
  have hsuf : ∀ b ∈ suf, x i ≤ x b := by
    intro b hb
    exact (List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1).1 b hb
  unfold lowerMedian
  rw [← hmass_perm, ← hmass_perm, hmass_app, hmass_app, hmass_cons, hmass_cons]
  constructor
  · have e1 : mass (fun j => if x j < x i then f j else 0) pre ≤ mass f pre :=
      hmass_le _ _ _ (fun j _ => by split_ifs <;> [exact le_rfl; exact hf j])
    have e2 : mass (fun j => if x j < x i then f j else 0) suf ≤ mass (fun _ => (0:ℝ)) suf :=
      hmass_le _ _ _ (fun j hj => by rw [if_neg (not_lt.2 (hsuf j hj))])
    have e4 : (if x i < x i then f i else 0) = 0 := by simp
    rw [hzero] at e2
    linarith
  · have e1 : mass f pre ≤ mass (fun j => if x j ≤ x i then f j else 0) pre :=
      hmass_le _ _ _ (fun j hj => by rw [if_pos (hpre j hj)])
    have e2 : mass (fun _ => (0:ℝ)) suf ≤ mass (fun j => if x j ≤ x i then f j else 0) suf :=
      hmass_le _ _ _ (fun j _ => by split_ifs <;> [exact hf j; exact le_rfl])
    have e4 : (if x i ≤ x i then f i else 0) = f i := by simp
    rw [hzero] at e2
    linarith

theorem c2_core (d k m t : ℕ) (x w : ℕ → ℝ) (hk0 : 0 < k) (hk : k ≤ 4^d) (hm : m ≤ 2*4^d)
    (htk : t+k ≤ m) (hw : ∀ j < k, 0 ≤ w j) (hpos : 0 < (∑ j ∈ Finset.range k, w j)) :
    ∃ i, (chooseGroup (charge k t w) (fun g => (groupTable (2*d+1) k w g).coeff (t+k-1))
        (buckets (groupCount d) (3^d) (inOrder x m)) ((∑ j ∈ Finset.range k, w j) / 2)).1 = some i ∧
      t ≤ i ∧ i < t+k ∧
      lowerMedian x (charge k t w) (List.range m) ((∑ j ∈ Finset.range k, w j) / 2) (x i) ∧
      (chooseGroup (charge k t w) (fun g => (groupTable (2*d+1) k w g).coeff (t+k-1))
        (buckets (groupCount d) (3^d) (inOrder x m)) ((∑ j ∈ Finset.range k, w j) / 2)).2
        ≤ groupCount d + 3^d := by
  have hf : ∀ j, 0 ≤ charge k t w j := by
    intro j
    simp only [charge]
    split_ifs with hj
    · exact hw _ (by omega)
    · exact le_rfl
  have hsort : (inOrder x m).Pairwise (fun a b => x a ≤ x b) := by
    have h := List.pairwise_mergeSort (le := fun i j => decide (x i ≤ x j))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        rcases le_total (x a) (x b) with hab | hab
        · simp [hab]
        · simp [hab])
      (List.range m)
    exact h.imp (fun hab => by simpa using hab)
  have hperm : (inOrder x m).Perm (List.range m) := List.mergeSort_perm _ _
  have hlen : (inOrder x m).length ≤ groupCount d * 3^d := by
    rw [hperm.length_eq, List.length_range]
    have := groupCount_cover d
    omega
  have hflat : (buckets (groupCount d) (3^d) (inOrder x m)).flatten = inOrder x m :=
    buckets_flatten _ _ _ hlen
  have hmem : ∀ g ∈ buckets (groupCount d) (3^d) (inOrder x m), ∀ i ∈ g, i < 2*4^d := by
    intro g hg i hi
    have h1 : i ∈ (buckets (groupCount d) (3^d) (inOrder x m)).flatten :=
      List.mem_flatten.2 ⟨g, hg, hi⟩
    rw [hflat] at h1
    have h2 := hperm.mem_iff.1 h1
    rw [List.mem_range] at h2
    omega
  have htable : ∀ g ∈ buckets (groupCount d) (3^d) (inOrder x m),
      (fun g => (groupTable (2*d+1) k w g).coeff (t+k-1)) g = mass (charge k t w) g :=
    fun g hg => table_coeff d k t w g hk0 hk (hmem g hg)
  have hmass_perm : mass (charge k t w) (inOrder x m) = mass (charge k t w) (List.range m) := by
    unfold mass; exact (hperm.map _).sum_eq
  have htot : mass (charge k t w) (buckets (groupCount d) (3^d) (inOrder x m)).flatten
      = ∑ j ∈ Finset.range k, w j := by
    rw [hflat, hmass_perm]
    exact mass_charge_range k t m w htk
  have hhalf : 0 < (∑ j ∈ Finset.range k, w j) / 2 := by linarith
  obtain ⟨i, pre, suf, hsplit, hout, h1, h2, hcount⟩ :=
    chooseGroup_spec (charge k t w) (fun g => (groupTable (2*d+1) k w g).coeff (t+k-1)) (3^d)
      (buckets (groupCount d) (3^d) (inOrder x m)) ((∑ j ∈ Finset.range k, w j) / 2)
      htable (fun g _ i _ => hf i) (buckets_length_le _ _ _) hhalf (by rw [htot]; linarith)
  have hfi : 0 < charge k t w i := by linarith
  have hwin : t ≤ i ∧ i < t + k := by
    simp only [charge] at hfi
    split_ifs at hfi with hc
    · exact hc
    · exact absurd hfi (lt_irrefl 0)
  refine ⟨i, hout, hwin.1, hwin.2, ?_, ?_⟩
  · exact sorted_lowerMedian x (charge k t w) (List.range m) (inOrder x m) pre suf i _
      hsort hperm hf (by rw [← hflat]; exact hsplit) h1 h2
  · rw [buckets_length] at hcount
    exact hcount

theorem c2_median : ∀ (d k m t : ℕ) (x w : ℕ → ℝ), 0 < k → k ≤ 4^d → m ≤ 2*4^d → t+k ≤ m →
      (∀ j < k, 0 ≤ w j) → 0 < (∑ j ∈ Finset.range k, w j) →
      let gs := buckets (groupCount d) (3^d) (inOrder x m)
      let f := charge k t w
      let half := (∑ j ∈ Finset.range k, w j) / 2
      let table := fun g => (groupTable (2*d+1) k w g).coeff (t+k-1)
      let out := chooseGroup f table gs half
      ∃ i, out.1 = some i ∧ t ≤ i ∧ i < t+k ∧
        lowerMedian x f (List.range m) half (x i) ∧ out.2 ≤ groupCount d + 3^d := by
  intro d k m t x w hk0 hk hm htk hw hpos
  exact c2_core d k m t x w hk0 hk hm htk hw hpos

/-! Conjunct 3: the block bound -/

theorem c3_bound : ∀ d : ℕ, groupCount d * (9*3^(2*d+1)) + 4^d * (groupCount d + 3^d)
      ≤ 85 * 4^d * 3^d := by
  intro d
  have hGa : groupCount d * 3^d ≤ 2*4^d + 3^d := by
    unfold groupCount
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self (2*4^d) (3^d)
    linarith
  have hab : 3^d ≤ 4^d := Nat.pow_le_pow_left (by norm_num) d
  have hb : 4^d ≤ 3^d * 3^d := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) d
  have ha : 1 ≤ 3^d := Nat.one_le_pow _ _ (by norm_num)
  have hG3 : groupCount d ≤ 3 * 3^d := by
    by_contra hc
    rw [not_le] at hc
    have : (3 * 3^d + 1) * 3^d ≤ groupCount d * 3^d := Nat.mul_le_mul_right _ hc
    nlinarith
  have h3 : 3^(2*d+1) = 3 * 3^d * 3^d := by ring
  rw [h3]
  have e1 : 3^d * (groupCount d * 3^d) ≤ 3^d * (2*4^d + 3^d) := Nat.mul_le_mul_left _ hGa
  have e2 : 3^d * 3^d ≤ 3^d * 4^d := Nat.mul_le_mul_left _ hab
  have e3 : 4^d * groupCount d ≤ 4^d * (3 * 3^d) := Nat.mul_le_mul_left _ hG3
  nlinarith

/-! Conjunct 4: triangle weights -/

theorem c4_triangle : ∀ (t r i : ℕ), triangleWeight t r i =
      (if t ≤ i ∧ i ≤ t+r then (i : ℤ) + 1 - t else 0) +
      (if t+r < i ∧ i ≤ t+2*r then (t : ℤ) + 2*r + 1 - i else 0) := by
  intro t r i
  unfold triangleWeight
  split_ifs <;> omega

/-! Conjunct 5: building gives a consistent tree -/

theorem c5_build : ∀ (F : ℕ → ℕ → Moments) (labels : ℕ → ℕ) (h off : ℕ),
      consistent F h off (buildTree F labels h off) := by
  intro F labels h
  induction h with
  | zero => intro off; simp [buildTree, consistent]
  | succ h ih =>
    intro off
    simp only [buildTree, joinTree, consistent, true_and]
    exact ⟨ih off, ih (off + 2^h)⟩

/-! Conjunct 6: rank search -/

namespace CodexW85214

theorem read_add (t r : ℕ) (z w : Moments) :
    readMoments t r (z + w) = readMoments t r z + readMoments t r w := by
  simp only [readMoments, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem read_one (t r i : ℕ) :
    readMoments t r (moments t r i) = (triangleWeight t r i : ℝ) := by
  rw [c4_triangle]
  by_cases hl : t ≤ i ∧ i ≤ t + r
  · have hr : ¬ (t + r < i ∧ i ≤ t + 2 * r) := by omega
    simp [moments, hl, hr, readMoments]
    <;> ring
  · by_cases hr : t + r < i ∧ i ≤ t + 2 * r
    · simp [moments, hl, hr, readMoments]
      <;> ring
    · simp [moments, hl, hr, readMoments]

theorem mass_append (f : ℕ → ℝ) (l u : List ℕ) :
    mass f (l ++ u) = mass f l + mass f u := by
  simp [mass, List.map_append, List.sum_append]

theorem read_total (t r h off : ℕ) (tree : RankTree h)
    (hc : consistent (fun _ => moments t r) h off tree) :
    readMoments t r (totals tree) =
      mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) := by
  induction h generalizing off with
  | zero =>
    cases tree with
    | leaf i s =>
      simp only [consistent] at hc
      simp [totals, positions, hc, mass, read_one]
  | succ h ih =>
    cases tree with
    | fork l u s =>
      rcases hc with ⟨hs, hl, hu⟩
      change readMoments t r s = mass _ (positions l ++ positions u)
      rw [hs, read_add, mass_append, ih off l hl, ih (off + 2^h) u hu]

theorem crossing (t r h off : ℕ) (tree : RankTree h) (a : ℝ)
    (hc : consistent (fun _ => moments t r) h off tree)
    (ha : 0 < a)
    (hb : a ≤ mass (fun i => (triangleWeight t r i : ℝ)) (positions tree)) :
    ∃ pre suf, positions tree = pre ++ (rankSearch t r h tree a).1 :: suf ∧
      mass (fun i => (triangleWeight t r i : ℝ)) pre < a ∧
      a ≤ mass (fun i => (triangleWeight t r i : ℝ)) pre +
        (triangleWeight t r (rankSearch t r h tree a).1 : ℝ) ∧
      (rankSearch t r h tree a).2 = h := by
  induction h generalizing off a with
  | zero =>
    cases tree with
    | leaf i s =>
      refine ⟨[], [], ?_, ?_, ?_, ?_⟩
      · rfl
      · simpa [mass] using ha
      · simpa [mass, positions, rankSearch] using hb
      · rfl
  | succ h ih =>
    cases tree with
    | fork l u s =>
      rcases hc with ⟨hs, hl, hu⟩
      have hm := read_total t r h off l hl
      simp only [positions, mass_append] at hb
      by_cases hab : a ≤ readMoments t r (totals l)
      · obtain ⟨pre, suf, hp, hpre, hpost, hn⟩ :=
          ih off l a hl ha (by simpa [hm] using hab)
        refine ⟨pre, suf ++ positions u, ?_, ?_, ?_, ?_⟩
        · simpa [positions, rankSearch, hab, List.append_assoc] using
            congrArg (fun q => q ++ positions u) hp
        · simpa [rankSearch, hab] using hpre
        · simpa [rankSearch, hab] using hpost
        · simp [rankSearch, hab, hn]
      · have hap : 0 < a - readMoments t r (totals l) := by linarith
        have hbp : a - readMoments t r (totals l) ≤
            mass (fun i => (triangleWeight t r i : ℝ)) (positions u) := by
          rw [hm]
          linarith
        obtain ⟨pre, suf, hp, hpre, hpost, hn⟩ :=
          ih (off + 2^h) u (a - readMoments t r (totals l)) hu hap hbp
        refine ⟨positions l ++ pre, suf, ?_, ?_, ?_, ?_⟩
        · simpa [positions, rankSearch, hab, List.append_assoc] using
            congrArg (fun q => positions l ++ q) hp
        · simp only [mass_append]
          rw [hm] at hpre
          linarith
        · simp only [rankSearch, if_neg hab, mass_append]
          linarith
        · simp [rankSearch, hab, hn]

end CodexW85214

theorem c6_search : ∀ (t r h off : ℕ) (tree : RankTree h) (x : ℕ → ℝ) (a : ℝ),
      consistent (fun _ => moments t r) h off tree →
      (positions tree).Pairwise (fun i j => x i ≤ x j) → 0 < a →
      a ≤ mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) →
      let answer := rankSearch t r h tree a
      lowerMedian x (fun i => (triangleWeight t r i : ℝ)) (positions tree) a (x answer.1) ∧
        answer.2 = h := by
  intro t r h off tree x a hc hs ha hb
  obtain ⟨pre, suf, hp, hpre, hpost, hn⟩ :=
    CodexW85214.crossing t r h off tree a hc ha hb
  refine ⟨?_, hn⟩
  apply sorted_lowerMedian x (fun i => (triangleWeight t r i : ℝ))
    (positions tree) (positions tree) pre suf (rankSearch t r h tree a).1 a
    hs (List.Perm.refl _) ?_ hp hpre hpost
  intro j
  unfold triangleWeight
  split_ifs <;> positivity

/-! Conjunct 7: point updates -/

namespace CodexW3135

theorem agree (F G : ℕ → ℕ → Moments) (h : ℕ) :
    ∀ (off : ℕ) (tree : RankTree h), consistent F h off tree →
      (∀ p, off ≤ p → p < off + 2^h → ∀ i, G p i = F p i) →
      consistent G h off tree := by
  induction h with
  | zero =>
      intro off tree hc he
      cases tree with
      | leaf i s =>
          exact hc.trans (he off (le_refl _) (by simp) i).symm
  | succ h ih =>
      intro off tree hc he
      cases tree with
      | fork l u s =>
          change s = totals l + totals u ∧
            consistent F h off l ∧ consistent F h (off + 2^h) u at hc
          change s = totals l + totals u ∧
            consistent G h off l ∧ consistent G h (off + 2^h) u
          have hp : 2^(h+1) = 2^h + 2^h := by simp [pow_succ, Nat.mul_two]
          refine ⟨hc.1, ih off l hc.2.1 ?_, ih (off + 2^h) u hc.2.2 ?_⟩
          · intro p hlo hhi i
            exact he p hlo (by omega) i
          · intro p hlo hhi i
            exact he p (by omega) (by omega) i

end CodexW3135

theorem c7_write : ∀ (h off rank : ℕ) (z : ℕ → Moments) (F : ℕ → ℕ → Moments) (tree : RankTree h),
      consistent F h off tree →
      let updated := rankWrite rank z h off tree
      consistent (fun p i => if p = rank then z i else F p i) h off updated.1 ∧
        positions updated.1 = positions tree ∧ updated.2 = h := by
  intro h
  induction h with
  | zero =>
      intro off rank z F tree hc
      cases tree with
      | leaf i s =>
          change s = F off i at hc
          by_cases he : off = rank
          · simp [rankWrite, consistent, positions, he]
          · simp [rankWrite, consistent, positions, he, hc]
  | succ h ih =>
      intro off rank z F tree hc
      cases tree with
      | fork l u s =>
          change s = totals l + totals u ∧
            consistent F h off l ∧ consistent F h (off + 2^h) u at hc
          by_cases he : rank < off + 2^h
          · have hl := ih off rank z F l hc.2.1
            have hu : consistent (fun p i => if p = rank then z i else F p i)
                h (off + 2^h) u := by
              apply CodexW3135.agree F _ h (off + 2^h) u hc.2.2
              intro p hlo hhi i
              have hn : p ≠ rank := by omega
              simp [hn]
            simp only [rankWrite, if_pos he, Prod.fst, Prod.snd]
            change (totals (rankWrite rank z h off l).1 + totals u =
                totals (rankWrite rank z h off l).1 + totals u ∧
                consistent _ h off (rankWrite rank z h off l).1 ∧
                consistent _ h (off + 2^h) u) ∧
              positions (rankWrite rank z h off l).1 ++ positions u =
                positions l ++ positions u ∧
              (rankWrite rank z h off l).2 + 1 = h + 1
            exact ⟨⟨rfl, hl.1, hu⟩, congrArg (fun xs => xs ++ positions u) hl.2.1,
              congrArg (fun n => n + 1) hl.2.2⟩
          · have hu := ih (off + 2^h) rank z F u hc.2.2
            have hl : consistent (fun p i => if p = rank then z i else F p i)
                h off l := by
              apply CodexW3135.agree F _ h off l hc.2.1
              intro p hlo hhi i
              have hn : p ≠ rank := by omega
              simp [hn]
            simp only [rankWrite, if_neg he, Prod.fst, Prod.snd]
            change (totals l + totals (rankWrite rank z h (off + 2^h) u).1 =
                totals l + totals (rankWrite rank z h (off + 2^h) u).1 ∧
                consistent _ h off l ∧
                consistent _ h (off + 2^h) (rankWrite rank z h (off + 2^h) u).1) ∧
              positions l ++ positions (rankWrite rank z h (off + 2^h) u).1 =
                positions l ++ positions u ∧
              (rankWrite rank z h (off + 2^h) u).2 + 1 = h + 1
            exact ⟨⟨rfl, hl, hu.1⟩, congrArg (fun xs => positions l ++ xs) hu.2.1,
              congrArg (fun n => n + 1) hu.2.2⟩

/-! Conjunct 8: sliding the window -/

theorem c8_slide : ∀ (t r i : ℕ), i ≠ t → i ≠ t+r+1 → i ≠ t+2*r+1 →
      moments (t+1) r i = moments t r i := by
  intro t r i h1 h2 h3
  unfold moments
  split_ifs <;> first | rfl | (exfalso; omega)

end
end OMA.S_mo_221633

theorem OMA.solution : type_of% @OMA.S_mo_221633.main := by
  exact ⟨OMA.S_mo_221633.c1_karatsuba, OMA.S_mo_221633.c2_median, OMA.S_mo_221633.c3_bound,
    OMA.S_mo_221633.c4_triangle, OMA.S_mo_221633.c5_build, OMA.S_mo_221633.c6_search,
    OMA.S_mo_221633.c7_write, OMA.S_mo_221633.c8_slide⟩
