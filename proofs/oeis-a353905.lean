import OMAStatements.S_oeis_a353905

/- Adapted from CydeWeys' proof (lefttosolve2/open-math-agents#68485).
   We retain the sequence lemmas and modular calculation. A single factorial
   witness excludes all bounded divisors, and starting at a suffix minimum
   turns the divisibility bound into an exact progression. -/

namespace OMA.S_oeis_a353905

private lemma list_bound (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max a B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hB x hx).trans (le_max_right _ _)

private lemma gcd_gt_one {p x y : ℕ} (hp : 1 < p) (hx0 : 0 < x)
    (hx : p ∣ x) (hy : p ∣ y) : 1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx0) (Nat.dvd_gcd hx hy))

private lemma unseen_spec (l : List ℕ) :
    0 < unseen l ∧ unseen l ∉ l ∧ ∀ x, 0 < x → x < unseen l → x ∈ l := by
  obtain ⟨B, hB⟩ := list_bound l
  have hne : {u : ℕ | 0 < u ∧ u ∉ l}.Nonempty :=
    ⟨B + 1, Nat.succ_pos B, fun h => by linarith [hB _ h]⟩
  have hmem : unseen l ∈ {u : ℕ | 0 < u ∧ u ∉ l} := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, ?_⟩
  intro x hx0 hlt
  by_contra hnot
  exact not_le_of_gt hlt (Nat.sInf_le ⟨hx0, hnot⟩)

private lemma next_spec (l : List ℕ) (h0 : 0 < l.getD 0 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 0 0 + unseen l) := by
  obtain ⟨B, hB⟩ := list_bound l
  have hu0 := (unseen_spec l).1
  let t := l.getD 0 0 + unseen l
  have ht : 1 < t := by omega
  change next l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m t}
  apply Nat.sInf_mem
  have hbig : B < t * (B + 1) := by
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ t from by omega)
    simp only [one_mul] at this
    omega
  have hm : 0 < t * (B + 1) := by omega
  exact ⟨t * (B + 1), hm, fun h => not_le_of_gt hbig (hB _ h),
    gcd_gt_one ht hm (dvd_mul_right t _) dvd_rfl⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_pos_head (k : ℕ) : 0 < (terms k).getD 0 0 := by
  induction k with
  | zero => decide
  | succ k ih => exact (next_spec (terms k) ih).1

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(next_spec _ (terms_pos_head k)).2.1, ih⟩

private lemma terms_pos {k x : ℕ} (hx : x ∈ terms k) : 0 < x := by
  induction k with
  | zero =>
    simp [terms] at hx
    omega
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (next_spec _ (terms_pos_head k)).1
    · exact ih hx

private noncomputable def f (i : ℕ) : ℕ := a (i + 1)

private lemma f_zero : f 0 = 1 := by
  simp [f, a, terms]

private lemma f_eq_getD {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD i 0 = f i := by
  have stable (x y : ℕ) (hxy : x ≤ y) (hix : i ≤ x) :
      (terms y).reverse.getD i 0 = (terms x).reverse.getD i 0 := by
    induction y, hxy using Nat.le_induction with
    | base => rfl
    | succ y hxy ih =>
      rw [terms, List.reverse_cons, List.getD_append, ih]
      rw [List.length_reverse, terms_length]
      omega
  have hf : f i = (terms (i + 1)).reverse.getD i 0 := by simp [f, a]
  rw [hf]
  rcases le_total k (i + 1) with h | h
  · exact (stable k (i + 1) h hi).symm
  · exact stable (i + 1) k h (by omega)

private lemma mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i ≤ k, f i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hl : (terms k).reverse.length = k + 1 := by simp [terms_length]
  constructor
  · rintro ⟨i, hi, hix⟩
    refine ⟨i, by omega, ?_⟩
    rw [← f_eq_getD (k := k) (by omega : i ≤ k), List.getD_eq_getElem _ _ hi]
    exact hix
  · rintro ⟨i, hi, hix⟩
    have hi' : i < (terms k).reverse.length := by omega
    refine ⟨i, hi', ?_⟩
    rwa [← List.getD_eq_getElem _ 0 hi', f_eq_getD hi]

private lemma f_injective : Function.Injective f := by
  intro i j h
  let k := max i j
  have hi : i ≤ k := le_max_left i j
  have hj : j ≤ k := le_max_right i j
  have hi' : i < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hj' : j < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  have hn : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  apply (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp
  rwa [← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ 0 hj',
    f_eq_getD hi, f_eq_getD hj]

private lemma f_pos (i : ℕ) : 0 < f i :=
  terms_pos (mem_terms.mpr ⟨i, le_rfl, rfl⟩ : f i ∈ terms i)

private lemma f_step (k : ℕ) : f (k + 1) = next (terms k) := by
  rw [← f_eq_getD (k := k + 1) le_rfl]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

private lemma head_eq_f (k : ℕ) : (terms k).getD 0 0 = f k := by
  cases k with
  | zero => exact f_zero.symm
  | succ k => simp [terms, f_step]

private lemma f_gcd (k : ℕ) : 1 < Nat.gcd (f (k + 1)) (f k + unseen (terms k)) := by
  rw [f_step, ← head_eq_f]
  exact (next_spec _ (terms_pos_head k)).2.2

private lemma f_le (k m : ℕ) (hm : 0 < m) (hu : ∀ j, f j ≠ m)
    (hg : 1 < Nat.gcd m (f k + unseen (terms k))) : f (k + 1) ≤ m := by
  rw [f_step]
  apply Nat.sInf_le
  refine ⟨hm, fun h => ?_, by rwa [head_eq_f]⟩
  obtain ⟨j, _, hj⟩ := mem_terms.mp h
  exact hu j hj

private lemma small_values (m : ℕ) : ∃ N, ∀ i, f i ≤ m → i ≤ N := by
  have hf : (f ⁻¹' Set.Iic m).Finite :=
    (Set.finite_Iic m).preimage f_injective.injOn
  exact hf.bddAbove

private lemma prefix_bound (N : ℕ) : ∃ B, ∀ j ≤ N, f j ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image f).bddAbove
  exact ⟨B, fun j hj => hB ⟨j, hj, rfl⟩⟩

private lemma exists_mod_dvd (t x u : ℕ) (ht : Nat.Prime t) (htu : ¬ t ∣ u) :
    ∃ j < t, t ∣ x + (j + 1) * u := by
  have : Fact t.Prime := ⟨ht⟩
  have hu_ne : (u : ZMod t) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact htu
  let c : ZMod t := -(x : ZMod t) / (u : ZMod t) - 1
  refine ⟨c.val, ZMod.val_lt c, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp only [c, sub_add_cancel]
  rw [div_mul_cancel₀ _ hu_ne, add_neg_cancel]

private lemma f_surj {m : ℕ} (hm : 0 < m) : ∃ j, f j = m := by
  classical
  by_contra! hnot
  have hex : ∃ n : ℕ, 0 < n ∧ ∀ j, f j ≠ n := ⟨m, hm, hnot⟩
  let u := Nat.find hex
  have hu_pos : 0 < u := (Nat.find_spec hex).1
  have hu_miss : ∀ j, f j ≠ u := (Nat.find_spec hex).2
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt
    have hu1 : u = 1 := by omega
    exact hu_miss 0 (hu1 ▸ f_zero)
  have hu_lt : ∀ x, 0 < x → x < u → ∃ j, f j = x := by
    intro x hx0 hxlt
    by_contra hxmiss
    exact Nat.find_min hex hxlt ⟨hx0, not_exists.mp hxmiss⟩
  obtain ⟨K₀, bound⟩ := small_values u
  have hunseen : ∀ k ≥ K₀, unseen (terms k) = u := by
    intro k hk
    apply le_antisymm
    · exact Nat.sInf_le ⟨hu_pos, fun h => by
        obtain ⟨j, _, hj⟩ := mem_terms.mp h
        exact hu_miss j hj⟩
    · by_contra! h
      obtain ⟨j, hj⟩ := hu_lt _ (unseen_spec (terms k)).1 h
      exact (unseen_spec (terms k)).2.1 (mem_terms.mpr
        ⟨j, (bound j (hj.trans_le h.le)).trans hk, hj⟩)
  -- A late multiple of u would force the next term to be at most u.
  obtain ⟨B, hB⟩ := prefix_bound K₀
  have avoid (C : ℕ) : ∃ N ≥ K₀, ∀ k ≥ N, ∀ d, 1 < d → d ≤ C → ¬ d ∣ f k + u := by
    let w := (B + 1) * (u * C.factorial)
    have hw : B < w := Nat.le_mul_of_pos_right _ (by positivity)
    have pos : 0 < w := by omega
    have miss : ∀ j, f j ≠ w := by
      intro j hj
      have hjK : K₀ < j := by
        by_contra! h
        exact hw.not_ge (hj ▸ hB j h)
      have hd : u ∣ f j := by rw [hj]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have h := bound (j + 1) (f_le j u hu_pos hu_miss (by
        rw [hunseen j hjK.le]
        exact gcd_gt_one hu_ge2 hu_pos dvd_rfl (dvd_add hd dvd_rfl)))
      omega
    obtain ⟨N, hN⟩ := small_values w
    refine ⟨max K₀ N, le_max_left _ _, ?_⟩
    intro k hk d hd hC hdiv
    have hdw : d ∣ w := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hC) _) _
    have := hN (k + 1) (f_le k w pos miss (by
      rw [hunseen k (by omega)]
      exact gcd_gt_one hd pos hdw hdiv))
    omega
  have first {a b : ℕ} (hb : 0 < b) (hd : a ∣ b) (hlt : b < 2 * a) : b = a := by
    obtain ⟨c, hc⟩ := hd
    have hc1 : c = 1 := by
      by_cases h : 2 ≤ c
      · have := Nat.mul_le_mul_left a h
        omega
      · by_contra hn
        have hc0 : c = 0 := by omega
        simp [hc0] at hc
        omega
    simpa [hc1] using hc
  obtain ⟨M, _, hM⟩ := avoid 2
  have parity (k) (hk : M ≤ k) := hM k hk 2 (by decide) le_rfl
  obtain ⟨A, hA⟩ := prefix_bound M
  obtain ⟨t, htu, ht⟩ := Nat.exists_infinite_primes (u + 1)
  obtain ⟨L, hLK, hL⟩ := avoid (A + t)
  -- The common divisor is too large for the prefix. Either it is unused,
  -- or its double is unused by parity. In both cases the next term equals it.
  have divides (k) (hk : L ≤ k) : f (k + 1) ∣ f k + u := by
    let d := Nat.gcd (f (k + 1)) (f k + u)
    have hd : 1 < d := by simpa only [hunseen k (by omega)] using f_gcd k
    have hx : d ∣ f (k + 1) := Nat.gcd_dvd_left _ _
    have hy : d ∣ f k + u := Nat.gcd_dvd_right _ _
    have big : A + t < d := lt_of_not_ge fun h => hL k hk d hd h hy
    have offer (v) (hv : 0 < v) (hdv : d ∣ v) (miss : ∀ j, f j ≠ v) :=
      f_le k v hv miss (by
        rw [hunseen k (by omega)]
        exact gcd_gt_one hd hv hdv hy)
    suffices h : f (k + 1) < 2 * d by rwa [first (f_pos _) hx h]
    by_cases seen : ∃ j, f j = d
    · obtain ⟨j, hj⟩ := seen
      have late (i) (hi : A < f i) : ¬ 2 ∣ f i + u :=
        parity i (by by_contra! h; exact hi.not_ge (hA i h.le))
      have odd := late j (by omega)
      have noDouble : ∀ i, f i ≠ 2 * d := by
        intro i hi
        have := late i (by omega)
        have nd : ¬ 2 ∣ d := fun h => hL k hk 2 (by decide) (by omega) (dvd_trans h hy)
        rw [hi] at this
        rw [hj] at odd
        omega
      exact lt_of_le_of_ne (offer _ (by omega : 0 < 2 * d) (dvd_mul_left _ _) noDouble)
        (noDouble _)
    · exact (offer d (by omega) dvd_rfl (not_exists.mp seen)).trans_lt (by omega)
  obtain ⟨R, hR⟩ := small_values (t * u)
  have suffix : ∃ v, ∃ i ≥ L + R + 1, f i = v := ⟨_, _, le_rfl, rfl⟩
  obtain ⟨i, hi, hfi⟩ := Nat.find_spec suffix
  have large : t * u < f i := lt_of_not_ge fun h => by have := hR i h; omega
  have progression (r : ℕ) (hr : r ≤ t) : f (i + r) = f i + r * u := by
    induction r with
    | zero => simp
    | succ r ih =>
      have min : f i ≤ f (i + r + 1) :=
        hfi.trans_le (Nat.find_min' suffix ⟨i + r + 1, by omega, rfl⟩)
      have h := Nat.mul_le_mul_right u hr
      rw [Nat.succ_mul] at h
      have prev := ih (by omega)
      have e := first (by omega : 0 < f (i + r) + u) (divides (i + r) (by omega)) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc (f i), ← prev, e, Nat.add_assoc i r 1]
  obtain ⟨j, hj, hjt⟩ := exists_mod_dvd t (f i) u ht
    (fun h => by have := Nat.le_of_dvd hu_pos h; omega)
  apply hL (i + j) (by omega) t ht.one_lt (by omega)
  rw [progression j hj.le, add_assoc, ← Nat.succ_mul]
  exact hjt

end OMA.S_oeis_a353905

open OMA.S_oeis_a353905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353905.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    exact f_pos i
  · intro n hn m hm h
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by change 1 ≤ m at hm; omega⟩
    exact congrArg (· + 1) (f_injective h)
  · intro m hm
    obtain ⟨i, hi⟩ := f_surj (show 0 < m from hm)
    exact ⟨i + 1, Nat.succ_pos _, hi⟩
