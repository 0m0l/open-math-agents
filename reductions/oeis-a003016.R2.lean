import OMAStatements.S_oeis_a003016

/-!
# A reduction of Singmaster's conjecture using numerator intervals

Credit: @teamwong111. The reflection, fixed-column counting and prime-power
residue arguments below are from @eskrishnaram-ai and @joe-salamy-2 in R1 and R3.

Associate (r,k) with the integer interval (r-k,r]. Greedy selection by least
right endpoint bounds the size of any family by its maximum disjoint
subfamily size times its maximum depth. At a common point at most one
representation can have 4k² ≤ r. For the other representations Kummer's
formula places a multiple of each full prime-power component of the level
in every interval. Two such multiples suffice to cover all intervals
through the specified point, for any one prime factor chosen for the level.

Disjoint intervals in rows at most Lq contribute at most L hits, by injection
into the multiples of q. A separate unconditional estimate bounds a(t) by
46 times the number of distinct prime divisors of t. It combines the
displacement estimates of @nixhound with prime-factor estimates of Matthew
Hall. Consequently the disjoint-interval hypothesis can be restricted
to levels with many distinct prime factors and rows above Lq.
-/

namespace OMA.R_oeis_a003016_R2
open Finset

private theorem choose_succ_row_lt {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  have hpred : k - 1 ≤ n := Nat.le_trans (Nat.sub_le k 1) hn
  rw [Nat.choose_succ_left n k hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos hpred)

theorem choose_row_inj {r s k : ℕ} (hk : 0 < k) (hr : k ≤ r) (hs : k ≤ s)
    (heq : r.choose k = s.choose k) : r = s := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact absurd heq ((choose_succ_row_lt hk hr).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne
  · rfl
  · exact absurd heq ((choose_succ_row_lt hk hs).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne.symm

private theorem card_first_two_columns {n : ℕ} (hn : 2 ≤ n) (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧ rk.2 < 3) :
    s.card ≤ 2 := by
  have hbound : s.card ≤ (Icc (1 : ℕ) 2).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨_, hval, hk⟩ := hs rk hrk
      have hpos : rk.2 ≠ 0 := by
        intro hzero
        simp [hzero] at hval
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨r, k⟩ hmem ⟨s, j⟩ hmem' hkj
      change k = j at hkj
      subst j
      obtain ⟨hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨hs', hval', _⟩ := hs (s, k) hmem'
      have hpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hval
        omega
      have hrs : r = s := choose_row_inj hpos hr hs' (hval.trans hval'.symm)
      rw [hrs]
  simpa using hbound

private theorem card_at_most_double_left_half (n : ℕ) :
    OMA.S_oeis_a003016.a n ≤ 2 *
      #{rk ∈ range (n + 1) ×ˢ range (n + 1) |
        2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n} := by
  let hits := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let reflect (rk : ℕ × ℕ) := (rk.1, rk.1 - rk.2)
  have hsubset : hits ⊆ left ∪ left.image reflect := by
    rintro ⟨r, k⟩ hrk
    have hmem : r ≤ n ∧ k ≤ n ∧ k ≤ r ∧ r.choose k = n := by
      simpa [hits, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    obtain ⟨hr, hk, hkr, hval⟩ := hmem
    apply mem_union.mpr
    by_cases hhalf : 2 * k ≤ r
    · exact Or.inl (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf, hval⟩)
    · apply Or.inr
      apply mem_image.mpr
      refine ⟨(r, r - k), ?_, ?_⟩
      · have hhalf' : 2 * (r - k) ≤ r := by omega
        have hbound : r - k ≤ n := by omega
        have hval' : r.choose (r - k) = n := (Nat.choose_symm hkr).trans hval
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf', hval'⟩
      · exact Prod.ext rfl (by dsimp [reflect]; omega)
  change hits.card ≤ 2 * left.card
  calc
    hits.card ≤ (left ∪ left.image reflect).card := card_le_card hsubset
    _ ≤ left.card + (left.image reflect).card := card_union_le ..
    _ ≤ 2 * left.card := by
      have himage : (left.image reflect).card ≤ left.card := card_image_le
      omega

private theorem card_le_of_deep_left_bound {n C : ℕ} (hn : 2 ≤ n)
    (h : ∀ s : Finset (ℕ × ℕ),
      (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →
      s.card ≤ C) :
    OMA.S_oeis_a003016.a n ≤ 2 * (2 + C) := by
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  have hLeft : ∀ rk ∈ left, rk.1 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
    intro rk hrk
    obtain ⟨hr, _, hhalf, hval⟩ :
        rk.1 ≤ n ∧ rk.2 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
      simpa [left, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    exact ⟨hr, hhalf, hval⟩
  let P := fun rk : ℕ × ℕ => rk.2 < 3
  have hLow : (left.filter P).card ≤ 2 := card_first_two_columns hn _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨_, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨by omega, hval, hk⟩)
  have hHigh : (left.filter fun rk => ¬ P rk).card ≤ C := h _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨hr, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨hr, Nat.le_of_not_gt hk, hhalf, hval⟩)
  have hsum := left.card_filter_add_card_filter_not P
  have hleftBound : left.card ≤ 2 + C := by omega
  exact (card_at_most_double_left_half n).trans (Nat.mul_le_mul_left 2 hleftBound)

theorem choose_mod_primePower_lt {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkr : k ≤ r) :
    r % (p ^ (r.choose k).factorization p) < k := by
  let e := (r.choose k).factorization p
  change r % p ^ e < k
  by_cases he : e = 0
  · simpa [he, Nat.mod_one] using hk
  let S := {j ∈ Ico 1 (Nat.log p r + 1) | p ^ j ≤ k % p ^ j + (r - k) % p ^ j}
  have hcard : S.card = e := (Nat.factorization_choose hp hkr (Nat.lt_add_one _)).symm
  obtain ⟨j, hj, hej⟩ : ∃ j ∈ S, e ≤ j := by
    by_contra! h
    have hsub : S ⊆ Ico 1 e := by
      intro a ha
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp ha).1).1, h a ha⟩
    have hcount := card_le_card hsub
    rw [hcard, Nat.card_Ico] at hcount
    omega
  let Q := p ^ j
  have hcarry : Q ≤ k % Q + (r - k) % Q := (mem_filter.mp hj).2
  have hQpos : 0 < Q := pow_pos hp.pos _
  have hklt := Nat.mod_lt k hQpos
  have hdifflt := Nat.mod_lt (r - k) hQpos
  have hmod : r % Q < k := by
    have hadd : k + (r - k) = r := by omega
    have hrem : r % Q = k % Q + (r - k) % Q - Q := calc
      r % Q = (k + (r - k)) % Q := congrArg (fun x : ℕ => x % Q) hadd.symm
      _ = (k % Q + (r - k) % Q) % Q := Nat.add_mod _ _ _
      _ = k % Q + (r - k) % Q - Q := by
        rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
    have hkbound := Nat.mod_le k Q
    omega
  have hdiv : p ^ e ∣ Q := pow_dvd_pow _ hej
  rw [← Nat.mod_mod_of_dvd r hdiv]
  exact (Nat.mod_le _ _).trans_lt hmod

lemma growth (r h m : ℕ) :
    (r+h).choose (m+1) ≤ r.choose (m+1) + h * (r+h).choose m := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hmono : (r+h).choose m ≤ (r+h+1).choose m := Nat.choose_le_succ (r+h) m
    have hmul := Nat.mul_le_mul_left h hmono
    calc
      (r+(h+1)).choose (m+1) = (r+h).choose m + (r+h).choose (m+1) :=
        Nat.choose_succ_succ' _ _
      _ ≤ (r+h+1).choose m + (r.choose (m+1) + h * (r+h+1).choose m) := by omega
      _ = r.choose (m+1) + (h+1) * (r+(h+1)).choose m := by
        rw [← Nat.add_assoc r h 1, Nat.succ_mul]
        omega

lemma column_mono {r i j : ℕ} (hij : i ≤ j) (hj : 2*j ≤ r) : r.choose i ≤ r.choose j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem sparse_spacing {r s k l : ℕ} (hl : 1 ≤ l) (hlk : l < k)
    (hrk : 4*k^2 ≤ r) (hrs : r ≤ s) (hgap : s < r+l) : s.choose l < r.choose k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hkk : k ≤ k*k := Nat.le_mul_of_pos_right k (by omega)
  rw [pow_two] at hrk
  have hlarge : 4*k ≤ r := by omega
  have h1 := growth r (s-r) m
  rw [Nat.add_sub_of_le hrs] at h1
  have hprod : (s-r)*(m+1) ≤ k*k := Nat.mul_le_mul (by omega) (by omega)
  have hscoef : 2*(s-r)*(m+1) ≤ s-m := by
    rw [Nat.mul_assoc]
    omega
  have h2 : 2*(s-r)*s.choose m ≤ s.choose (m+1) := by
    refine Nat.le_of_mul_le_mul_right (c := m+1) ?_ (by omega)
    calc
      (2*(s-r)*s.choose m)*(m+1) = s.choose m * (2*(s-r)*(m+1)) := by ring
      _ ≤ s.choose m * (s-m) := Nat.mul_le_mul_left _ hscoef
      _ = s.choose (m+1)*(m+1) := (Nat.choose_succ_right_eq _ _).symm
  have h3 : s.choose (m+1) ≤ 2*r.choose (m+1) := by
    rw [Nat.mul_assoc] at h2
    omega
  have h4 : 2*r.choose (m+1) < r.choose (m+2) := by
    apply (Nat.lt_of_mul_lt_mul_right : _ * (m+2) < _ * (m+2) → _)
    calc
      (2*r.choose (m+1))*(m+2) = r.choose (m+1)*(2*(m+2)) := by ring
      _ < r.choose (m+1)*(r-(m+1)) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
      _ = r.choose (m+2)*(m+2) := (Nat.choose_succ_right_eq _ _).symm
  exact (h3.trans_lt h4).trans_le (column_mono (by omega) (by omega))

lemma row_strict {r s k : ℕ} (hk : 0 < k) (hkr : k ≤ r) (hrs : r < s) :
    r.choose k < s.choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  calc
    r.choose (j+1) < r.choose j + r.choose (j+1) := by
      have := Nat.choose_pos (show j ≤ r by omega)
      omega
    _ = (r+1).choose (j+1) := (Nat.choose_succ_succ' r j).symm
    _ ≤ s.choose (j+1) := Nat.choose_le_choose _ (by omega)

theorem point_depth {t m : ℕ} (hits : Finset (ℕ × ℕ))
    (hall : ∀ x ∈ hits, 4*x.2^2 ≤ x.1 ∧ x.1.choose x.2 = t ∧
      x.1-x.2 < m ∧ m ≤ x.1) : hits.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨r,k⟩ hx ⟨s,l⟩ hy
  obtain ⟨hr, hrt, hrm, hmr⟩ := hall _ hx
  obtain ⟨hs, hst, hsm, hms⟩ := hall _ hy
  dsimp only at hr hrt hrm hmr hs hst hsm hms
  have order {a b i j : ℕ} (hb : 4*j^2 ≤ b) (haj : a-i < m) (ham : m ≤ a)
      (hbm : m ≤ b) (hij : i < j) : a.choose i < b.choose j :=
    (Nat.choose_le_choose i (le_max_left a b)).trans_lt
      (sparse_spacing (by omega) hij hb (le_max_right a b) (by omega))
  have hkl : k = l := by
    rcases lt_trichotomy k l with h|h|h
    · have := order hs hrm hmr hms h
      omega
    · exact h
    · have := order hr hsm hms hmr h
      omega
  subst l
  have hk : 0 < k := by omega
  have hkk : k ≤ k^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right k hk
  have hrs : r = s := by
    rcases lt_trichotomy r s with h|h|h
    · have := row_strict hk (by omega : k ≤ r) h
      omega
    · exact h
    · have := row_strict hk (by omega : k ≤ s) h
      omega
  subst s
  rfl

theorem quotient_packing {a : Finset (ℕ × ℕ)} {L q : ℕ} (hq : 0 < q)
    (hdisj : ∀ x ∈ a, ∀ y ∈ a, x ≠ y →
      x.1 ≤ y.1-y.2 ∨ y.1 ≤ x.1-x.2)
    (hrow : ∀ x ∈ a, x.1 ≤ L*q)
    (hhit : ∀ x ∈ a, x.1-x.2 < x.1/q*q) : a.card ≤ L := by
  let f (x : ℕ × ℕ) := x.1/q
  have hf : Set.MapsTo f a (Finset.Icc 1 L) := by
    intro x hx
    apply Finset.mem_Icc.mpr
    refine ⟨?_, Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self ..).trans (hrow x hx)) hq⟩
    have h := hhit x hx
    change 1 ≤ x.1/q
    exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)
  have hinj : Set.InjOn f a := by
    intro x hx y hy he
    change x.1/q = y.1/q at he
    by_contra hxy
    have hx' := hhit x hx
    have hy' := hhit y hy
    have hx'' := Nat.div_mul_le_self x.1 q
    have hy'' := Nat.div_mul_le_self y.1 q
    rw [he] at hx' hx''
    rcases hdisj x hx y hy hxy with h|h <;> omega
  simpa using Finset.card_le_card_of_injOn f hf hinj

/-- Greedy selection by least right endpoint. Every selection removes at most D intervals. -/
theorem packing (s : Finset (ℕ × ℕ)) (D : ℕ)
    (hpos : ∀ x ∈ s, x.1 - x.2 < x.1)
    (hdepth : ∀ m, (s.filter (fun x => x.1 - x.2 < m ∧ m ≤ x.1)).card ≤ D) :
    ∃ a ⊆ s, (∀ x ∈ a, ∀ y ∈ a, x ≠ y →
      x.1 ≤ y.1 - y.2 ∨ y.1 ≤ x.1 - x.2) ∧ s.card ≤ a.card * D := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨b, hb, hmin⟩ := exists_min_image s Prod.fst hs
    let R := s.filter (fun x => ¬ (x.1 - x.2 < b.1 ∧ b.1 ≤ x.1))
    have hR : R ⊆ s := filter_subset ..
    have hskip : b ∉ R := by simp [R, hpos b hb]
    have hproper : R ⊂ s := (ssubset_iff_of_subset hR).2 ⟨b, hb, hskip⟩
    obtain ⟨a, has, hsep, hcard⟩ := ih R hproper
      (fun x hx => hpos x (hR hx)) (fun m => (card_le_card
        (filter_subset_filter _ hR)).trans (hdepth m))
    have hdis (x) (hx : x ∈ a) : b.1 ≤ x.1 - x.2 := by
      have h := (mem_filter.mp (has hx)).2
      have h' := hmin x (hR (has hx))
      omega
    refine ⟨insert b a, insert_subset hb (has.trans hR), ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxb | hxa
      · rcases mem_insert.mp hy with hyb | hya
        · exact (hxy (hxb.trans hyb.symm)).elim
        · rw [hxb]
          exact Or.inl (hdis y hya)
      · rcases mem_insert.mp hy with hyb | hya
        · rw [hyb]
          exact Or.inr (hdis x hxa)
        · exact hsep x hxa y hya hxy
    · have hsplit := s.card_filter_add_card_filter_not (fun x => x.1 - x.2 < b.1 ∧ b.1 ≤ x.1)
      change _ + R.card = s.card at hsplit
      have hsmall := hdepth b.1
      rw [card_insert_of_notMem (fun h => hskip (has h)), Nat.succ_mul]
      omega

/-- An interval containing m and some multiple of q contains a multiple adjacent to m. -/
theorem adjacent_multiple {a m r q : ℕ} (hm : a < m) (hr : m ≤ r) (hq : 0 < q)
    (h : a < r / q * q) :
    (a < m / q * q ∧ m / q * q ≤ r) ∨
    (a < (m / q + 1) * q ∧ (m / q + 1) * q ≤ r) := by
  have hle := Nat.div_mul_le_self m q
  have hlt := Nat.lt_mul_div_succ m hq
  rw [Nat.mul_comm q] at hlt
  by_cases ha : a < m/q*q
  · exact Or.inl ⟨ha, by omega⟩
  · have hqm : m/q < r/q := by
      by_contra! hrev
      have hback := Nat.mul_le_mul_right q hrev
      omega
    exact Or.inr ⟨by omega, (Nat.mul_le_mul_right q hqm).trans (Nat.div_mul_le_self r q)⟩

-- @nixhound, Left to Solve notes of 2026-12-04 for A003016.
-- uses note #1217747
-- uses note #1217758
-- uses note #1218112
-- uses note #1218144
-- uses note #1218164
lemma choose_cast_pos {n k : ℕ} (h : k ≤ n) : 0 < (n.choose k : ℚ) := by
  exact_mod_cast Nat.choose_pos h

lemma right_ratio {r k : ℕ} (h : k ≤ r) :
    ((r+1).choose k : ℚ) / (r.choose k : ℚ) = (r+1 : ℚ) / (r+1-k) := by
  have he := Nat.choose_mul_succ_eq r k
  have hd : (0 : ℚ) < r+1-k := by exact_mod_cast (show (0:ℤ) < (r:ℤ)+1-k by omega)
  apply (div_eq_div_iff (choose_cast_pos h).ne' hd.ne').mpr
  have eq : (((r+1).choose k : ℕ) : ℚ) * (↑(r+1-k) : ℚ) = (r+1) * (r.choose k : ℚ) := by
    exact_mod_cast (show (r+1).choose k * (r+1-k) = (r+1) * r.choose k by simpa [mul_comm] using he.symm)
  push_cast [Nat.cast_sub (by omega : k ≤ r+1)] at eq
  exact eq

lemma down_ratio {r k : ℕ} (h : k+1 ≤ r) :
    (r.choose k : ℚ) / (r.choose (k+1) : ℚ) = (k+1 : ℚ) / (r-k) := by
  have hd : (0 : ℚ) < r-k := by exact_mod_cast (show (0:ℤ) < (r:ℤ)-k by omega)
  apply (div_eq_div_iff (choose_cast_pos h).ne' hd.ne').mpr
  have he := Nat.choose_succ_right_eq r k
  have he' : (r.choose k : ℚ) * (↑(r-k) : ℚ) = (k+1) * (r.choose (k+1) : ℚ) := by
    exact_mod_cast (show r.choose k * (r-k) = (k+1)*r.choose (k+1) by simpa [mul_comm] using he.symm)
  rwa [Nat.cast_sub (by omega : k ≤ r)] at he'

lemma right_lt {r s k l : ℕ} (hrs : r ≤ s) (hlk : l < k) (hk : k ≤ r) :
    ((s+1).choose l : ℚ) / (s.choose l : ℚ) < ((r+1).choose k : ℚ) / (r.choose k : ℚ) := by
  rw [right_ratio (by omega),right_ratio hk]
  have h1 : (l:ℚ) < k := by exact_mod_cast hlk
  have h2 : (r:ℚ) ≤ s := by exact_mod_cast hrs
  have h3 : (k:ℚ) ≤ r := by exact_mod_cast hk
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α := ℚ) k),
    mul_nonneg (sub_nonneg.mpr h1.le) (Nat.cast_nonneg (α := ℚ) r)]

lemma down_lt {r s k l : ℕ} (hrs : r ≤ s) (hlk : l < k) (hk : k+1 ≤ r) :
    (s.choose l : ℚ) / (s.choose (l+1) : ℚ) < (r.choose k : ℚ) / (r.choose (k+1) : ℚ) := by
  rw [down_ratio (by omega),down_ratio hk]
  have h1 : (l:ℚ) < k := by exact_mod_cast hlk
  have h2 : (r:ℚ) ≤ s := by exact_mod_cast hrs
  have h3 : (k:ℚ)+1 ≤ r := by exact_mod_cast hk
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
  exact lt_trans (mul_lt_mul_of_pos_right (by linarith : (l:ℚ)+1 < k+1) (by linarith)) (mul_lt_mul_of_pos_left (by linarith) (by positivity))

lemma chain (x y z : ℚ) (hy : 0 < y) : (x/y)*(y/z) = x/z := by
  field_simp

lemma shift_le {r s k l : ℕ} (a b : ℕ) (hrs : r ≤ s) (hlk : l < k) (hk : k+b ≤ r) :
    ((s+a).choose l : ℚ) / (s.choose (l+b) : ℚ) ≤ ((r+a).choose k : ℚ) / (r.choose (k+b) : ℚ) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero] at *
    induction a with
    | zero => simp [div_self, (choose_cast_pos hk).ne', (choose_cast_pos (show l ≤ s by omega)).ne']
    | succ a ih =>
      rw [← chain _ (((s+a).choose l : ℚ)) _ (choose_cast_pos (by omega)),← chain (((r+(a+1)).choose k : ℚ)) (((r+a).choose k : ℚ)) _ (choose_cast_pos (by omega))]
      apply mul_le_mul (right_lt (r:=r+a) (s:=s+a) (by omega) hlk (by omega)).le ih
        (div_nonneg (choose_cast_pos (by omega)).le (choose_cast_pos (by omega)).le) (div_nonneg (choose_cast_pos (by omega)).le (choose_cast_pos (by omega)).le)
  | succ b ih =>
    rw [← chain _ ((s.choose (l+b) : ℚ)) _ (choose_cast_pos (by omega)),← chain (((r+a).choose k : ℚ)) ((r.choose (k+b) : ℚ)) _ (choose_cast_pos (by omega))]
    apply mul_le_mul (ih (by omega)) (down_lt (k:=k+b) (l:=l+b) hrs (by omega) (by omega)).le
      (div_nonneg (choose_cast_pos (by omega)).le (choose_cast_pos (by omega)).le) (div_nonneg (choose_cast_pos (by omega)).le (choose_cast_pos (by omega)).le)

theorem shift_lt {r s k l : ℕ} (a b : ℕ) (hrs : r ≤ s) (hlk : l < k) (hk : k+(b+1) ≤ r) :
    ((s+a).choose l : ℚ) / (s.choose (l+(b+1)) : ℚ) < ((r+a).choose k : ℚ) / (r.choose (k+(b+1)) : ℚ) := by
  rw [← chain _ ((s.choose (l+b) : ℚ)) _ (choose_cast_pos (by omega)),← chain (((r+a).choose k : ℚ)) ((r.choose (k+b) : ℚ)) _ (choose_cast_pos (by omega))]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (shift_le a b hrs hlk (by omega))
    (div_nonneg (choose_cast_pos (by omega)).le (choose_cast_pos (by omega)).le))
    (mul_lt_mul_of_pos_left (down_lt (k:=k+b) (l:=l+b) hrs (by omega) (by omega))
      (div_pos (choose_cast_pos (by omega)) (choose_cast_pos (by omega))))

theorem increasing_row_gap {r s k l a d b : ℕ} (hrs : r ≤ s) (hlk : l < k)
    (hk : k+(b+1) ≤ r)
    (hfirst : (r+a).choose k = r.choose (k+(b+1)))
    (hsecond : (s+d).choose l = s.choose (l+(b+1))) : a < d := by
  by_contra! hda
  have cmp := shift_lt a b hrs hlk hk
  have he : ((r+a).choose k : ℚ) = (r.choose (k+(b+1)) : ℚ) := by exact_mod_cast hfirst
  have he' : ((s+d).choose l : ℚ) = (s.choose (l+(b+1)) : ℚ) := by exact_mod_cast hsecond
  rw [he, div_self (choose_cast_pos hk).ne', div_lt_one (choose_cast_pos (by omega))] at cmp
  have mono : ((s+d).choose l : ℚ) ≤ ((s+a).choose l : ℚ) := by
    exact_mod_cast Nat.choose_le_choose l (by omega : s+d ≤ s+a)
  linarith

theorem box_budget (G : Finset (ℕ × ℕ)) (A B : ℕ)
    (hg : ∀ g ∈ G, 0 < g.1 ∧ 0 < g.2) :
    G.card ≤ A * B + (∑ g ∈ G, g.1) / (A+1) + (∑ g ∈ G, g.2) / (B+1) := by
  classical
  let small := G.filter fun g => g.1 ≤ A ∧ g.2 ≤ B
  let wide := G.filter fun g => A < g.1
  let tall := G.filter fun g => B < g.2
  have hs : small ⊆ Icc 1 A ×ˢ Icc 1 B := by
    intro g hm
    obtain ⟨h,hx,hy⟩ := mem_filter.mp hm
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hg g h).1,hx⟩,mem_Icc.mpr ⟨(hg g h).2,hy⟩⟩
  have hs' : small.card ≤ A*B := by simpa using card_le_card hs
  have hw : wide.card ≤ (∑ g ∈ G, g.1) / (A+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ = ∑ _g ∈ wide, (A+1) := by simp
      _ ≤ ∑ g ∈ wide, g.1 := sum_le_sum fun g h => (mem_filter.mp h).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
  have ht : tall.card ≤ (∑ g ∈ G, g.2) / (B+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ = ∑ _g ∈ tall, (B+1) := by simp
      _ ≤ ∑ g ∈ tall, g.2 := sum_le_sum fun g h => (mem_filter.mp h).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
  have cover : G ⊆ small ∪ wide ∪ tall := by
    intro g hg
    simp [small,wide,tall,hg]
    omega
  calc
    G.card ≤ _ := card_le_card cover
    _ ≤ (small ∪ wide).card + tall.card := card_union_le ..
    _ ≤ small.card + wide.card + tall.card := by gcongr; exact card_union_le ..
    _ ≤ _ := by omega

theorem local_multiplicity (r k : ℕ → ℕ) (d t A B : ℕ)
    (hr : ∀ i j, i < j → j ≤ d → r i < r j)
    (hk : ∀ i j, i < j → j ≤ d → k j < k i)
    (hv : ∀ i ≤ d, k i ≤ r i)
    (ht : ∀ i ≤ d, (r i).choose (k i) = t) :
    d ≤ A*B + (r d-r 0)/(A+1) + (k 0-k d)/(B+1) := by
  let g (i : ℕ) : ℕ × ℕ := (r (i+1)-r i,k i-k (i+1))
  have distinct : ∀ i j, i < j → j < d → g i ≠ g j := by
    intro i j hij hj eq
    have hi : i < d := by omega
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    have ri := hr i (i+1) (by omega) (by omega)
    have rj := hr j (j+1) (by omega) (by omega)
    have ki := hk i (i+1) (by omega) (by omega)
    have kj := hk j (j+1) (by omega) (by omega)
    let b := k i - k (i+1) - 1
    have ea : k (i+1)+(b+1) = k i := by dsimp [b]; omega
    have eb : k (j+1)+(b+1) = k j := by dsimp [b]; omega
    have ra : r i+(r (i+1)-r i) = r (i+1) := by omega
    have rb : r j+(r (j+1)-r j) = r (j+1) := by omega
    have h := increasing_row_gap (a:=r (i+1)-r i) (d:=r (j+1)-r j) (b:=b)
      (hr i j hij (by omega)).le (hk (i+1) (j+1) (by omega) (by omega))
      (ea ▸ hv i (by omega))
      (by rw [ra,ea,ht _ (by omega),ht _ (by omega)])
      (by rw [rb,eb,ht _ (by omega),ht _ (by omega)])
    omega
  have inj : Set.InjOn g (range d) := by
    intro i hi j hj eq
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (distinct i j h hj eq)
    · exact h
    · exact False.elim (distinct j i h hi eq.symm)
  have bound := box_budget ((range d).image g) A B (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hi := mem_range.mp hi
    have := hr i (i+1) (by omega) (by omega)
    have := hk i (i+1) (by omega) (by omega)
    dsimp [g]; omega)
  rw [card_image_of_injOn inj,card_range,sum_image inj,sum_image inj] at bound
  dsimp [g] at bound
  have telesc : ∀ n ≤ d, (∑ i ∈ range n, (r (i+1)-r i)) = r n-r 0 ∧
      (∑ i ∈ range n, (k i-k (i+1))) = k 0-k n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨er,ek⟩ := ih (by omega)
      have := hr n (n+1) (by omega) hn
      have := hk n (n+1) (by omega) hn
      have rr : r 0 ≤ r n := by
        by_cases h : n=0
        · simp [h]
        · exact (hr 0 n (by omega) (by omega)).le
      have kk : k n ≤ k 0 := by
        by_cases h : n=0
        · simp [h]
        · exact (hk 0 n (by omega) (by omega)).le
      rw [sum_range_succ,sum_range_succ,er,ek]
      omega
  obtain ⟨er,ek⟩ := telesc d le_rfl
  rwa [er,ek] at bound

lemma cube_of_budget {d R K : ℕ} (h : ∀ A B : ℕ,
    d ≤ A*B + R/(A+1) + K/(B+1)) : d^3 ≤ 32*R*K := by
  by_cases hd : d=0
  · simp [hd]
  have dp : 0 < d := by omega
  let cut (x : ℕ) := (4*x)/d
  have sm (x : ℕ) : 4*(x/(cut x+1)) < d := by
    have hu : 4*x < (cut x+1)*d := by rw [Nat.mul_comm (cut x+1)]; exact Nat.lt_mul_div_succ (4*x) dp
    have hv := Nat.div_mul_le_self x (cut x+1)
    by_contra! hbad
    have he := Nat.mul_le_mul_right (cut x+1) hbad
    nlinarith
  have e := h (cut R) (cut K)
  have f := sm R
  have g := sm K
  have hcount : d ≤ 2*(cut R*cut K) := by omega
  have row : cut R*d ≤ 4*R := Nat.div_mul_le_self ..
  have col : cut K*d ≤ 4*K := Nat.div_mul_le_self ..
  calc
    d^3 = d*(d*d) := by ring
    _ ≤ (2*(cut R*cut K))*(d*d) := Nat.mul_le_mul_right _ hcount
    _ = 2*((cut R*d)*(cut K*d)) := by ring
    _ ≤ 2*((4*R)*(4*K)) := by gcongr
    _ = 32*R*K := by ring

/- The following three lemmas are adapted from Matthew Hall's Singmaster Proof Program, 2026-12-01, PrimeFactorMultiplicity.lean. CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). Source https://doi.org/10.5281/zenodo.24730568. Adapted to the pinned Mathlib and an explicit left-half predicate. -/

/-- A product proof of the elementary binomial lower bound, kept integral. -/
theorem power_le_column_power_mul_choose (n k : ℕ) (hk : k≤n) :
    n^k ≤ k^k*n.choose k := by
  have hfactor : ∀ i∈Finset.range k, n*(k-i)≤k*(n-i) := by
    intro i hi
    have hik : i≤k := (Finset.mem_range.mp hi).le
    have hin : i≤n := hik.trans hk
    have ha := Nat.sub_add_cancel hik
    have hb := Nat.sub_add_cancel hin
    have hm := Nat.mul_le_mul_right i hk
    nlinarith
  have hp := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfactor
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range,
    ←Nat.descFactorial_eq_prod_range, ←Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_self, mul_one] at hp
  apply Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
  calc
    n^k*k.factorial ≤ k^k*(k.factorial*n.choose k) := hp
    _ = (k^k*n.choose k)*k.factorial := by ring

/-- Each full prime-power part of a binomial coefficient is at most its row. -/
theorem common_value_le_row_pow_prime_count {t n k : ℕ}
    (hn : 0<n) (hk : k≤n) (he : n.choose k=t) :
    t≤n^t.primeFactors.card := by
  have ht : t≠0 := he ▸ Nat.choose_ne_zero hk
  calc
    t = ∏ p∈t.primeFactors, p^t.factorization p := Nat.prod_primeFactors_pow_factorization ht
    _ ≤ ∏ _p∈t.primeFactors, n := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      rw [←he]
      exact Nat.pow_factorization_choose_le hn
    _ = n^t.primeFactors.card := by simp

/-- Cancelling the row's prime-count contribution gives a numerical
restriction on normalized column indices. -/
theorem normalized_column_exponential_filter {t n k s : ℕ}
    (hn : 0 < k ∧ 2*k ≤ n ∧ n.choose k = t) (hs : t.primeFactors.card≤ s) (hsk : s≤k) :
    2^k≤(2*k)^s := by
  have hkpos : 0<k := hn.1
  have hkn : k≤n := by have := hn.2.1; omega
  have hnpos : 0<n := by omega
  have hlower := power_le_column_power_mul_choose n k hkn
  have hupper := common_value_le_row_pow_prime_count hnpos hkn hn.2.2
  have hpow : n^t.primeFactors.card≤n^s := pow_le_pow_right' (by omega) hs
  have htotal : n^k≤k^k*n^s := by
    rw [hn.2.2] at hlower
    exact hlower.trans (Nat.mul_le_mul_left _ (hupper.trans hpow))
  have hcancel : n^(k-s)≤k^k := by
    apply Nat.le_of_mul_le_mul_right ?_ (by positivity : 0<n^s)
    simpa only [←pow_add, Nat.sub_add_cancel hsk] using htotal
  have hbase := Nat.pow_le_pow_left hn.2.1 (k-s)
  have hsmall : 2^(k-s)≤k^s := by
    apply Nat.le_of_mul_le_mul_right ?_ (by positivity : 0<k^(k-s))
    calc
      2^(k-s)*k^(k-s) = (2*k)^(k-s) := (mul_pow _ _ _).symm
      _ ≤ n^(k-s) := hbase
      _ ≤ k^k := hcancel
      _ = k^s*k^(k-s) := by rw [←pow_add, Nat.add_sub_of_le hsk]
  calc
    2^k = 2^s*2^(k-s) := by rw [←pow_add, Nat.add_sub_of_le hsk]
    _ ≤ 2^s*k^s := Nat.mul_le_mul_left _ hsmall
    _ = (2*k)^s := (mul_pow _ _ _).symm

theorem high_row_width {r k t s : ℕ} (hs : 0 < s)
    (h : 0 < k ∧ 2*k ≤ r ∧ r.choose k = t) (hcount : t.primeFactors.card ≤ s)
    (hdeep : 5*s ≤ k) : r^3 ≤ k^4 ∧ k^4 ≤ 6250*s^5 := by
  obtain ⟨hk, hh, he⟩ := h
  have hr : 0 < r := by omega
  have hkr : k ≤ r := by omega
  have hsk : s ≤ k := by omega
  have hroot {x y a : ℕ} (ha : 0 < a) (hxy : x^a ≤ y^a) : x ≤ y := by
    by_contra! bad
    exact (Nat.pow_lt_pow_left bad ha.ne').not_ge hxy
  constructor
  · have hhrow := (common_value_le_row_pow_prime_count hr hkr he).trans
        (pow_le_pow_right' (a := r) (by omega) hcount)
    have hhpower := power_le_column_power_mul_choose r k hkr
    rw [he] at hhpower
    have cut : r^(k-s) ≤ k^k := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hr s)
      rw [← pow_add, Nat.sub_add_cancel hsk]
      exact hhpower.trans (Nat.mul_le_mul_left _ hhrow)
    apply hroot hk
    rw [← pow_mul, ← pow_mul]
    calc
      r^(3*k) ≤ r^((k-s)*4) := Nat.pow_le_pow_right hr (by omega)
      _ = (r^(k-s))^4 := pow_mul _ _ _
      _ ≤ (k^k)^4 := Nat.pow_le_pow_left cut _
      _ = k^(4*k) := by rw [←pow_mul, Nat.mul_comm]
  · have lower := power_le_column_power_mul_choose k (5*s) hdeep
    have filt := normalized_column_exponential_filter ⟨hk, hh, he⟩ hcount hsk
    have bound := lower.trans (Nat.mul_le_mul_left ((5*s)^(5*s)) ((Nat.choose_le_two_pow k (5*s)).trans filt))
    have hmajor : (k^5)^s ≤ (6250*s^5*k)^s := by
      calc
        (k^5)^s = k^(5*s) := (pow_mul _ _ _).symm
        _ ≤ _ := bound
        _ = (((5*s)^5)*(2*k))^s := by rw [pow_mul, ← mul_pow]
        _ = _ := by congr 1; ring
    have hfinal := hroot hs hmajor
    apply Nat.le_of_mul_le_mul_right _ hk
    simpa [pow_succ] using hfinal

theorem count_convex_box {s d R K : ℕ} (hs : 0 < s)
    (hp : d^3 ≤ 32*R*K) (hr : R^3 ≤ K^4) (hk : K^4 ≤ 6250*s^5) : d ≤ 18*s := by
  have u : d^9 ≤ 32^3*K^7 := calc
    d^9 = (d^3)^3 := by ring
    _ ≤ (32*R*K)^3 := Nat.pow_le_pow_left hp _
    _ = 32^3 * R^3 * K^3 := by ring
    _ ≤ 32^3 * K^4 * K^3 := by gcongr
    _ = 32^3 * K^7 := by ring
  have v : d^36 ≤ (18*s)^36 := calc
    d^36 = (d^9)^4 := by ring
    _ ≤ (32^3*K^7)^4 := Nat.pow_le_pow_left u _
    _ = 32^12*(K^4)^7 := by ring
    _ ≤ 32^12*(6250*s^5)^7 := by gcongr
    _ = (32^12*6250^7)*s^35 := by ring
    _ ≤ 18^36*s^36 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hs (by decide))
    _ = _ := (mul_pow _ _ _).symm
  by_contra! bad
  exact (Nat.pow_lt_pow_left bad (by decide : 36 ≠ 0)).not_ge v

/- Fixed-column counting from @joe-salamy-2’s R3, based on @eskrishnaram-ai’s R1. -/
theorem card_le_of_column_cap {t d : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, 0 < rk.2 ∧ rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t ∧ rk.2 ≤ d) :
    s.card ≤ d := by
  have h : s.card ≤ (Icc (1 : ℕ) d).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨hk, _, _, hd⟩ := hs rk hrk
      exact mem_Icc.mpr ⟨hk, hd⟩
    · rintro ⟨r, k⟩ hmem ⟨r', k'⟩ hmem' hkk'
      change k = k' at hkk'
      subst k'
      obtain ⟨hk, hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨_, hr', hval', _⟩ := hs (r', k) hmem'
      exact Prod.ext (choose_row_inj hk hr hr' (hval.trans hval'.symm)) rfl
  simpa using h

private lemma strict_columns {r k l : ℕ} (hkl : k < l) (hl : 2*l ≤ r) :
    r.choose k < r.choose l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k+1 ≤ l)
  induction m with
  | zero =>
    have hratio := Nat.choose_succ_right_eq r k
    have hp := Nat.choose_pos (by omega : k ≤ r)
    have hstrict := Nat.mul_lt_mul_of_pos_left (by omega : k+1 < r-k) hp
    rw [←hratio] at hstrict
    exact (Nat.mul_lt_mul_right (by omega : 0 < k+1)).mp hstrict
  | succ m ih =>
    exact (ih (by omega) (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem row_order {t r₁ r₂ k₁ k₂ : ℕ} (h₁ : 2*k₁ ≤ r₁)
    (he₁ : r₁.choose k₁ = t) (he₂ : r₂.choose k₂ = t) (hk : k₂ < k₁) : r₁ < r₂ := by
  by_contra! hrs
  have h := (Nat.choose_le_choose k₂ hrs).trans_lt (strict_columns hk h₁)
  omega

theorem deep_count {s t : ℕ} (hs : 0 < s) (hcount : t.primeFactors.card ≤ s)
    (P : Finset (ℕ×ℕ)) (hm : ∀ x ∈ P, 5*s ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1.choose x.2 = t) :
    P.card ≤ 18*s+1 := by
  classical
  let F := P.image Prod.snd
  have hinj : Set.InjOn Prod.snd (P : Set (ℕ×ℕ)) := by
    rintro ⟨r,k⟩ hx ⟨r',l⟩ hy h
    change k=l at h
    subst l
    obtain ⟨hxk,hxr,hxe⟩ := hm (r,k) hx
    obtain ⟨_,hyr,hye⟩ := hm (r',k) hy
    exact Prod.ext (choose_row_inj (by omega) (by omega) (by omega) (hxe.trans hye.symm)) rfl
  have hcard : F.card = P.card := card_image_of_injOn hinj
  by_cases hne : P.card=0
  · omega
  let d := P.card-1
  have hc : F.card=d+1 := by dsimp [d]; omega
  let col (i : ℕ) := if hi : i≤d then F.orderEmbOfFin hc ⟨d-i,by omega⟩ else 0
  have hcol (i : ℕ) (hi : i≤d) : col i ∈ F := by
    simpa only [col, dif_pos hi] using F.orderEmbOfFin_mem hc ⟨d-i,by omega⟩
  have strict (i j : ℕ) (ij : i<j) (hj : j≤d) : col j < col i := by
    have hi : i≤d := by omega
    simp only [col,dif_pos hi,dif_pos hj]
    exact (F.orderEmbOfFin hc).strictMono (by change d-j < d-i; omega)
  have rows (i : ℕ) (hi : i≤d) : ∃ r : ℕ, (r,col i) ∈ P := by
    obtain ⟨⟨r,k⟩,hx,he⟩ := mem_image.mp (hcol i hi)
    exact ⟨r, he ▸ hx⟩
  let row (i : ℕ) := if hi : i≤d then (rows i hi).choose else 0
  have data (i : ℕ) (hi : i≤d) :
      5*s ≤ col i ∧ 2*col i ≤ row i ∧ (row i).choose (col i) = t := by
    simpa only [row,dif_pos hi] using hm _ (rows i hi).choose_spec
  have increasing (i j : ℕ) (ij : i<j) (hj : j≤d) : row i < row j := by
    obtain ⟨_,rh,eh⟩ := data i (by omega)
    exact row_order rh eh (data j hj).2.2 (strict i j ij hj)
  have pack := cube_of_budget
    (fun A B => local_multiplicity row col d t A B increasing strict
      (fun i hi => by have := (data i hi).2.1; omega) (fun i hi => (data i hi).2.2))
  have limits (i : ℕ) (hi : i≤d) : row i ^3 ≤ col i ^4 ∧ col i ^4 ≤ 6250*s^5 := by
    obtain ⟨hd,hp,he⟩ := data i hi
    exact high_row_width hs ⟨by omega,hp,he⟩ hcount hd
  have colmax : col d ≤ col 0 := by
    by_cases hz : d=0
    · simp [hz]
    · exact (strict 0 d (by omega) le_rfl).le
  have hp : d^3 ≤ 32*row d*col 0 :=
    pack.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _))
  have h := count_convex_box hs hp ((limits d le_rfl).1.trans (Nat.pow_le_pow_left colmax 4)) (limits 0 (by omega)).2
  dsimp [d] at h
  omega

/-- An explicit absolute coefficient in the linear bound as a function of the
number of distinct prime divisors. -/
theorem multiplicity_le_prime_count (t : ℕ) (ht : 1 < t) :
    OMA.S_oeis_a003016.a t ≤ 46*t.primeFactors.card := by
  classical
  let s := t.primeFactors.card
  have hs : 0 < s := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ht)
  let L := {x ∈ range (t+1) ×ˢ range (t+1) | 2*x.2 ≤ x.1 ∧ x.1.choose x.2=t}
  have hL (x : ℕ×ℕ) (hx : x∈L) : 0<x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1.choose x.2=t := by
    obtain ⟨_,hh,he⟩ := mem_filter.mp hx
    refine ⟨?_,hh,he⟩
    by_contra! hz
    rw [show x.2=0 by omega, Nat.choose_zero_right] at he
    omega
  let shallow (x : ℕ×ℕ) := x.2 < 5*s
  have lo : (L.filter shallow).card ≤ 5*s-1 := by
    apply card_le_of_column_cap
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨hk,hh,he⟩ := hL x hx
    exact ⟨hk,by omega,he,by change x.2 < 5*s at hy; omega⟩
  have deep : (L.filter fun x => ¬shallow x).card ≤ 18*s+1 := by
    apply deep_count hs (le_refl _)
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact ⟨Nat.le_of_not_gt hy,(hL x hx).2⟩
  have parts := L.card_filter_add_card_filter_not shallow
  have hdouble : OMA.S_oeis_a003016.a t ≤ 2*L.card := card_at_most_double_left_half t
  change _ ≤ 46*s
  omega

private theorem multiple_in_window {r k t p : ℕ} (hk : 0 < k) (hh : 2*k ≤ r)
    (hv : r.choose k = t) (hp : p.Prime) :
    r-k < r/(p^(t.factorization p))*(p^(t.factorization p)) := by
  let q := p^(t.factorization p)
  change r-k < r/q*q
  have hmod := choose_mod_primePower_lt hp hk (show k ≤ r by omega)
  rw [hv] at hmod
  change r % q < k at hmod
  have hd := Nat.mod_add_div r q
  rw [Nat.mul_comm q] at hd
  omega

/-- Disjoint numerator intervals at a level, restricted to rows far from zero
in units of a prime-power component chosen for that level and to levels
with more than a fixed number of distinct prime factors. -/
def H1 : Prop := ∃ P L S : ℕ, ∀ t : ℕ, 2 ≤ t → S < t.primeFactors.card → ∃ p ∈ t.primeFactors,
  ∀ a : Finset (ℕ × ℕ),
  (∀ x ∈ a, 3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1.choose x.2 = t ∧ L*p^(t.factorization p) < x.1) →
  (∀ x ∈ a, ∀ y ∈ a, x ≠ y → x.1 ≤ y.1-y.2 ∨ y.1 ≤ x.1-x.2) →
  a.card ≤ P

/-- For each level choose one prime factor. Bound the dense-column windows through
any one prescribed multiple of its full prime-power component. -/
def H2 : Prop := ∃ D : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ p ∈ t.primeFactors,
  ∀ j : ℕ, ∀ a : Finset (ℕ × ℕ),
  (∀ x ∈ a, 3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1 < 4*x.2^2 ∧ x.1.choose x.2 = t ∧
    x.1-x.2 < j*p^(t.factorization p) ∧ j*p^(t.factorization p) ≤ x.1) →
  a.card ≤ D

/-- Each of the local hypotheses follows from the original bound, with no increase in it. -/
theorem necessary (hb : ∃ B : ℕ, ∀ t : ℕ, OMA.S_oeis_a003016.a t ≤ B) : H1 ∧ H2 := by
  classical
  obtain ⟨B,hB⟩ := hb
  have subset_bound {t : ℕ} (a : Finset (ℕ × ℕ))
      (ha : ∀ x ∈ a, 3 ≤ x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1.choose x.2 = t) : a.card ≤ B := by
    apply le_trans _ (hB t)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hk,hh,hv⟩ := ha x hx
    have hrow : x.1 ≤ t := by
      have hmono := column_mono (i := 1) (show 1 ≤ x.2 by omega) hh
      simpa [hv] using hmono
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      by omega, hv⟩
  have prime_mem {t : ℕ} (ht : 2 ≤ t) : t.minFac ∈ t.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  constructor
  · refine ⟨B,0,0,fun t ht _ => ⟨t.minFac,prime_mem ht,?_⟩⟩
    intro a ha _
    exact subset_bound a (fun x hx => ⟨(ha x hx).1,(ha x hx).2.1,(ha x hx).2.2.1⟩)
  · refine ⟨B,fun t ht => ⟨t.minFac,prime_mem ht,?_⟩⟩
    intro j a ha
    exact subset_bound a (fun x hx => ⟨(ha x hx).1,(ha x hx).2.1,(ha x hx).2.2.2.1⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003016.main := by
  classical
  rintro ⟨P, L, S, hpacking⟩ ⟨D, hanchor⟩
  refine ⟨max (46*S) (2 * (2 + (P+L)*(2*D+1))), fun t => ?_⟩
  by_cases ht : 2 ≤ t
  swap
  · have : OMA.S_oeis_a003016.a t ≤ 3 := by interval_cases t <;> decide
    omega
  by_cases hmany : S < t.primeFactors.card
  swap
  · exact (multiplicity_le_prime_count t ht).trans
      ((Nat.mul_le_mul_left 46 (le_of_not_gt hmany)).trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ _)
  obtain ⟨p, hp, hD⟩ := hanchor t ht
  let q := p^(t.factorization p)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hq : 0 < q := pow_pos hprime.pos _
  apply card_le_of_deep_left_bound ht
  intro s hs
  have hdepth (m : ℕ) : (s.filter (fun x => x.1-x.2 < m ∧ m ≤ x.1)).card ≤ 2*D+1 := by
    let C := s.filter fun x => x.1-x.2 < m ∧ m ≤ x.1
    let atAnchor (j : ℕ) := C.filter fun x =>
      x.1 < 4*x.2^2 ∧ x.1-x.2 < j*q ∧ j*q ≤ x.1
    have oneAnchor (j : ℕ) : (atAnchor j).card ≤ D := by
      apply hD j
      intro x hx
      obtain ⟨hc, hd, hleft, hright⟩ := mem_filter.mp hx
      obtain ⟨_, hk, hh, hv⟩ := hs x (mem_filter.mp hc).1
      exact ⟨hk,hh,hd,hv,hleft,hright⟩
    let E := C.filter fun x => 4*x.2^2 ≤ x.1
    have hedge : E.card ≤ 1 := by
      apply point_depth (t := t) (m := m)
      intro x hx
      obtain ⟨hc, hsp⟩ := mem_filter.mp hx
      obtain ⟨hx, hm⟩ := mem_filter.mp hc
      exact ⟨hsp, (hs x hx).2.2.2, hm⟩
    have hcover : C ⊆ atAnchor (m/q) ∪ atAnchor (m/q+1) ∪ E := by
      intro x hx
      by_cases hsp : 4*x.2^2 ≤ x.1
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,hsp⟩)
      apply mem_union_left
      obtain ⟨hsx, hleft, hright⟩ := mem_filter.mp hx
      obtain ⟨_, hk, hh, hv⟩ := hs x hsx
      have hmultiple := multiple_in_window (by omega) hh hv hprime
      rcases adjacent_multiple hleft hright hq hmultiple with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, lt_of_not_ge hsp, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, lt_of_not_ge hsp, h⟩)
    change C.card ≤ _
    calc
      _ ≤ _ := card_le_card hcover
      _ ≤ (atAnchor (m/q) ∪ atAnchor (m/q+1)).card + E.card := card_union_le ..
      _ ≤ ((atAnchor (m/q)).card + (atAnchor (m/q+1)).card) + E.card :=
        Nat.add_le_add_right (card_union_le ..) _
      _ ≤ 2*D+1 := by have := oneAnchor (m/q); have := oneAnchor (m/q+1); omega
  obtain ⟨a, ha, hsep, hcount⟩ := packing s (2*D+1)
    (fun x hx => by obtain ⟨_, hk, hh, _⟩ := hs x hx; omega) hdepth
  obtain ⟨p', hp', hP⟩ := hpacking t ht hmany
  let q' := p'^(t.factorization p')
  let far (x : ℕ × ℕ) := L*q' < x.1
  have hfar : (a.filter far).card ≤ P := by
    apply hP
    · intro x hx
      obtain ⟨hxa, hf⟩ := mem_filter.mp hx
      obtain ⟨_, hk, hh, hv⟩ := hs x (ha hxa)
      exact ⟨hk, hh, hv, hf⟩
    · exact fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have hnear : (a.filter fun x => ¬ far x).card ≤ L := by
    apply quotient_packing (q := q') (L := L) (pow_pos (Nat.prime_of_mem_primeFactors hp').pos _)
    · exact fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    · intro x hx
      have hf := (mem_filter.mp hx).2
      exact le_of_not_gt hf
    · intro x hx
      obtain ⟨_, hk, hh, hv⟩ := hs x (ha (mem_filter.mp hx).1)
      exact multiple_in_window (by omega) hh hv (Nat.prime_of_mem_primeFactors hp')
  have hsplit := a.card_filter_add_card_filter_not far
  exact hcount.trans (Nat.mul_le_mul_right _ (by omega : a.card ≤ P+L))

end OMA.R_oeis_a003016_R2
