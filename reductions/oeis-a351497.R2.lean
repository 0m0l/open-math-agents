import OMAStatements.S_oeis_a351497

/-!
# A351497 via the two largest values
Credit: @mariebks

Sequence statement by Sudharsan Rajendiran, https://oeis.org/A351497.
The history-free jump rule is due to @aukaukauk (notes 968470 and 970170).
The construction of the greedy solution through greedy_exists is adapted
from @pat198707's reduction in PR #191792, which in turn credits @aukaukauk.
Source: https://github.com/pat198707/open-math-agents/blob/ac690900b26f79ad16ac921dd4a3530920270f46/reductions/oeis-a351497.R1.lean

The two recurrence questions here are entirely about an ordered pair of
integers. They need no list of past terms. We also separate the divisibility
test on the smaller value from the coprimality test on the larger one.
-/

namespace OMA.R_oeis_a351497_R2

open OMA.S_oeis_a351497 Finset

lemma largest_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    largest c n = largest d n := by
  unfold largest
  exact Finset.sup_congr rfl (fun j hj => h j (Finset.mem_range.1 hj))

lemma second_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, c j = d j) :
    second c n = second d n := by
  unfold second
  rw [largest_congr h, Finset.image_congr (fun j hj => h j (Finset.mem_range.1 hj))]

lemma largest_succ (c : ℕ → ℕ) (n : ℕ) : largest c (n + 1) = max (largest c n) (c n) := by
  unfold largest
  rw [Finset.range_add_one, Finset.sup_insert]
  exact max_comm _ _

lemma largest_mem (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) :
    largest c n ∈ (Finset.range n).image c := by
  unfold largest
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0, Finset.mem_range.2 hn⟩ c
  rw [he]
  exact Finset.mem_image_of_mem c hj

lemma le_largest (c : ℕ → ℕ) {n j : ℕ} (hj : j < n) : c j ≤ largest c n := by
  unfold largest
  exact Finset.le_sup (f := c) (Finset.mem_range.2 hj)

lemma second_succ (c : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (hf : ∀ j < n, c j ≠ c n) :
    second c (n + 1) =
      if largest c n < c n then largest c n else max (second c n) (c n) := by
  have hx : c n ∉ (Finset.range n).image c := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    exact fun j hj => hf j hj
  have hL := largest_mem c n hn
  unfold second
  rw [largest_succ, Finset.range_add_one, Finset.image_insert]
  split_ifs with h
  · rw [max_eq_right h.le, Finset.erase_insert hx]
    unfold largest
    rw [Finset.sup_image]
    rfl
  · have hne : c n ≠ largest c n := by
      intro he
      exact hx (he ▸ hL)
    have hle : c n ≤ largest c n := by omega
    rw [max_eq_left hle, Finset.erase_insert_of_ne hne, Finset.sup_insert]
    exact max_comm _ _

lemma exists_greedy : ∃ c : ℕ → ℕ, ∀ n, c n = if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)} := by
  let G : ℕ → (ℕ → ℕ) → ℕ := fun n c => if n < 3 then n + 1 else
    sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n)}
  have hG : ∀ n (c d : ℕ → ℕ), (∀ j < n, c j = d j) → G n c = G n d := by
    intro n c d h
    simp only [G]
    split_ifs
    · rfl
    · congr 1
      ext y
      simp only [Set.mem_ofPred_eq, second_congr h, largest_congr h]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [← h j hj]; exact h2 j hj, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun j hj => by rw [h j hj]; exact h2 j hj, h3, h4⟩
  let F : (n : ℕ) → ((j : ℕ) → j < n → ℕ) → ℕ :=
    fun n f => G n (fun j => if h : j < n then f j h else 0)
  refine ⟨WellFounded.fix (wellFounded_lt (α := ℕ)) F, fun n => ?_⟩
  rw [WellFounded.fix_eq]
  exact hG n _ _ (fun j hj => by simp [hj])

lemma nonempty_choice (c : ℕ → ℕ) (n : ℕ) (h2 : 2 ≤ second c n)
    (hcop : Nat.Coprime (second c n) (largest c n)) :
    ∃ y, 0 < y ∧ (∀ j < n, c j ≠ y) ∧ 1 < Nat.gcd y (second c n) ∧
      Nat.Coprime y (largest c n) := by
  have hp : (second c n).minFac.Prime := Nat.minFac_prime (by omega)
  have hps : (second c n).minFac ∣ second c n := Nat.minFac_dvd _
  have hpL : ¬ (second c n).minFac ∣ largest c n := by
    intro h
    have h' := Nat.dvd_gcd hps h
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h'
    exact hp.one_lt.ne' h'
  refine ⟨(second c n).minFac ^ (largest c n + 1), pow_pos hp.pos _, ?_, ?_, ?_⟩
  · intro j hj he
    have h1 := le_largest c hj
    have h2 : largest c n + 1 < (second c n).minFac ^ (largest c n + 1) :=
      Nat.lt_pow_self hp.one_lt
    omega
  · have hd : (second c n).minFac ∣ Nat.gcd ((second c n).minFac ^ (largest c n + 1)) (second c n) :=
      Nat.dvd_gcd (dvd_pow_self _ (Nat.succ_ne_zero _)) hps
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
    have := hp.two_le
    omega
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpL)

theorem greedy_exists : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧
    second c 3 = 2 ∧ largest c 3 = 3 ∧ (∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y) := by
  obtain ⟨c, hc⟩ := exists_greedy
  have c0 : c 0 = 1 := by rw [hc]; rfl
  have c1 : c 1 = 2 := by rw [hc]; rfl
  have c2 : c 2 = 3 := by rw [hc]; rfl
  have hcn : ∀ n, 3 ≤ n → c n = sInf {y : ℕ | 0 < y ∧ (∀ j < n, c j ≠ y) ∧
      1 < Nat.gcd y (second c n) ∧ Nat.Coprime y (largest c n)} := by
    intro n hn
    rw [hc n, if_neg (by omega)]
  have hspec : ∀ n, 3 ≤ n → 2 ≤ second c n → Nat.Coprime (second c n) (largest c n) →
      0 < c n ∧ (∀ j < n, c j ≠ c n) ∧ 1 < Nat.gcd (c n) (second c n) ∧
        Nat.Coprime (c n) (largest c n) := by
    intro n hn h2 hcop
    have hne := nonempty_choice c n h2 hcop
    rw [hcn n hn]
    exact Nat.sInf_mem hne
  have key : ∀ n, 3 ≤ n → 2 ≤ second c n ∧ Nat.Coprime (second c n) (largest c n) ∧
      (∀ j k, j < k → k < n → c j ≠ c k) ∧ ∀ j < n, 0 < c j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have l0 : largest c 0 = 0 := by simp [largest]
      have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
      have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
      have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
      have s2 : second c 2 = 1 := by
        rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
          l1, c1]
        rfl
      have s3 : second c 3 = 2 := by
        rw [second_succ c 2 (by omega)
          (by intro j hj; interval_cases j <;> simp [c0, c1, c2]), l2, c2]
        rfl
      refine ⟨by rw [s3], by rw [s3, l3]; decide, ?_, ?_⟩
      · intro j k hjk hk
        interval_cases k <;> interval_cases j <;> simp [c0, c1, c2]
      · intro j hj
        interval_cases j <;> simp [c0, c1, c2]
    | succ n hn ih =>
      obtain ⟨hs2, hcop, hdist, hpos⟩ := ih
      obtain ⟨hp, hfresh, hg, hco⟩ := hspec n hn hs2 hcop
      have hL3 : 3 ≤ largest c n := by
        have := le_largest c (show 2 < n by omega)
        rw [c2] at this
        exact this
      have hcn2 : 2 ≤ c n := by
        have := Nat.gcd_le_left (second c n) hp
        omega
      rw [second_succ c n (by omega) hfresh, largest_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs with h
        · omega
        · exact le_max_of_le_left hs2
      · split_ifs with h
        · rw [max_eq_right h.le]
          exact hco.symm
        · rw [max_eq_left (show c n ≤ largest c n by omega)]
          rcases le_total (second c n) (c n) with h' | h'
          · rw [max_eq_right h']
            exact hco
          · rw [max_eq_left h']
            exact hcop
      · intro j k hjk hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · exact hdist j k hjk hk
        · subst hk
          exact hfresh j hjk
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hpos j hj
        · subst hj
          exact hp
  have hspec' : ∀ n, 3 ≤ n → 0 < c n ∧ (∀ j < n, c j ≠ c n) ∧
      1 < Nat.gcd (c n) (second c n) ∧ Nat.Coprime (c n) (largest c n) := by
    intro n hn
    obtain ⟨h2, hcop, -, -⟩ := key n hn
    exact hspec n hn h2 hcop
  have hpos : ∀ n, 0 < c n := by
    intro n
    exact (key (n + 3) (by omega)).2.2.2 n (by omega)
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key (b + 3) (by omega)).2.2.1 a b h (by omega) hab
    · exact (key (a + 3) (by omega)).2.2.1 b a h (by omega) hab.symm
  have hValid : Valid c := by
    refine ⟨c0, c1, c2, hpos, hinj, fun k hk => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := hspec' k hk
    exact ⟨h3, h4⟩
  have hLex : LexLeast c := by
    unfold LexLeast
    intro d hd hex
    obtain ⟨i, hagree, hlt⟩ := hex
    obtain ⟨d0, d1, d2, dpos, dinj, drule⟩ := hd
    by_cases hi : i < 3
    · interval_cases i
      · rw [d0, c0] at hlt; omega
      · rw [d1, c1] at hlt; omega
      · rw [d2, c2] at hlt; omega
    · have hmem : d i ∈ {y : ℕ | 0 < y ∧ (∀ j < i, c j ≠ y) ∧
          1 < Nat.gcd y (second c i) ∧ Nat.Coprime y (largest c i)} := by
        have hs : second d i = second c i := second_congr hagree
        have hl : largest d i = largest c i := largest_congr hagree
        obtain ⟨r1, r2⟩ := drule i (by omega)
        refine ⟨dpos i, fun j hj he => ?_, hs ▸ r1, hl ▸ r2⟩
        have := dinj ((hagree j hj).trans he)
        omega
      have := Nat.sInf_le hmem
      rw [← hcn i (by omega)] at this
      omega
  have l0 : largest c 0 = 0 := by simp [largest]
  have l1 : largest c 1 = 1 := by rw [largest_succ, l0, c0]; rfl
  have l2 : largest c 2 = 2 := by rw [largest_succ, l1, c1]; rfl
  have l3 : largest c 3 = 3 := by rw [largest_succ, l2, c2]; rfl
  have s2 : second c 2 = 1 := by
    rw [second_succ c 1 (by omega) (by intro j hj; interval_cases j; rw [c0, c1]; omega),
      l1, c1]
    rfl
  have s3 : second c 3 = 2 := by
    rw [second_succ c 2 (by omega) (by intro j hj; interval_cases j <;> simp [c0, c1, c2]),
      l2, c2]
    rfl
  refine ⟨c,hValid,hLex,s3,l3,?_⟩
  intro k hk y hy hf hg hcop
  rw [hcn k hk]
  exact Nat.sInf_le ⟨hy,hf,hg,hcop⟩

theorem previous {c : ℕ → ℕ} {i k : ℕ} (hi : i < k) :
    c i ≤ second c k ∨ c i = largest c k := by
  by_cases hh : c i = largest c k
  · exact Or.inr hh
  · apply Or.inl
    unfold second
    exact le_sup (f := id) (mem_erase.mpr ⟨hh,mem_image_of_mem c (mem_range.mpr hi)⟩)

theorem clock_bound {c : ℕ → ℕ} (h : Valid c) (k : ℕ) :
    k ≤ second c k + 1 := by
  have hs : (range k).image c ⊆ insert (largest c k) (Icc 1 (second c k)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases previous (c := c) (mem_range.mp hi) with he|he
    · exact mem_insert_of_mem (mem_Icc.mpr ⟨h.2.2.2.1 i,he⟩)
    · exact mem_insert.mpr (Or.inl he)
  have hb := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_image_of_injective _ h.2.2.2.2.1, card_range, Nat.card_Icc] at hb
  omega

theorem state_fixed {c : ℕ → ℕ} (h : Valid c) {k i : ℕ} (hk : 3 ≤ k)
    (hi : k ≤ i) (hs : second c k < largest c k)
    (hsmall : ∀ j, k ≤ j → j < i → c j ≤ second c k) :
    second c i = second c k ∧ largest c i = largest c k := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ i hi ih =>
    obtain ⟨h1,h2⟩ := ih fun j hj hj' => hsmall j hj (by omega)
    have hh := hsmall i hi (by omega)
    have hf : ∀ j < i, c j ≠ c i := fun j hj he => hj.ne (h.2.2.2.2.1 he)
    rw [second_succ c i (by omega) hf, largest_succ, h1, h2, if_neg (by omega)]
    omega

theorem first_jump {c : ℕ → ℕ} (h : Valid c) {k : ℕ} (hk : 3 ≤ k)
    (hs : second c k < largest c k) :
    ∃ i ≥ k, second c k < c i ∧
      ∀ t, k ≤ t → t ≤ i → second c t = second c k ∧ largest c t = largest c k := by
  have hex : ∃ i, k ≤ i ∧ second c k < c i := by
    by_contra! hno
    let t := k + second c k + 2
    have ht : k ≤ t := by unfold t; omega
    have hb := (state_fixed h hk ht hs (fun j hj _ => hno j hj)).1
    have hh := clock_bound h t
    unfold t at *
    omega
  obtain ⟨h1,h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,h1,h2,?_⟩
  intro t ht hti
  apply state_fixed h hk ht hs
  intro j hj hjt
  exact le_of_not_gt fun hh => (Nat.find_min hex (show j < Nat.find hex by omega)) ⟨hj,hh⟩


theorem at_jump {c : ℕ → ℕ} (h : Valid c)
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y)
    {i : ℕ} (hi : 3 ≤ i) (hl : 2 ≤ second c i)
    (hb : second c i < largest c i) (hc : second c i < c i) :
    (∀ y : ℕ, second c i < y → 1 < Nat.gcd y (second c i) →
        Nat.Coprime y (largest c i) → c i ≤ y) ∧
    second c (i+1) = min (largest c i) (c i) ∧
    largest c (i+1) = max (largest c i) (c i) ∧
    2 ≤ second c (i+1) ∧ second c (i+1) < largest c (i+1) := by
  have hf : ∀ j < i, c j ≠ c i := fun j hj he => hj.ne (h.2.2.2.2.1 he)
  have hne : c i ≠ largest c i := by
    intro he
    obtain ⟨j,hj,he'⟩ := mem_image.mp (largest_mem c i (by omega))
    exact hf j (mem_range.mp hj) (he'.trans he.symm)
  refine ⟨?_,?_⟩
  · intro y hy hg hco
    refine hmin i hi y (by omega) ?_ hg hco
    intro j hj he
    rcases previous (c := c) hj with hle|he'
    · omega
    · have hh : y = largest c i := he.symm.trans he'
      rw [hh] at hco
      have ht := hco.gcd_eq_one
      rw [Nat.gcd_self] at ht
      omega
  · rw [second_succ c i (by omega) hf, largest_succ]
    split_ifs <;> omega

/-- The exact changes in the two leading positions are the orbit of a rule
with no reference to the previously used values. -/
theorem jump_orbit {c : ℕ → ℕ} (h : Valid c)
    (hs0 : second c 3 = 2) (hm0 : largest c 3 = 3)
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y) :
    ∃ s M x t : ℕ → ℕ,
      (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) ∧
      (∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1)) := by
  have hex (k : ℕ) : ∃ i : ℕ, 3 ≤ k → second c k < largest c k →
      k ≤ i ∧ second c k < c i ∧ second c i = second c k ∧ largest c i = largest c k := by
    by_cases hk : 3 ≤ k ∧ second c k < largest c k
    · obtain ⟨i,hi,he,hf⟩ := first_jump h hk.1 hk.2
      exact ⟨i,fun _ _ => ⟨hi,he,hf i hi le_rfl⟩⟩
    · exact ⟨k,fun a b => (hk ⟨a,b⟩).elim⟩
  choose g hg using hex
  let t : ℕ → ℕ := Nat.rec (g 3) (fun _ i => g (i+1))
  have hzero : t 0 = g 3 := rfl
  have hnext (j : ℕ) : t (j+1) = g (t j + 1) := rfl
  have hbase := hg 3 le_rfl (by omega)
  have good (j : ℕ) : 3 ≤ t j ∧ 2 ≤ second c (t j) ∧ second c (t j) < largest c (t j) ∧
      second c (t j) < c (t j) := by
    induction j with
    | zero => rw [hzero]; omega
    | succ j ih =>
      have hu := at_jump h hmin ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      obtain ⟨h1,h2⟩ := hu.2.2.2
      have hj := hg (t j+1) (by omega) h2
      rw [hnext]
      omega
  refine ⟨fun j => second c (t j),fun j => largest c (t j),fun j => c (t j),t,
    ⟨?_,?_,?_⟩,?_⟩
  all_goals dsimp only
  · rw [hzero,hbase.2.2.1,hs0]
  · rw [hzero,hbase.2.2.2,hm0]
  · intro j
    obtain ⟨hi,hl,hb,hc⟩ := good j
    obtain ⟨hopt,hs,hm,_,h'⟩ := at_jump h hmin hi hl hb hc
    have hh := hg (t j+1) (by omega) h'
    obtain ⟨h1,h2⟩ := h.2.2.2.2.2 (t j) hi
    refine ⟨hc,h1,h2,hopt,?_,?_⟩
    · rw [hnext,hh.2.2.1,hs]
    · rw [hnext,hh.2.2.2,hm]
  · intro j
    obtain ⟨hi,hl,hb,hc⟩ := good j
    have ht := (at_jump h hmin hi hl hb hc).2.2.2.2
    have hh := hg (t j+1) (by omega) ht
    exact ⟨hi,rfl,rfl,rfl,hl,hb,clock_bound h _,by rw [hnext]; omega⟩

/-- The smaller leader increases strictly at every jump. -/
theorem increasing {s M x : ℕ → ℕ} (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) :
    StrictMono s ∧ ∀ j, j+2 ≤ s j ∧ s j < M j := by
  have h (j : ℕ) : s j < M j ∧ s j < s (j+1) := by
    induction j with
    | zero =>
      have h0 := orbit.1
      have h1 := orbit.2.1
      obtain ⟨hh,_,_,_,he,_⟩ := orbit.2.2 0
      omega
    | succ j ih =>
      obtain ⟨hx,_,hc,_,he,hf⟩ := orbit.2.2 j
      have hne : x j ≠ M j := by
        intro h'
        have ht := hc.gcd_eq_one
        rw [h',Nat.gcd_self] at ht
        have hpos := (orbit.2.2 j).2.1
        rw [h'] at hpos
        have hle := Nat.gcd_le_left (s j) (show 0 < M j by omega)
        omega
      obtain ⟨hh,_,_,_,h',_⟩ := orbit.2.2 (j+1)
      omega
  refine ⟨strictMono_nat_of_lt_succ (fun i => (h i).2),fun j => ⟨?_,(h j).1⟩⟩
  induction j with
  | zero => have := orbit.1; omega
  | succ j ih => have := (h j).2; omega

/-- Among the indices from a to b one is eligible, even if the two
endpoint conditions hold at very different times. -/
theorem exit_window {s M x : ℕ → ℕ} (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    {m a b : ℕ} (hm : 1 ≤ m) (hab : a ≤ b)
    (ha : 1 < Nat.gcd m (s a)) (hb : Nat.Coprime m (M b)) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ 1 < Nat.gcd m (s j) ∧ Nat.Coprime m (M j) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a,le_rfl,le_rfl,ha,hb⟩
  | succ b hab ih =>
    by_cases hp : Nat.Coprime m (M b)
    · obtain ⟨j,h1,h2,h3,h4⟩ := ih hp
      exact ⟨j,h1,by omega,h3,h4⟩
    have hg : 1 < Nat.gcd m (M b) := by
      have hpos := Nat.gcd_pos_of_pos_left (M b) hm
      change Nat.gcd m (M b) ≠ 1 at hp
      omega
    obtain ⟨_,_,_,_,hs,hM⟩ := orbit.2.2 b
    have hgt : M b < x b := by
      by_contra! hx
      rw [hM,max_eq_left hx] at hb
      exact hp hb
    rw [min_eq_left hgt.le] at hs
    exact ⟨b+1,by omega,le_rfl,by rwa [hs],hb⟩

/-- A finite certificate for actual occurrence of m. -/
theorem found_by {c s M x t : ℕ → ℕ}
    (hmin : ∀ k : ℕ, 3 ≤ k → ∀ y : ℕ, 0 < y → (∀ j < k, c j ≠ y) →
        1 < Nat.gcd y (second c k) → Nat.Coprime y (largest c k) → c k ≤ y)
    (orbit : s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j))
    (timed : ∀ j, 3 ≤ t j ∧ s j = second c (t j) ∧ M j = largest c (t j) ∧
      x j = c (t j) ∧ 2 ≤ s j ∧ s j < M j ∧ t j ≤ s j + 1 ∧ t j < t (j+1))
    {m a b : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) (hs : m ≤ s a)
    (ha : 1 < Nat.gcd m (s a)) (hb : Nat.Coprime m (M b)) :
    ∃ i ≤ s b, c i = m := by
  obtain ⟨j,h1,h2,hg,hc⟩ := exit_window orbit hm hab ha hb
  obtain ⟨ht,he,he',hx,_,_,hbound,_⟩ := timed j
  have hh := (increasing orbit).1.monotone
  have hlow := hh h1
  have hhigh := hh h2
  have hj := (orbit.2.2 j).1
  rw [he] at hg
  rw [he'] at hc
  by_contra! hn
  have hle := hmin (t j) ht m hm (fun i hi => hn i (by omega)) hg hc
  omega

/-- Each prime recurs on the smaller side of the two-number process. -/
def H1 : Prop := ∀ s M x : ℕ → ℕ, (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) →
    ∀ p : ℕ, p.Prime → ∀ K : ℕ, ∃ a ≥ K, p ∣ s a

/-- The larger side avoids any prescribed finite set of primes arbitrarily late. -/
def H2 : Prop := ∀ s M x : ℕ → ℕ, (s 0 = 2 ∧ M 0 = 3 ∧ ∀ j : ℕ,
      s j < x j ∧ 1 < Nat.gcd (x j) (s j) ∧ Nat.Coprime (x j) (M j) ∧
      (∀ y : ℕ, s j < y → 1 < Nat.gcd y (s j) → Nat.Coprime y (M j) → x j ≤ y) ∧
      s (j+1) = min (M j) (x j) ∧ M (j+1) = max (M j) (x j)) →
    ∀ m : ℕ, 2 ≤ m → ∀ K : ℕ, ∃ b ≥ K, Nat.Coprime m (M b)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351497.main := by
  intro h1 h2
  obtain ⟨c,hv,hl,hs,hm,hmin⟩ := greedy_exists
  obtain ⟨s,M,x,t,ho,ht⟩ := jump_orbit hv hs hm hmin
  refine ⟨c,hv,hl,fun i _ => hv.2.2.2.1 i,fun i _ j _ h => hv.2.2.2.2.1 h,?_⟩
  intro m hm'
  change 1 ≤ m at hm'
  by_cases he : m = 1
  · exact ⟨0,Set.mem_univ _,hv.1.trans he.symm⟩
  have hp := Nat.minFac_prime he
  obtain ⟨a,ha,hda⟩ := h1 s M x ho m.minFac hp m
  obtain ⟨b,hb,hcb⟩ := h2 s M x ho m (by omega) a
  have hdiv := Nat.dvd_gcd (Nat.minFac_dvd m) hda
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm') hdiv)
  have hla := ((increasing ho).2 a).1
  obtain ⟨i,_,hi⟩ := found_by hmin ho ht hm' hb (by omega) hg hcb
  exact ⟨i,Set.mem_univ _,hi⟩

end OMA.R_oeis_a351497_R2
