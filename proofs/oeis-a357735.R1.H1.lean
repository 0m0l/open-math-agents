import OMAReductions.R_oeis_a357735_R1

/-!
OEIS A357735, step R1.H1 (reduction by @fundedkaizen).
Credit: @damred. Source: https://oeis.org/A357735 (Sudharsan Rajendiran).
The same coverage statement was addressed earlier in @vavo's batch PR #296580.
The bounded-odd-multiple idea also occurs in the desk notes of @treybeathard-jpg
and @theopavlove. Here a finite count of all odd parts and 2-adic exponents
gives an explicit O(m log m) bound on the first occurrence of even m.
-/

namespace A357735Clock

open OMA.S_oeis_a357735 Finset

noncomputable def sm (k : ℕ) : ℕ := (terms k).sum
noncomputable def b (k : ℕ) : ℕ := OMA.S_oeis_a357735.next (terms k)

lemma more (k : ℕ) : terms (k+1) = b k :: terms k := rfl
lemma sm_step (k : ℕ) : sm (k+1) = b k + sm k := by simp [sm, more]

lemma sm_three (k : ℕ) : 3 ≤ sm k := by
  induction k with
  | zero => simp [sm, terms]
  | succ k ih => rw [sm_step]; omega

lemma old_le (k x : ℕ) (hx : x ∈ terms k) : x ≤ sm k :=
  List.single_le_sum (l := terms k) (fun _ _ => Nat.zero_le _) x hx

lemma share {d x s : ℕ} (hd : 1 < d) (hx : d ∣ x) (hs : d ∣ s) (hp : 0 < x) :
    1 < Nat.gcd x s :=
  lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left s hp) (Nat.dvd_gcd hx hs))

lemma greedy (k : ℕ) :
    0 < b k ∧ b k ∉ terms k ∧ b k ≠ sm k ∧ 1 < Nat.gcd (b k) (sm k) ∧ b k ≤ 2 * sm k := by
  let S := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ x ≠ sm k ∧ 1 < Nat.gcd x (sm k)}
  have h := sm_three k
  have hc : 2 * sm k ∈ S := by
    refine ⟨by omega, fun hx => ?_, by omega,
      share (d := sm k) (by omega) (dvd_mul_left _ _) dvd_rfl (by omega)⟩
    have := old_le k _ hx
    omega
  have hh : b k ∈ S := Nat.sInf_mem ⟨_, hc⟩
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, Nat.sInf_le hc⟩

lemma minimal {k x : ℕ} (hx : 0 < x) (hf : x ∉ terms k) (hne : x ≠ sm k)
    (hg : 1 < Nat.gcd x (sm k)) : b k ≤ x :=
  Nat.sInf_le (s := {v : ℕ | 0 < v ∧ v ∉ terms k ∧ v ≠ sm k ∧ 1 < Nat.gcd v (sm k)})
    ⟨hx, hf, hne, hg⟩

lemma len (k : ℕ) : (terms k).length = k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [more, ih, Nat.add_assoc]

lemma stable (k t i : ℕ) (hkt : k ≤ t) (hi : i < k+2) :
    (terms t).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction t, hkt using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [more, List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega), ih]

lemma one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = _
  rw [stable 0 1 0 (by decide) (by decide)]
  rfl

lemma two : a 2 = 2 := by
  change (terms 2).reverse.getD 1 0 = _
  rw [stable 0 2 1 (by decide) (by decide)]
  rfl

lemma three (k : ℕ) : a (k+3) = b k := by
  change (terms (k+3)).reverse.getD (k+2) 0 = _
  rw [stable (k+1) (k+3) (k+2) (by omega) (by omega), more, List.reverse_cons,
    List.getD_append_right _ _ _ _ (by rw [List.length_reverse, len])]
  simp [len]

lemma entries (k x : ℕ) : x ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+2 ∧ a i = x := by
  induction k with
  | zero =>
    constructor
    · intro hx
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨2, by decide, by decide, two⟩
      · exact ⟨1, by decide, by decide, one⟩
    · rintro ⟨i, hi, him, rfl⟩
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> simp [terms, one, two]
  | succ k ih =>
    rw [more, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, him, hix⟩)
      · exact ⟨k+3, by omega, le_rfl, three k⟩
      · exact ⟨i, hi, by omega, hix⟩
    · rintro ⟨i, hi, him, hix⟩
      rcases (show i = k+3 ∨ i ≤ k+2 by omega) with rfl | h
      · left; rw [← hix, three]
      · exact Or.inr ⟨i, hi, h, hix⟩

lemma positive (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases h : n < 3
  · rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> simp [one, two]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
    rw [three]
    exact (greedy k).1

lemma distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : j < 3
  · rw [show i = 1 by omega, show j = 2 by omega, one, two]
    decide
  obtain ⟨k, rfl⟩ : ∃ k, j = k+3 := ⟨j-3, by omega⟩
  rw [three]
  exact fun he => (greedy k).2.1 ((entries k _).mpr ⟨i, hi, by omega, he⟩)

lemma injective : Set.InjOn a {i | 1 ≤ i} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (distinct hi hij he).elim
  · exact hij
  · exact (distinct hj hij he.symm).elim

lemma b_inj : Function.Injective b := by
  intro i j h
  have e : a (i+3) = a (j+3) := by rw [three, three, h]
  have := injective (show 1 ≤ i+3 by omega) (show 1 ≤ j+3 by omega) e
  omega

lemma sum_large (k : ℕ) : k+3 ≤ sm k := by
  induction k with
  | zero => exact sm_three 0
  | succ k ih =>
    rw [sm_step]
    have := (greedy k).1
    omega

lemma old_lt (k x : ℕ) (hx : x ∈ terms k) : x < sm k := by
  induction k with
  | zero =>
    simp [terms] at hx
    have := sm_three 0
    omega
  | succ k ih =>
    rw [more, List.mem_cons] at hx
    rw [sm_step]
    have := (greedy k).1
    rcases hx with rfl | hx
    · have := sm_three k
      omega
    · have := ih hx; omega

/-- Exceptional terms twice the partial sum cannot be adjacent: the previous
sum itself becomes an admissible candidate at the very next turn. -/
lemma isolated (k : ℕ) (h : b k = 2 * sm k) : b (k+1) ≠ 2 * sm (k+1) := by
  have hs := sm_three k
  have he : sm (k+1) = 3 * sm k := by rw [sm_step, h]; omega
  have hf : sm k ∉ terms (k+1) := by
    rw [more, List.mem_cons]
    rintro (heq | hx)
    · omega
    · exact lt_irrefl _ (old_lt k _ hx)
  have hg := share (show 1 < sm k by omega) (dvd_refl _)
    (show sm k ∣ sm (k+1) by rw [he]; exact dvd_mul_left _ _) (by omega)
  have := minimal (by omega) hf (by omega) hg
  omega

/-- A small set of indices supporting all the odd terms. While m has not yet
appeared, an odd term either is small or makes the *next* term small. -/
lemma support {m T : ℕ} (hm : 1 ≤ m) (he : Even m) (miss : m ∉ terms (T+1)) :
    ∃ U : Finset ℕ, U.card ≤ 3*m+4 ∧ 1 ∈ U ∧ 2 ∈ U ∧
      ∀ k ≤ T, Odd (b k) ∨ Even (sm k) → b k ∈ U := by
  let A := (range (T+2)).filter fun i => b i ≤ m
  have ha : A.card ≤ m+1 := by
    rw [← card_range (m+1)]
    apply card_le_card_of_injOn b _ b_inj.injOn
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  have hit {j : ℕ} (hj : m ≤ j) (ht : j ≤ T+1) (hs : Even (sm j)) : j ∈ A := by
    have hf : m ∉ terms j := by
      intro hx
      obtain ⟨i, hi, hi', heq⟩ := (entries _ _).mp hx
      exact miss ((entries _ _).mpr ⟨i, hi, by omega, heq⟩)
    have := sum_large j
    have hv := minimal hm hf (by omega)
      (share (by decide : 1 < 2) he.two_dvd hs.two_dvd hm)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hv⟩
  let P := A.image fun i => i-1
  let B := range m ∪ A ∪ P
  let U := insert 1 (insert 2 (B.image b))
  have hc : B.card ≤ 3*m+2 := by
    have hp : P.card ≤ A.card := card_image_le
    have h₁ := card_union_le (range m) A
    have h₂ := card_union_le (range m ∪ A) P
    rw [card_range] at h₁
    dsimp [B]
    omega
  have hu : U.card ≤ 3*m+4 := by
    have hi : (B.image b).card ≤ B.card := card_image_le
    have hj := card_insert_le 2 (B.image b)
    have hl := card_insert_le 1 (insert 2 (B.image b))
    dsimp [U]
    omega
  refine ⟨U, hu, by simp [U], by simp [U], ?_⟩
  intro k hk ho
  have hb : k ∈ B := by
    rw [show B = range m ∪ A ∪ P by rfl, mem_union, mem_union]
    by_cases hkm : k < m
    · exact Or.inl (Or.inl (mem_range.mpr hkm))
    rcases Nat.even_or_odd (sm k) with hs | hs
    · exact Or.inl (Or.inr (hit (by omega) (by omega) hs))
    have hob := ho.resolve_right (Nat.not_even_iff_odd.mpr hs)
    have hn : Even (sm (k+1)) := by
      rw [sm_step, Nat.even_iff]
      rw [Nat.odd_iff] at hs hob
      omega
    exact Or.inr (mem_image.mpr ⟨k+1, hit (by omega) (by omega) hn, by omega⟩)
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem b hb))

lemma odd_old {T : ℕ} {U : Finset ℕ} (h₁ : 1 ∈ U) (h₂ : 2 ∈ U)
    (hU : ∀ i ≤ T, Odd (b i) ∨ Even (sm i) → b i ∈ U)
    {k x : ℕ} (hk : k ≤ T) (hx : x ∈ terms k) (ho : Odd x) : x ∈ U := by
  obtain ⟨i, hi, hj, rfl⟩ := (entries k x).mp hx
  by_cases hu : i < 3
  · rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rwa [one]
    · rwa [two]
  obtain ⟨v, rfl⟩ : ∃ v, i = v+3 := ⟨i-3, by omega⟩
  rw [three] at ho ⊢
  exact hU v (by omega) (Or.inl ho)

/-- Strip all powers of two. When the old sum is odd, all smaller odd
multiples of the odd part must have been used, with at most one exception. -/
lemma encode {k : ℕ} (ho : Odd (sm k)) (he : Even (b k))
    (hne : b k ≠ 2*sm k) {U : Finset ℕ}
    (hu : ∀ x ∈ terms k, Odd x → x ∈ U) :
    ∃ e d : ℕ, d ∈ U ∧ 2^e ≤ 2*U.card+3 ∧ b k = 2^e * d := by
  obtain ⟨hp, _, hb, hg, hub⟩ := greedy k
  obtain ⟨e, d, hod, h⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hd : 0 < d := by
    by_contra! hle
    rw [show d = 0 by omega, mul_zero] at h
    omega
  have he0 : 0 < e := by
    by_contra! hle
    rw [show e = 0 by omega, pow_zero, one_mul] at h
    exact Nat.not_even_iff_odd.mpr hod (h ▸ he)
  have hp2 : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he0
  have hdlt : d < b k := by
    have := Nat.mul_le_mul_right d hp2
    omega
  have hds : d ≠ sm k := by
    intro hds
    have := Nat.mul_le_mul_right d hp2
    omega
  let g := Nat.gcd (b k) (sm k)
  have gds : g ∣ sm k := Nat.gcd_dvd_right _ _
  have gdb : g ∣ 2^e * d := by rw [← h]; exact Nat.gcd_dvd_left _ _
  have gdd : g ∣ d :=
    ((Nat.coprime_two_right.mpr (ho.of_dvd_nat gds)).pow_right e).dvd_of_dvd_mul_left gdb
  have used {x : ℕ} (hx : 0 < x) (hxd : d ∣ x) (hxt : x < b k)
      (hns : x ≠ sm k) (hxo : Odd x) : x ∈ U := by
    apply hu _ _ hxo
    by_contra hf
    exact not_le_of_gt hxt (minimal hx hf hns (share hg (gdd.trans hxd) gds hx))
  refine ⟨e, d, used hd dvd_rfl hdlt hds hod, ?_, h⟩
  let f := fun j : ℕ => (2*j+1)*d
  have fi : Function.Injective f := by
    intro i j hij
    change (2*i+1)*d = (2*j+1)*d at hij
    have hh := Nat.eq_of_mul_eq_mul_right hd hij
    omega
  have hcard : (range (2^e/2)).card ≤ (insert (sm k) U).card := by
    apply card_le_card_of_injOn f _ fi.injOn
    intro j hj
    change f j ∈ insert (sm k) U
    by_cases hs : f j = sm k
    · simp [hs]
    have hj' := mem_range.mp hj
    have hlt : f j < b k := by
      rw [h]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hd
    exact mem_insert_of_mem (used (by dsimp [f]; positivity) (dvd_mul_left _ _) hlt hs
      (Odd.mul ⟨j, rfl⟩ hod))
  rw [card_range] at hcard
  have := card_insert_le (sm k) U
  omega

def budget (m : ℕ) : ℕ := (3*m+4) * (Nat.log 2 (6*m+11)+2)

/-- Before the first occurrence of m, each pair of successive terms must
contain a value from a finite set of size at most budget m. -/
theorem quantitative (m : ℕ) (hm : 1 ≤ m) (he : Even m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 * budget m + 4 ∧ a n = m := by
  let T := 2 * budget m + 1
  suffices h : m ∈ terms (T+1) by
    obtain ⟨n, ho, hb, hv⟩ := (entries _ _).mp h
    exact ⟨n, ho, by dsimp [T] at hb; omega, hv⟩
  by_contra miss
  obtain ⟨U, hu, h₁, h₂, hU⟩ := support hm he miss
  let L := Nat.log 2 (6*m+11)
  let C := (U ×ˢ range (L+1)).image (fun x : ℕ × ℕ => 2^x.2*x.1)
  have hc : C.card ≤ U.card*(L+1) := by
    have h : C.card ≤ (U ×ˢ range (L+1)).card := card_image_le
    rwa [card_product, card_range] at h
  let W := U ∪ C
  have hw : W.card ≤ budget m := by
    have hh := card_union_le U C
    have hp := Nat.mul_le_mul_right (L+2) hu
    rw [show U.card*(L+2) = U.card*(L+1)+U.card by ring] at hp
    change (U ∪ C).card ≤ (3*m+4)*(L+2)
    omega
  let Y := (range (T+1)).filter fun i => b i ≠ 2*sm i
  have hy : Y.card ≤ W.card := by
    apply card_le_card_of_injOn b _ b_inj.injOn
    intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    have hit : i ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hi)
    change b i ∈ U ∪ C
    by_cases h : Odd (b i) ∨ Even (sm i)
    · exact mem_union_left _ (hU i hit h)
    push Not at h
    obtain ⟨e, d, hd, he', hv⟩ := encode (Nat.not_even_iff_odd.mp h.2)
      (Nat.not_odd_iff_even.mp h.1) hne (U := U) (fun _ hx ho => odd_old h₁ h₂ hU hit hx ho)
    have hel : e ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    exact mem_union_right _ (mem_image.mpr
      ⟨(d,e), mem_product.mpr ⟨hd, mem_range.mpr (by dsimp; omega)⟩, hv.symm⟩)
  let Q := Y.image fun j => j-1
  have sub : range T ⊆ Y ∪ Q := by
    intro i hi
    have hit := mem_range.mp hi
    by_cases h : b i = 2*sm i
    · exact mem_union_right _ (mem_image.mpr ⟨i+1, mem_filter.mpr
        ⟨mem_range.mpr (by omega), isolated i h⟩, by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
  have ha : Q.card ≤ Y.card := card_image_le
  have hb := (card_le_card sub).trans (card_union_le Y Q)
  rw [card_range] at hb
  dsimp [T] at hb
  omega

theorem coverage (m : ℕ) (hm : 1 ≤ m) (he : Even m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  obtain ⟨n, hn, _, h⟩ := quantitative m hm he
  exact ⟨n, hn, h⟩

end A357735Clock

theorem OMA.solution : OMA.R_oeis_a357735_R1.H1 := by
  exact ⟨A357735Clock.positive, A357735Clock.injective, A357735Clock.coverage⟩
