import FormalConjectures.ErdosProblems.«785»

namespace OMA.E785CF
open Finset Filter Pointwise Erdos785
open scoped Topology Classical

noncomputable def trunc (A : Set ℕ) (n : ℕ) : Finset ℕ := (Icc 1 n).filter (· ∈ A)
def sumPair (p : ℕ × ℕ) := p.1 + p.2
def onsets (A B : Set ℕ) (p : ℕ × ℕ) := p.1 ∈ A ∧ p.2 ∈ B
noncomputable def pairs (A B : Set ℕ) (x : ℕ) := trunc A x ×ˢ trunc B x
noncomputable def inner (A B : Set ℕ) (x : ℕ) := (pairs A B x).filter (sumPair · ≤ x)
noncomputable def late (A B : Set ℕ) (x : ℕ) := (pairs A B x).filter fun p => ¬ sumPair p ≤ x
def shift (t : ℕ) (p : ℕ × ℕ) : ℕ := t - p.1 + p.2
noncomputable def misses (A B : Set ℕ) (t : ℕ) := (Icc 0 t).filter fun n => n ∉ (trunc A t ×ˢ trunc B (2 * t)).image (shift t)

lemma mem_trunc {A : Set ℕ} {a n : ℕ} : a ∈ trunc A n ↔ a ∈ A ∧ 1 ≤ a ∧ a ≤ n := by
  simp only [trunc, mem_filter, mem_Icc]; tauto

lemma count_trunc (A : Set ℕ) (n : ℕ) : (trunc A n).card = counting A n := by
  rw [counting, ← show (trunc A n : Set ℕ) = A ∩ Set.Icc 1 n by ext a; exact mem_trunc, Set.ncard_coe_finset]

lemma trunc_mono (A : Set ℕ) : Monotone (trunc A) := fun _ _ h _ ha =>
  mem_trunc.2 ⟨(mem_trunc.1 ha).1, (mem_trunc.1 ha).2.1, (mem_trunc.1 ha).2.2.trans h⟩

lemma count_atTop {A : Set ℕ} (hA : A.Infinite) (hA0 : 0 ∉ A) : Tendsto (counting A) atTop atTop :=
  tendsto_atTop_atTop.2 fun m => by
    obtain ⟨S, hS, hcard⟩ := hA.exists_subset_card_eq m
    refine ⟨S.sup id, fun n hn => ?_⟩
    rw [← hcard, ← count_trunc]
    exact card_le_card fun a ha => mem_trunc.2 ⟨hS ha, Nat.pos_of_ne_zero fun h => hA0 (h ▸ hS ha), (le_sup (f := id) ha).trans hn⟩

lemma aStar_trunc {A : Set ℕ} {n : ℕ} (hne : (trunc A n).Nonempty) :
    aStar A n ∈ trunc A n ∧ trunc A (aStar A n) = trunc A n := by
  have h : IsGreatest (A ∩ Set.Icc 1 n) ((trunc A n).max' hne) :=
    ⟨mem_trunc.1 (max'_mem _ _), fun _ ha => le_max' _ _ (mem_trunc.2 ha)⟩
  unfold aStar; rw [h.csSup_eq]
  exact ⟨mem_trunc.2 h.1, le_antisymm (trunc_mono A h.1.2.2) fun _ ha => mem_trunc.2 ⟨(mem_trunc.1 ha).1, (mem_trunc.1 ha).2.1, h.2 (mem_trunc.1 ha)⟩⟩

lemma card_pairs {A B : Set ℕ} {x : ℕ} : (pairs A B x).card = counting A x * counting B x := by
  simp [pairs, card_product, count_trunc]

lemma rep_card {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) {x r : ℕ} (hr : ∀ m ≥ r, m ∈ A + B) :
    Icc r x ⊆ (pairs A B x).image sumPair := fun n hn => by
  obtain ⟨hnr, hnx⟩ := mem_Icc.1 hn; obtain ⟨a, ha, b, hb, hab⟩ := hr n hnr
  change a + b = n at hab
  have ha0 : a ≠ 0 := fun h => hA0 (h ▸ ha); have hb0 : b ≠ 0 := fun h => hB0 (h ▸ hb)
  exact mem_image.2 ⟨(a, b), mem_product.2 ⟨mem_trunc.2 ⟨ha, by omega, by omega⟩, mem_trunc.2 ⟨hb, by omega, by omega⟩⟩, hab⟩

lemma inner_lower {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) {x r : ℕ} (hr : ∀ n ≥ r, n ∈ A + B) (hrx : r ≤ x) :
    (x : ℝ) - r ≤ (inner A B x).card := by
  have hsub : Icc r x ⊆ (inner A B x).image sumPair := fun n hn => by
    obtain ⟨p, hp, he⟩ := mem_image.1 (rep_card hA0 hB0 hr hn)
    exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, he ▸ (mem_Icc.1 hn).2⟩, he⟩
  have hc := (card_le_card hsub).trans card_image_le; rw [Nat.card_Icc] at hc
  rw [← Nat.cast_sub hrx]; exact_mod_cast (by omega : x - r ≤ (inner A B x).card)

lemma eventually_unique {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) {r : ℕ} (hr : ∀ n ≥ r, n ∈ A + B) {C : ℝ}
    (hbad : ∃ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x - x ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃! p : ℕ × ℕ, onsets A B p ∧ sumPair p = n := by
  let bad : Set ℕ := {n | ∃ p q : ℕ × ℕ, p ≠ q ∧ onsets A B p ∧ sumPair p = n ∧ onsets A B q ∧ sumPair q = n}
  have hfin : bad.Finite := by
    by_contra hinf
    obtain ⟨K, hK⟩ := exists_nat_gt (C + r)
    obtain ⟨R, hR, hRc⟩ := (Set.not_finite.1 hinf).exists_subset_card_eq K
    obtain ⟨x, hcx, hX⟩ := (hbad.and_eventually (eventually_ge_atTop (max r (R.sup id)))).exists
    have hx : r ≤ x := (le_max_left _ _).trans hX
    have hh : ∀ n ∈ R, 2 ≤ ((pairs A B x).filter (sumPair · = n)).card := fun n hn => by
      obtain ⟨p, q, hp, hpa, hpe, hqa, hqe⟩ := hR hn
      have hn' := (le_sup (f := id) hn).trans ((le_max_right _ _).trans hX)
      have hmem {u : ℕ × ℕ} (hu : onsets A B u) (hs : sumPair u ≤ x) : u ∈ pairs A B x := by
        have : u.1 ≠ 0 := fun h => hA0 (h ▸ hu.1); have : u.2 ≠ 0 := fun h => hB0 (h ▸ hu.2)
        unfold sumPair at hs; exact mem_product.2 ⟨mem_trunc.2 ⟨hu.1, by omega, by omega⟩, mem_trunc.2 ⟨hu.2, by omega, by omega⟩⟩
      have hcard := card_le_card (show {p, q} ⊆ (pairs A B x).filter (sumPair · = n) from fun u hu => by
        rcases mem_insert.1 hu with rfl | hu
        · exact mem_filter.2 ⟨hmem hpa (hpe ▸ hn'), hpe⟩
        · obtain rfl := mem_singleton.1 hu; exact mem_filter.2 ⟨hmem hqa (hqe ▸ hn'), hqe⟩)
      simpa [card_pair hp] using hcard
    have hM : R.card + ((pairs A B x).image sumPair).card ≤ (pairs A B x).card := by
      have hRS : R ⊆ (pairs A B x).image sumPair := fun n hn => by
        obtain ⟨p, hp⟩ := card_pos.1 ((by decide : 0 < 2).trans_le (hh n hn)); exact mem_image.2 ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
      rw [card_eq_sum_card_fiberwise fun _ ha => mem_image_of_mem sumPair ha]
      have hR' : R.card = ∑ n ∈ (pairs A B x).image sumPair, if n ∈ R then 1 else 0 := by
        rw [← sum_filter, show ((pairs A B x).image sumPair).filter (· ∈ R) = R by ext n; exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨hRS h, h⟩⟩]; simp
      have hS' : ((pairs A B x).image sumPair).card = ∑ _ ∈ (pairs A B x).image sumPair, (1 : ℕ) := by simp
      conv_lhs => rw [hR', hS', ← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      by_cases h : n ∈ R
      · simpa [h] using hh n h
      · obtain ⟨a, ha, he⟩ := mem_image.1 hn; simpa [h] using card_pos.2 ⟨a, mem_filter.2 ⟨ha, he⟩⟩
    have hI : x - r ≤ ((pairs A B x).image sumPair).card := by
      have hi := card_le_card (rep_card hA0 hB0 hr (x := x)); rw [Nat.card_Icc] at hi; omega
    rw [hRc, card_pairs] at hM
    have hh' : ((K + (x - r) : ℕ) : ℝ) ≤ (counting A x : ℝ) * counting B x := by exact_mod_cast (by omega : K + (x - r) ≤ counting A x * counting B x)
    simp only [Nat.cast_add, Nat.cast_sub hx] at hh'; linarith
  let T := hfin.toFinset.sup id
  refine ⟨max r (T + 1), fun n hn => ?_⟩
  have hnb : n ∉ bad := fun hb => by have := le_sup (f := id) (hfin.mem_toFinset.2 hb); have := (le_max_right r (T + 1)).trans hn; dsimp [T] at *; omega
  obtain ⟨a, ha, b, hb, he⟩ := hr n ((le_max_left _ _).trans hn)
  exact ⟨(a, b), ⟨⟨ha, hb⟩, he⟩, fun q hq => by_contra fun hne => hnb ⟨q, (a, b), hne, hq.1, hq.2, ⟨ha, hb⟩, he⟩⟩

lemma slow_count {A B : Set ℕ} (hB : B.Infinite) (hB0 : 0 ∉ B)
    (h : ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x ≤ (13 / 10 : ℝ) * x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) ≤ ε * x := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((13 / 10 : ℝ) / ε)
  filter_upwards [h, tendsto_atTop.1 (count_atTop hB hB0) K] with x hA hx
  have hx'' : (13 / 10 : ℝ) < ε * counting B x := by simpa [mul_comm] using (div_lt_iff₀ hε).1 (hK.trans_le (by exact_mod_cast hx))
  have hpos : (0 : ℝ) < counting B x := by by_contra! he; nlinarith
  exact le_of_mul_le_mul_right (hA.trans (by nlinarith [mul_nonneg (sub_nonneg.2 hx''.le) (Nat.cast_nonneg (α := ℝ) x)])) hpos

lemma moment_bound {A B : Set ℕ} {t N : ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B)
    (huniq : ∀ n ≥ N, ∃! p : ℕ × ℕ, onsets A B p ∧ sumPair p = n) (hgap : trunc A (2 * t) = trunc A t) (ht : t ∈ trunc A t) :
    ((trunc A t).card : ℝ) * ((t : ℝ) - (N + (trunc A t).card * (2 * N + 1) + N ^ 2 : ℕ)) ≤ 2 * ∑ a ∈ trunc A t, (a : ℝ) := by
  let U := trunc A t; let V := trunc B (2 * t); let P := U ×ˢ V; let M := misses A B t
  have hmiss : M.card ≤ N + U.card * (2 * N + 1) := by
    let J := Icc (t - N) (t + N); let K := range N ∪ (U ×ˢ J).image fun p => p.1 + p.2 - t
    have hl : M ⊆ K := fun n hn' => by
      obtain ⟨hn, hm⟩ := mem_filter.1 hn'
      by_cases hnN : n < N; · exact mem_union_left _ (mem_range.2 hnN)
      have hnt := (mem_Icc.1 hn).2
      have hr (a : U) : ∃ p ∈ P, sumPair p = n + (a : ℕ) := by
        obtain ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hs⟩, _⟩ := huniq (n + a) (by omega)
        have ha' := (mem_trunc.1 a.property).2.2; change u + v = n + a at hs
        refine ⟨(u, v), mem_product.2 ⟨?_, mem_trunc.2 ⟨hv, Nat.pos_of_ne_zero fun h => hB0 (h ▸ hv), by omega⟩⟩, hs⟩
        have : u ≠ 0 := fun e => hA0 (e ▸ hu); have hux : u ∈ trunc A (2 * t) := mem_trunc.2 ⟨hu, by omega, by omega⟩; rwa [hgap] at hux
      choose f hf hfe using hr
      have hmaps : ∀ a ∈ (univ : Finset U), (f a).1 ∈ U.erase t := fun a _ =>
        mem_erase.2 ⟨fun he => hm <| mem_image.2 ⟨(a, (f a).2), mem_product.2 ⟨a.property, (mem_product.1 (hf a)).2⟩, by
          have := (mem_trunc.1 a.property).2.2; have := hfe a; dsimp [sumPair, shift] at *; omega⟩, (mem_product.1 (hf a)).1⟩
      have hcard : (U.erase t).card < (univ : Finset U).card := by
        rw [card_erase_of_mem ht]; simp only [card_univ, Fintype.card_coe]; have := card_pos.2 ⟨t, ht⟩; dsimp [U] at *; omega
      obtain ⟨a, _, b, _, hab, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hp := mem_product.1 (hf a); have hq := mem_product.1 (hf b)
      have hsa := hfe a; have hsb := hfe b; dsimp [sumPair] at hsa hsb
      have ha := (mem_trunc.1 a.property).2.2; have hb := (mem_trunc.1 b.property).2.2
      have he' : shift t (a, (f a).2) = shift t (b, (f b).2) := by dsimp [shift]; omega
      have hlt : (a : ℕ) + (f b).2 < N := by
        by_contra! hw
        have hh := (huniq (a + (f b).2) hw).unique (y₁ := ((a : ℕ), (f b).2)) (y₂ := ((b : ℕ), (f a).2))
          ⟨⟨(mem_trunc.1 a.property).1, (mem_trunc.1 hq.2).1⟩, rfl⟩ ⟨⟨(mem_trunc.1 b.property).1, (mem_trunc.1 hp.2).1⟩, by dsimp [sumPair, shift] at he' ⊢; omega⟩
        exact hab (Subtype.ext (Prod.mk.inj hh).1)
      have hm' : shift t (a, (f a).2) ∈ J := mem_Icc.2 (by dsimp [shift]; omega)
      exact mem_union_right _ (mem_image.2 ⟨((f a).1, shift t (a, (f a).2)), mem_product.2 ⟨hp.1, hm'⟩, by dsimp [shift]; omega⟩)
    have hJ : J.card ≤ 2 * N + 1 := by dsimp [J]; rw [Nat.card_Icc]; omega
    exact (card_le_card hl).trans ((card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans (by
      rw [card_range, card_product]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hJ) _)))
  let T := (U ×ˢ P).filter fun z => z.1 + z.2.2 ≤ z.2.1
  let fu (u : ℕ) := T.filter fun z => z.1 = u
  let fa (a : ℕ) := T.filter fun z => z.2.1 = a
  have hlu : (T.card : ℝ) = ∑ u ∈ U, ((fu u).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := T) (t := U) (f := Prod.fst) fun z hz => (mem_product.1 (mem_filter.1 hz).1).1
  have hla : (T.card : ℝ) = ∑ a ∈ U, ((fa a).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := T) (t := U) (f := fun z => z.2.1) fun z hz => (mem_product.1 (mem_product.1 (mem_filter.1 hz).1).2).1
  have hlower (u : ℕ) (hu : u ∈ U) : (t : ℝ) + 1 - u ≤ (fu u).card + M.card := by
    have hut := (mem_trunc.1 hu).2.2
    have hi : Icc 0 (t - u) ⊆ (fu u).image (fun z => shift t z.2) ∪ M := fun n hn => by
      by_cases hnm : n ∈ M; · exact mem_union_right _ hnm
      have hnt := (mem_Icc.1 hn).2
      have hni : n ∈ P.image (shift t) := by_contra fun hh => hnm (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.zero_le _, by omega⟩, hh⟩)
      obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.1 hni; have hat := (mem_trunc.1 (mem_product.1 hab).1).2.2
      exact mem_union_left _ (mem_image.2 ⟨(u, (a, b)), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hu, hab⟩, by dsimp [shift] at he ⊢; omega⟩, rfl⟩, he⟩)
    have hc := (card_le_card hi).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
    rw [Nat.card_Icc, Nat.sub_zero] at hc
    have hcc : ((t - u + 1 : ℕ) : ℝ) ≤ (fu u).card + M.card := by exact_mod_cast hc
    push_cast [Nat.cast_sub hut] at hcc; linarith
  have hupper (a : ℕ) (_ : a ∈ U) : ((fa a).card : ℝ) ≤ a + 1 + (N : ℝ) ^ 2 := by
    let S₁ := (fa a).filter fun z => z.1 + z.2.2 < N
    let S₂ := (fa a).filter fun z => ¬ (z.1 + z.2.2 < N)
    have hparts := card_filter_add_card_filter_not (s := fa a) fun z => z.1 + z.2.2 < N
    have h₁ : S₁.card ≤ (range N ×ˢ range N).card := card_le_card_of_injOn (fun z => (z.1, z.2.2))
      (fun z hz => by have := (mem_filter.1 hz).2; exact mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 (by dsimp only; omega)⟩)
      (fun z hz w hw h => by
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj h
        exact Prod.ext he₁ (Prod.ext ((mem_filter.1 (mem_filter.1 hz).1).2.trans (mem_filter.1 (mem_filter.1 hw).1).2.symm) he₂))
    have h₂ : S₂.card ≤ (Icc 0 a).card := card_le_card_of_injOn (fun z => z.1 + z.2.2)
      (fun z hz => by have hz' := mem_filter.1 (mem_filter.1 hz).1; exact mem_Icc.2 ⟨Nat.zero_le _, (mem_filter.1 hz'.1).2.trans_eq hz'.2⟩)
      (fun z hz w hw he => by
        have hz' := mem_filter.1 (mem_filter.1 hz).1; have hw' := mem_filter.1 (mem_filter.1 hw).1
        have hz'' := mem_product.1 (mem_filter.1 hz'.1).1; have hw'' := mem_product.1 (mem_filter.1 hw'.1).1
        have h := (huniq (z.1 + z.2.2) (by have := (mem_filter.1 hz).2; omega)).unique (y₁ := (z.1, z.2.2)) (y₂ := (w.1, w.2.2))
          ⟨⟨(mem_trunc.1 hz''.1).1, (mem_trunc.1 (mem_product.1 hz''.2).2).1⟩, rfl⟩
          ⟨⟨(mem_trunc.1 hw''.1).1, (mem_trunc.1 (mem_product.1 hw''.2).2).1⟩, he.symm⟩
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj h; exact Prod.ext he₁ (Prod.ext (hz'.2.trans hw'.2.symm) he₂))
    rw [card_product, card_range, ← pow_two] at h₁; rw [Nat.card_Icc, Nat.sub_zero] at h₂
    change S₁.card + S₂.card = (fa a).card at hparts
    exact_mod_cast (by omega : (fa a).card ≤ a + 1 + N ^ 2)
  have h1 := sum_le_sum hlower; have h2 := sum_le_sum hupper
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← hlu] at h1
  rw [← hla, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  have hm' : (M.card : ℝ) ≤ ((N + U.card * (2 * N + 1) + N ^ 2 : ℕ) : ℝ) - (N : ℝ) ^ 2 := by
    have e : (M.card : ℝ) ≤ ((N + U.card * (2 * N + 1) : ℕ) : ℝ) := by exact_mod_cast hmiss
    push_cast at e ⊢; linarith
  have he := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ U.card)
  nlinarith

lemma no_large_gap {A B : Set ℕ} (hA0 : 0 ∉ A) (hB0 : 0 ∉ B) (hB : B.Infinite) {r N : ℕ} (hr : ∀ n ≥ r, n ∈ A + B)
    (huniq : ∀ n ≥ N, ∃! p : ℕ × ℕ, onsets A B p ∧ sumPair p = n)
    (hupper : ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x ≤ (13 / 10 : ℝ) * x) :
    ∀ᶠ t : ℕ in atTop, t ∈ trunc A t → trunc A (2 * t) ≠ trunc A t := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 hupper
  let η := 1 / (200 * ((2 * N + 1 : ℕ) : ℝ))
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (200 * (N + N ^ 2 + r + 1)),
    slow_count (ε := η) hB hB0 hupper (by dsimp [η]; positivity)] with t hRt htbig hslow ht hgap
  let U := trunc A t; let m := (U.card : ℝ); let S := ∑ a ∈ U, (a : ℝ)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast card_pos.2 ⟨t, ht⟩
  have htx : (0 : ℝ) < t := by exact_mod_cast (mem_trunc.1 ht).2.1
  have hMom := moment_bound hA0 hB0 huniq hgap ht
  have hbig : (200 : ℝ) * (N + (N : ℝ) ^ 2 + r + 1) ≤ t := by exact_mod_cast htbig
  have hErr : ((N + U.card * (2 * N + 1) + N ^ 2 : ℕ) : ℝ) ≤ t / 100 := by
    have hh := mul_le_mul_of_nonneg_right (by simp [U, count_trunc, hslow] : (U.card : ℝ) ≤ η * t) (by positivity : (0 : ℝ) ≤ (2 * N + 1 : ℕ))
    rw [show η * t * ((2 * N + 1 : ℕ) : ℝ) = t / 200 by dsimp [η]; field_simp] at hh
    push_cast at hh ⊢; linarith
  have hMom' : m * (t - t / 100) ≤ 2 * S := (mul_le_mul_of_nonneg_left (sub_le_sub_left hErr _) hm.le).trans hMom
  have hfib : (inner A B (2 * t)).card = ∑ a ∈ U, counting B (2 * t - a) := by
    rw [show U = trunc A (2 * t) from hgap.symm, card_eq_sum_card_fiberwise (s := inner A B (2 * t)) (t := trunc A (2 * t)) (f := Prod.fst) fun p hp => (mem_product.1 (mem_filter.1 hp).1).1]
    refine sum_congr rfl fun a ha => ?_
    let f : ℕ ↪ ℕ × ℕ := ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩
    have hf : (inner A B (2 * t)).filter (·.1 = a) = (trunc B (2 * t - a)).map f := by
      ext ⟨u, v⟩; constructor
      · intro hp; have ht' := mem_filter.1 (mem_filter.1 hp).1; have he : u = a := (mem_filter.1 hp).2; subst u
        have hm' := mem_trunc.1 (mem_product.1 ht'.1).2; have hs : a + v ≤ 2 * t := ht'.2
        exact mem_map.2 ⟨v, mem_trunc.2 ⟨hm'.1, hm'.2.1, by omega⟩, rfl⟩
      · intro hp; obtain ⟨b, hb, he⟩ := mem_map.1 hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have hbx := mem_trunc.1 hb; have ha' := (mem_trunc.1 ha).2.2
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨ha, mem_trunc.2 ⟨hbx.1, hbx.2.1, by omega⟩⟩, by change a + b ≤ 2 * t; omega⟩, rfl⟩
    rw [hf, card_map, count_trunc]
  have hLower := inner_lower hA0 hB0 hr (by omega : r ≤ 2 * t)
  rw [hfib, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hLower
  have hSum := sum_le_sum fun a (ha : a ∈ U) => by
    have ha' := (mem_trunc.1 ha).2.2
    have he : trunc A (2 * t - a) = U := le_antisymm ((trunc_mono A (by omega : 2 * t - a ≤ 2 * t)).trans_eq hgap) (trunc_mono A (by omega))
    have h := hR (2 * t - a) (hRt.trans (by omega))
    rw [← count_trunc, he, Nat.cast_sub (by omega : a ≤ 2 * t)] at h; push_cast at h; exact h
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hSum
  have := mul_le_mul_of_nonneg_left hLower hm.le
  have := mul_le_mul_of_nonneg_left (by nlinarith : (r : ℝ) ≤ t / 100) hm.le
  have := mul_pos hm htx
  change m * ∑ a ∈ U, (counting B (2 * t - a) : ℝ) ≤ (13 / 10 : ℝ) * (m * (2 * t) - S) at hSum
  linarith

end OMA.E785CF

open OMA.E785CF Finset Filter Pointwise Erdos785
open scoped Topology Classical

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.chen_fang_limsup := fun A B hA hB hA0 hB0 h hl => by
  by_contra hn; rw [tendsto_atTop] at hn; push Not at hn; obtain ⟨C, hC⟩ := hn
  have hbad : ∃ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x - x ≤ C := hC.mono fun _ hx => hx.le
  obtain ⟨r, hr⟩ := eventually_atTop.1 h; obtain ⟨s, hs⟩ := eventually_atTop.1 h.symm
  obtain ⟨N, hN⟩ := eventually_unique hA0 hB0 hr hbad
  obtain ⟨M, hM⟩ := eventually_unique hB0 hA0 hs (hbad.mono fun _ hx => by simpa [mul_comm] using hx)
  have hupper : ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x ≤ (13 / 10 : ℝ) * x := by
    have hS : (17 / 10 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hE := eventually_lt_of_limsup_lt (hl.trans (EReal.coe_lt_coe_iff.2 (by linarith : 3 - Real.sqrt 3 < (13 / 10 : ℝ))))
    filter_upwards [hE, eventually_gt_atTop (0 : ℕ)] with x hx hx1
    exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < x)).1 (EReal.coe_lt_coe_iff.1 hx)).le
  have hupper' : ∀ᶠ x : ℕ in atTop, (counting B x : ℝ) * counting A x ≤ (13 / 10 : ℝ) * x :=
    hupper.mono fun _ hx => by rwa [mul_comm (counting B _ : ℝ)]
  have star_atTop {S : Set ℕ} (hS : S.Infinite) (hS0 : 0 ∉ S) : Tendsto (aStar S) atTop atTop :=
    tendsto_atTop_atTop.2 fun m => by
      obtain ⟨a, ha, hm⟩ := hS.exists_notMem_finset (Iio m)
      exact ⟨a, fun n hn => (by simpa using hm : m ≤ a).trans <| by
        have he : a ∈ trunc S n := mem_trunc.2 ⟨ha, Nat.pos_of_ne_zero fun h => hS0 (h ▸ ha), hn⟩
        exact (mem_trunc.1 ((aStar_trunc ⟨a, he⟩).2 ▸ he)).2.2⟩
  have hnoA := (star_atTop hA hA0).eventually (no_large_gap hA0 hB0 hB hr hN hupper)
  have hnoB := (star_atTop hB hB0).eventually (no_large_gap hB0 hA0 hA hs hM hupper')
  have hgap : ∀ᶠ x : ℕ in atTop, (counting A x : ℝ) * counting B x - x ≤ C →
      trunc A (x / 2) = trunc A x ∨ trunc B (x / 2) = trunc B x := by
    obtain ⟨K, hK⟩ := exists_nat_gt (C + r)
    let ε := 1 / ((100 : ℝ) * (K + 1 : ℕ))
    have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := tendsto_atTop_atTop.2 fun m => ⟨m * 2, fun _ hn => (Nat.le_div_iff_mul_le (by decide)).2 hn⟩
    filter_upwards [eventually_ge_atTop (100 * (r + 1)), hdiv.eventually hupper,
      slow_count (ε := ε) hB hB0 hupper (by dsimp [ε]; positivity),
      slow_count (ε := ε) hA hA0 hupper' (by dsimp [ε]; positivity)] with x hx hy hAx hBx hbad'
    let y := x / 2; let U := trunc A x; let V := trunc B x; let U₀ := trunc A y; let V₀ := trunc B y
    have hU : U₀ ⊆ U := trunc_mono A (Nat.div_le_self _ _); have hV : V₀ ⊆ V := trunc_mono B (Nat.div_le_self _ _)
    by_contra! hgap
    let c := (U \ U₀).card; let d := (V \ V₀).card
    have hc : 0 < c := card_pos.2 (sdiff_nonempty.2 fun hh => hgap.1 (le_antisymm hU hh))
    have hd : 0 < d := card_pos.2 (sdiff_nonempty.2 fun hh => hgap.2 (le_antisymm hV hh))
    have hT : (U \ U₀) ×ˢ (V \ V₀) ⊆ late A B x := fun p hp => by
      obtain ⟨ha, hb⟩ := mem_product.1 hp; obtain ⟨ha', ha''⟩ := mem_sdiff.1 ha; obtain ⟨hb', hb''⟩ := mem_sdiff.1 hb
      have hpa := mem_trunc.1 ha'; have hpb := mem_trunc.1 hb'
      have : y < p.1 := by by_contra! he; exact ha'' (mem_trunc.2 ⟨hpa.1, hpa.2.1, he⟩)
      have : y < p.2 := by by_contra! he; exact hb'' (mem_trunc.2 ⟨hpb.1, hpb.2.1, he⟩)
      exact mem_filter.2 ⟨mem_product.2 ⟨ha', hb'⟩, by dsimp [sumPair, y] at *; omega⟩
    have hTc' : (c : ℝ) * d ≤ (late A B x).card := by exact_mod_cast (card_product _ _).symm.trans_le (card_le_card hT)
    have hL : ((late A B x).card : ℝ) ≤ (counting A x : ℝ) * counting B x - x + r := by
      have he := card_filter_add_card_filter_not (s := pairs A B x) (sumPair · ≤ x)
      rw [card_pairs] at he
      have he' : ((inner A B x).card : ℝ) + (late A B x).card = (counting A x : ℝ) * counting B x := by exact_mod_cast he
      linarith [inner_lower hA0 hB0 hr (by omega : r ≤ x)]
    have hcd : (c : ℝ) * d ≤ C + r := by linarith
    have hcK : (c : ℝ) ≤ K := (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)).trans (hcd.trans hK.le)
    have hdK : (d : ℝ) ≤ K := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hc)).trans (hcd.trans hK.le)
    have huEq : (c : ℝ) = (counting A x : ℝ) - counting A y := by
      dsimp [c]; rw [card_sdiff_of_subset hU, Nat.cast_sub (card_le_card hU)]; simp [U, U₀, count_trunc]
    have hvEq : (d : ℝ) = (counting B x : ℝ) - counting B y := by
      dsimp [d]; rw [card_sdiff_of_subset hV, Nat.cast_sub (card_le_card hV)]; simp [V, V₀, count_trunc]
    have hP' : (x : ℝ) - r ≤ (counting A x : ℝ) * counting B x :=
      (inner_lower hA0 hB0 hr (by omega : r ≤ x)).trans (by exact_mod_cast (card_filter_le ..).trans_eq card_pairs)
    have hca : (counting A y : ℝ) ≤ counting A x := by exact_mod_cast (by rw [← count_trunc, ← count_trunc]; exact card_le_card hU : counting A y ≤ counting A x)
    have hh₁ := mul_le_mul_of_nonneg_right hcK (Nat.cast_nonneg (α := ℝ) (counting B x))
    have hh₂ := mul_le_mul hdK hca (by positivity) (by positivity)
    rw [huEq] at hh₁; rw [hvEq] at hh₂
    have hKε : (K : ℝ) * ε ≤ 1 / 100 := by dsimp [ε]; push_cast; rw [mul_one_div]; exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have hkn : (K : ℝ) * ((counting A x : ℝ) + counting B x) ≤ 2 * (x / 100) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hAx hBx) (Nat.cast_nonneg (α := ℝ) K)
      have := mul_le_mul_of_nonneg_right hKε (Nat.cast_nonneg (α := ℝ) x); nlinarith
    have hy' : (y : ℝ) ≤ x / 2 := by
      have : (y : ℝ) * 2 ≤ x := by exact_mod_cast Nat.div_mul_le_self x 2
      linarith
    have hr' : (r : ℝ) ≤ x / 100 := by
      have : (100 : ℝ) * (r + 1) ≤ x := by exact_mod_cast hx
      linarith
    have hx' : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    change (counting A y : ℝ) * counting B y ≤ (13 / 10 : ℝ) * y at hy; nlinarith
  obtain ⟨x, hbx, hxA, hxB, hgx, hacx, hbcx⟩ := (hbad.and_eventually (hnoA.and (hnoB.and (hgap.and ((tendsto_atTop.1 (count_atTop hA hA0) 1).and (tendsto_atTop.1 (count_atTop hB hB0) 1)))))).exists
  have star_gap {S : Set ℕ} (hne : (trunc S x).Nonempty) (hgp : trunc S (x / 2) = trunc S x) :
      aStar S x ∈ trunc S (aStar S x) ∧ trunc S (2 * aStar S x) = trunc S (aStar S x) := by
    obtain ⟨ht, he⟩ := aStar_trunc hne; have ht2 := (mem_trunc.1 (hgp ▸ ht)).2.2
    exact ⟨he ▸ ht, le_antisymm (he ▸ trunc_mono S (by omega)) (trunc_mono S (by omega))⟩
  rcases hgx hbx with hA' | hB'
  · obtain ⟨ht, he⟩ := star_gap (card_pos.1 (by rw [count_trunc]; omega)) hA'; exact hxA ht he
  · obtain ⟨ht, he⟩ := star_gap (card_pos.1 (by rw [count_trunc]; omega)) hB'; exact hxB ht he
