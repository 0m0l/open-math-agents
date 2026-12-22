import OMAStatements.S_mo_490937
import Mathlib

namespace P490937
open OMA.S_mo_490937

lemma mem_family : ∀ n p, p ∈ family n ↔ p.size = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p
    cases n with
    | zero =>
      rw [family]
      cases p <;> simp [Path.size]
    | succ n =>
      rw [family]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Prod.exists]
      cases p with
      | empty =>
        constructor
        · rintro (⟨t', ht', heq⟩ | ⟨i, a, b, _, heq⟩)
          · cases heq
          · cases heq
        · intro h
          simp [Path.size] at h
      | level t =>
        constructor
        · rintro (⟨t', ht', heq⟩ | ⟨i, a, b, _, heq⟩)
          · cases heq
            rw [Path.size, (ih n (by omega) _).1 ht']
          · cases heq
        · intro h
          simp only [Path.size] at h
          left
          exact ⟨t, (ih n (by omega) t).2 (by omega), rfl⟩
      | arch u t =>
        constructor
        · rintro (⟨t', ht', heq⟩ | ⟨i, a, b, ⟨ha, hb⟩, heq⟩)
          · cases heq
          · simp only [joinPath, Path.arch.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            have h1 := (ih i (by omega) _).1 ha
            have h2 := (ih (n - i) (by omega) _).1 hb
            have h3 := i.isLt
            simp only [Path.size]
            omega
        · intro h
          simp only [Path.size] at h
          right
          exact ⟨⟨u.size, by omega⟩, u, t, ⟨(ih _ (by omega) u).2 rfl,
            (ih _ (by omega) t).2 (by simp; omega)⟩, rfl⟩

lemma disp_cons (s : Step) (w : List Step) :
    displacement (s :: w) = (if s = Step.flat then 2 else 1) + displacement w := by
  simp [displacement]

lemma disp_append (a b : List Step) :
    displacement (a ++ b) = displacement a + displacement b := by
  simp [displacement]

lemma disp (p : Path) : displacement p.word = 2 * p.size ∧ p.word.length = p.size + p.rises := by
  induction p with
  | empty => simp [Path.word, displacement, Path.size, Path.rises]
  | level t ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Path.word, disp_cons, h1, Path.size]
      simp
      omega
    · rw [Path.word, List.length_cons, h2, Path.size, Path.rises]
      omega
  | arch u t ihu iht =>
    obtain ⟨h1, h2⟩ := ihu
    obtain ⟨h3, h4⟩ := iht
    refine ⟨?_, ?_⟩
    · rw [Path.word, disp_cons, disp_append, disp_cons, h1, h3, Path.size]
      simp
      omega
    · rw [Path.word, List.length_cons, List.length_append, List.length_cons, h2, h4, Path.size,
        Path.rises]
      omega

def Ok (r : List Step) : Prop := r = [] ∨ ∃ r', r = Step.down :: r'

lemma uniq : ∀ (p q : Path) (r s : List Step), Ok r → Ok s → p.word ++ r = q.word ++ s →
    p = q ∧ r = s := by
  intro p
  induction p with
  | empty =>
    intro q r s hr hs h
    cases q with
    | empty => exact ⟨rfl, by simpa [Path.word] using h⟩
    | level t =>
      simp only [Path.word, List.nil_append, List.cons_append] at h
      rcases hr with rfl | ⟨r', rfl⟩ <;> simp at h
    | arch u t =>
      simp only [Path.word, List.nil_append, List.cons_append] at h
      rcases hr with rfl | ⟨r', rfl⟩ <;> simp at h
  | level t ih =>
    intro q r s hr hs h
    cases q with
    | empty =>
      simp only [Path.word, List.nil_append, List.cons_append] at h
      rcases hs with rfl | ⟨s', rfl⟩ <;> simp at h
    | level t' =>
      simp only [Path.word, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih t' r s hr hs h
      exact ⟨rfl, rfl⟩
    | arch u' t' => simp [Path.word] at h
  | arch u t ihu iht =>
    intro q r s hr hs h
    cases q with
    | empty =>
      simp only [Path.word, List.nil_append, List.cons_append] at h
      rcases hs with rfl | ⟨s', rfl⟩ <;> simp at h
    | level t' => simp [Path.word] at h
    | arch u' t' =>
      simp only [Path.word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := ihu u' _ _ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) h
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := iht t' r s hr hs h2
      exact ⟨rfl, rfl⟩

lemma returns_word : ∀ (p : Path) (h : ℕ) (rest : List Step), returns h rest →
    returns h (p.word ++ rest) := by
  intro p
  induction p with
  | empty =>
    intro h rest hr
    simpa [Path.word] using hr
  | level t ih =>
    intro h rest hr
    simp only [Path.word, List.cons_append, returns]
    exact ih h rest hr
  | arch u t ihu iht =>
    intro h rest hr
    simp only [Path.word, List.cons_append, List.append_assoc, returns]
    apply ihu
    simp only [returns]
    exact ⟨h, rfl, iht h rest hr⟩

lemma exist : ∀ (N : ℕ) (w : List Step) (h : ℕ), w.length ≤ N → returns h w →
    ∃ p rest, w = Path.word p ++ rest ∧ rest.length ≤ w.length ∧ (h = 0 → rest = []) ∧
      (∀ j, h = j + 1 → ∃ rest', rest = Step.down :: rest' ∧ returns j rest') := by
  intro N
  induction N with
  | zero =>
    intro w h hlen hr
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
    have h0 : h = 0 := by simpa [returns] using hr
    exact ⟨Path.empty, [], rfl, le_rfl, fun _ => rfl, fun j hj => by omega⟩
  | succ N ih =>
    intro w h hlen hr
    cases w with
    | nil =>
      have h0 : h = 0 := by simpa [returns] using hr
      exact ⟨Path.empty, [], rfl, le_rfl, fun _ => rfl, fun j hj => by omega⟩
    | cons s w' =>
      simp only [List.length_cons] at hlen
      cases s with
      | up =>
        simp only [returns] at hr
        obtain ⟨u, rest, hw, hl, _, h2⟩ := ih w' (h + 1) (by omega) hr
        obtain ⟨rest', rfl, hr'⟩ := h2 h rfl
        simp only [List.length_cons] at hl
        obtain ⟨t, rest'', hw2, hl2, h3, h4⟩ := ih rest' h (by omega) hr'
        refine ⟨Path.arch u t, rest'', ?_, ?_, h3, h4⟩
        · rw [hw, hw2]
          simp [Path.word]
        · simp only [List.length_cons]
          omega
      | down =>
        simp only [returns] at hr
        obtain ⟨j', hj', hr'⟩ := hr
        refine ⟨Path.empty, Step.down :: w', rfl, le_rfl, fun h0 => by omega, fun j hj => ?_⟩
        have : j = j' := by omega
        subst this
        exact ⟨w', rfl, hr'⟩
      | flat =>
        simp only [returns] at hr
        obtain ⟨t, rest, hw, hl, h1, h2⟩ := ih w' h (by omega) hr
        refine ⟨Path.level t, rest, ?_, ?_, h1, h2⟩
        · rw [hw]
          simp [Path.word]
        · simp only [List.length_cons]
          omega

lemma conj2 : ∀ w, returns 0 w ↔ ∃! p : Path, p.word = w := by
  intro w
  constructor
  · intro hr
    obtain ⟨p, rest, hw, _, h1, _⟩ := exist w.length w 0 le_rfl hr
    have := h1 rfl
    subst this
    refine ⟨p, by simp [hw], ?_⟩
    intro q hq
    exact (uniq q p [] [] (Or.inl rfl) (Or.inl rfl) (by simp [hq, hw])).1
  · rintro ⟨p, rfl, _⟩
    have := returns_word p 0 [] (by simp [returns])
    simpa using this

lemma nonvert (p : Path) : ∀ h, p.vertical = false → p.upSteps h = 0 ∧ p.valleys h = 0 := by
  induction p with
  | empty =>
    intro h _
    exact ⟨rfl, rfl⟩
  | level t ih =>
    intro h hv
    exact ih h hv
  | arch u t _ _ =>
    intro h hv
    simp [Path.vertical] at hv

lemma slots_add (a b : Multiset ℕ) : slots (a + b) = slots a + slots b := by
  simp [slots, Multiset.add_bind]

lemma slots_single (h : ℕ) : slots {h} = Multiset.range h := by
  simp [slots]

lemma slots_zero : slots 0 = 0 := by
  simp [slots]

lemma slots_id (p : Path) : ∀ h, slots (p.peaks h) =
    p.upSteps h + slots (p.valleys h) + (if p.vertical then Multiset.range h else 0) := by
  induction p with
  | empty =>
    intro h
    simp [Path.peaks, Path.upSteps, Path.valleys, Path.vertical, slots]
  | level t ih =>
    intro h
    exact ih h
  | arch u t ihu iht =>
    intro h
    simp only [Path.peaks, Path.upSteps, Path.valleys, Path.vertical, if_true, slots_add]
    rw [iht h]
    by_cases hu : u.vertical = true
    · rw [if_pos hu, ihu (h + 1), if_pos hu]
      by_cases ht : t.vertical = true
      · simp only [ht, if_true, slots_single, Multiset.range_succ, ← Multiset.singleton_add]
        abel
      · simp only [ht, slots_zero, Multiset.range_succ, ← Multiset.singleton_add]
        simp only [Bool.false_eq_true, if_false]
        abel
    · obtain ⟨h1, h2⟩ := nonvert u (h + 1) (by simpa using hu)
      rw [if_neg hu, h1, h2, slots_single]
      by_cases ht : t.vertical = true
      · simp only [ht, if_true, slots_single, slots_zero, Multiset.range_succ,
          ← Multiset.singleton_add]
        abel
      · simp only [ht, slots_zero, Multiset.range_succ, ← Multiset.singleton_add]
        simp only [Bool.false_eq_true, if_false]
        abel

lemma diff_eq (p : Path) : slots (p.peaks 0) - slots (p.valleys 0) = p.upSteps 0 := by
  rw [slots_id p 0]
  simp

noncomputable def wt (f g : ℕ → ℤ) (h : ℕ) (p : Path) : ℤ :=
  ((p.levels h).map f).prod * ((p.upSteps h).map g).prod

noncomputable def W (f g : ℕ → ℤ) (h : ℕ) (p : Path) : Polynomial ℤ :=
  Polynomial.C (wt f g h p) * Polynomial.X ^ p.rises

lemma W_empty (f g : ℕ → ℤ) (h : ℕ) : W f g h Path.empty = 1 := by
  simp [W, wt, Path.levels, Path.upSteps, Path.rises]

lemma W_level (f g : ℕ → ℤ) (h : ℕ) (t : Path) :
    W f g h (Path.level t) = Polynomial.C (f h) * W f g h t := by
  simp [W, wt, Path.levels, Path.upSteps, Path.rises]
  ring

lemma W_arch (f g : ℕ → ℤ) (h : ℕ) (u t : Path) :
    W f g h (Path.arch u t) =
      (Polynomial.C (g h) * Polynomial.X) * (W f g (h + 1) u * W f g h t) := by
  simp [W, wt, Path.levels, Path.upSteps, Path.rises, pow_add]
  ring

lemma sum_family_succ {M : Type} [AddCommMonoid M] (φ : Path → M) (n : ℕ) :
    ∑ p ∈ family (n + 1), φ p = ∑ t ∈ family n, φ (Path.level t) +
      ∑ i ∈ Finset.range (n + 1), ∑ u ∈ family i, ∑ t ∈ family (n - i), φ (Path.arch u t) := by
  rw [family]
  rw [Finset.sum_union]
  swap
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_product, Prod.exists] at hp hq
    obtain ⟨t, _, rfl⟩ := hp
    obtain ⟨i, a, b, _, heq⟩ := hq
    cases heq
  rw [Finset.sum_image]
  swap
  · intro a _ b _ h
    simpa using h
  rw [Finset.sum_biUnion]
  swap
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro p hp hq
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hp hq
    obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hp
    obtain ⟨a', b', ⟨ha', hb'⟩, heq⟩ := hq
    simp only [joinPath, Path.arch.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h1 := (mem_family _ _).1 ha
    have h2 := (mem_family _ _).1 ha'
    exact hij (Fin.ext (by omega))
  congr 1
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ u ∈ family i, ∑ t ∈ family (n - i), φ (Path.arch u t)) (n + 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
  simp only [joinPath, Path.arch.injEq] at h
  simp [h.1, h.2]

lemma frac_rec (f g : ℕ → ℤ) (d h : ℕ) : fraction f g (d + 1) h =
    1 + PowerSeries.X * (PowerSeries.C (levelCoeff f h) * fraction f g (d + 1) h +
      PowerSeries.C (archCoeff g h) * (fraction f g d (h + 1) * fraction f g (d + 1) h)) := by
  have hFdef : fraction f g (d + 1) h =
      PowerSeries.invOfUnit (denom f g h (fraction f g d (h + 1))) 1 := rfl
  have hmul : denom f g h (fraction f g d (h + 1)) * fraction f g (d + 1) h = 1 := by
    rw [hFdef]
    exact PowerSeries.mul_invOfUnit _ _ (by simp [denom])
  have h2 : denom f g h (fraction f g d (h + 1)) * fraction f g (d + 1) h =
      fraction f g (d + 1) h - PowerSeries.X * (PowerSeries.C (levelCoeff f h) *
        fraction f g (d + 1) h +
        PowerSeries.C (archCoeff g h) * (fraction f g d (h + 1) * fraction f g (d + 1) h)) := by
    unfold denom
    ring
  rw [h2] at hmul
  rw [← hmul]
  ring

lemma coeff_fraction (f g : ℕ → ℤ) : ∀ n d h, n ≤ d →
    PowerSeries.coeff n (fraction f g d h) = ∑ p ∈ family n, W f g h p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d h hnd
    cases d with
    | zero =>
      obtain rfl : n = 0 := by omega
      rw [family]
      simp [fraction, W_empty]
    | succ d =>
      cases n with
      | zero =>
        rw [frac_rec, family]
        simp [W_empty]
      | succ n =>
        rw [frac_rec, map_add, PowerSeries.coeff_succ_X_mul, sum_family_succ]
        have h1 : PowerSeries.coeff (n + 1) (1 : PowerSeries (Polynomial ℤ)) = 0 := by
          simp [PowerSeries.coeff_one]
        rw [h1, zero_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (fraction f g d (h + 1)) *
              PowerSeries.coeff j (fraction f g (d + 1) h))]
        rw [ih n (by omega) (d + 1) h (by omega)]
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [W_level]
          rfl
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [ih i (by omega) d (h + 1) (by omega), ih (n - i) (by omega) (d + 1) h (by omega),
            Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [W_arch]
          rfl

lemma conj4 (f g : ℕ → ℤ) (n k d : ℕ) (hnd : n ≤ d) :
    (PowerSeries.coeff n (fraction f g d 0)).coeff k = pathCount f g n k := by
  rw [coeff_fraction f g n d 0 hnd, Polynomial.finsetSum_coeff, pathCount, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [W, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : p.rises = k
  · rw [if_pos hk.symm, if_pos hk, peakWeight, diff_eq]
    rfl
  · rw [if_neg (Ne.symm hk), if_neg hk]

lemma card_choices : ∀ l : List ℕ, Fintype.card (Choices l) = l.prod := by
  intro l
  induction l with
  | nil => rfl
  | cons n t ih =>
    show @Fintype.card (Fin n × Choices t) (@instFintypeProd _ _ (Fin.fintype n) (paletteFintype t))
      = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, List.prod_cons]

lemma conj5 (f g : ℕ → ℕ) (n k d : ℕ) (hnd : n ≤ d) :
    (PowerSeries.coeff n (fraction (fun h => (f h : ℤ)) (fun h => (g h : ℤ)) d 0)).coeff k =
      (Fintype.card (Colored f g n k) : ℤ) := by
  rw [conj4 _ _ n k d hnd, Fintype.card_sigma, pathCount]
  simp only [card_choices]
  rw [Finset.sum_coe_sort ((family n).filter (fun p => p.rises = k))
    (fun p => (palettes f g p).toList.prod)]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  simp [peakWeight, palettes, Multiset.prod_toList, Nat.cast_multiset_prod, Multiset.map_map,
    Function.comp_def]

end P490937

open OMA.S_mo_490937 P490937 in
theorem OMA.solution : type_of% @OMA.S_mo_490937.main := by
  refine ⟨fun p n => mem_family n p, conj2, disp, ?_, ?_⟩
  · intro f g n k d hnd
    exact conj4 f g n k d hnd
  · intro f g n k d hnd
    exact conj5 f g n k d hnd
