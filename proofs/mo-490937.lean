import OMAStatements.S_mo_490937
import Mathlib

namespace P490937

abbrev Pth := OMA.S_mo_490937.Path
abbrev Stp := OMA.S_mo_490937.Step

open OMA.S_mo_490937 (family slots peakWeight displacement returns levelCoeff archCoeff
  denom fraction pathCount Choices palettes Colored joinPath)

/-! ## part 1 -/

lemma fam_mem (n : ℕ) : ∀ p : Pth, p ∈ family n → p.size = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    cases n with
    | zero =>
      rw [family] at hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      rfl
    | succ m =>
      rw [family] at hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_product] at hp
      rcases hp with ⟨t, ht, rfl⟩ | ⟨i, ⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      · simp only [OMA.S_mo_490937.Path.size, ih m (by omega) t ht]
      · have h1 := ih i.val (by omega) u hu
        have h2 := ih (m - i.val) (by omega) t ht
        simp only [joinPath, OMA.S_mo_490937.Path.size, h1, h2]
        omega

lemma mem_fam (p : Pth) : p ∈ family p.size := by
  induction p with
  | empty =>
    rw [OMA.S_mo_490937.Path.size, family]
    exact Finset.mem_singleton_self _
  | level t ih =>
    rw [OMA.S_mo_490937.Path.size, family]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ih)
  | arch u t ihu iht =>
    rw [OMA.S_mo_490937.Path.size, family]
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨⟨u.size, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(u, t), Finset.mem_product.2 ⟨ihu, ?_⟩, rfl⟩
    show t ∈ family (u.size + t.size - u.size)
    rwa [show u.size + t.size - u.size = t.size by omega]

lemma part1 : ∀ (p : Pth) (n : ℕ), p ∈ family n ↔ p.size = n :=
  fun p n => ⟨fam_mem n p, fun h => h ▸ mem_fam p⟩

/-! ## part 3 -/

lemma disp_cons (s : Stp) (w : List Stp) :
    displacement (s :: w) = (if s = OMA.S_mo_490937.Step.flat then 2 else 1) + displacement w := by
  simp [displacement]

lemma disp_append (a b : List Stp) : displacement (a ++ b) = displacement a + displacement b := by
  simp [displacement]

lemma part3 (p : Pth) : displacement p.word = 2 * p.size ∧ p.word.length = p.size + p.rises := by
  induction p with
  | empty => simp [displacement, OMA.S_mo_490937.Path.word, OMA.S_mo_490937.Path.size,
      OMA.S_mo_490937.Path.rises]
  | level t ih =>
    simp [OMA.S_mo_490937.Path.word, OMA.S_mo_490937.Path.size,
      OMA.S_mo_490937.Path.rises, disp_cons]
    omega
  | arch u t ihu iht =>
    simp only [OMA.S_mo_490937.Path.word, OMA.S_mo_490937.Path.size,
      OMA.S_mo_490937.Path.rises, disp_cons, disp_append, List.length_cons, List.length_append]
    simp only [reduceCtorEq, if_false]
    omega

/-! ## part 2 -/

lemma retA (p : Pth) : ∀ (h : ℕ) (rest : List Stp), returns h (p.word ++ rest) ↔ returns h rest := by
  induction p with
  | empty => intro h rest; simp [OMA.S_mo_490937.Path.word]
  | level t ih =>
    intro h rest
    simp only [OMA.S_mo_490937.Path.word, List.cons_append, returns]
    exact ih h rest
  | arch u t ihu iht =>
    intro h rest
    simp only [OMA.S_mo_490937.Path.word, List.cons_append, List.append_assoc, returns]
    rw [ihu]
    simp only [returns]
    constructor
    · rintro ⟨j, hj, hr⟩
      have : j = h := by omega
      subst this
      exact (iht j rest).1 hr
    · intro hr
      exact ⟨h, rfl, (iht h rest).2 hr⟩

lemma retB (n : ℕ) : ∀ (w : List Stp), w.length ≤ n → ∀ h, returns h w →
    ∃ (p : Pth) (rest : List Stp), w = p.word ++ rest ∧
      ((rest = [] ∧ h = 0) ∨
        ∃ j rest', h = j + 1 ∧ rest = OMA.S_mo_490937.Step.down :: rest' ∧ returns j rest') := by
  induction n with
  | zero =>
    intro w hw h hr
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    refine ⟨.empty, [], by simp [OMA.S_mo_490937.Path.word], Or.inl ⟨rfl, ?_⟩⟩
    simpa [returns] using hr
  | succ n ih =>
    intro w hw h hr
    match w, hw, hr with
    | [], _, hr =>
      refine ⟨.empty, [], by simp [OMA.S_mo_490937.Path.word], Or.inl ⟨rfl, ?_⟩⟩
      simpa [returns] using hr
    | OMA.S_mo_490937.Step.flat :: w', hw, hr =>
      have hr' : returns h w' := by simpa [returns] using hr
      obtain ⟨p, rest, hw', hc⟩ := ih w' (by simp at hw; omega) h hr'
      exact ⟨.level p, rest, by simp [OMA.S_mo_490937.Path.word, hw'], hc⟩
    | OMA.S_mo_490937.Step.down :: w', hw, hr =>
      have hr' : ∃ j, h = j + 1 ∧ returns j w' := by simpa [returns] using hr
      obtain ⟨j, hj, hr''⟩ := hr'
      exact ⟨.empty, OMA.S_mo_490937.Step.down :: w', by simp [OMA.S_mo_490937.Path.word],
        Or.inr ⟨j, w', hj, rfl, hr''⟩⟩
    | OMA.S_mo_490937.Step.up :: w', hw, hr =>
      have hr' : returns (h + 1) w' := by simpa [returns] using hr
      obtain ⟨p1, rest1, hw1, hc1⟩ := ih w' (by simp at hw; omega) (h + 1) hr'
      rcases hc1 with ⟨_, hh⟩ | ⟨j, rest', hj, hrest, hr2⟩
      · omega
      · have hjh : j = h := by omega
        subst hjh
        have hlen : rest'.length ≤ n := by
          have := congrArg List.length hw1
          simp only [hrest, List.length_append, List.length_cons] at this
          simp only [List.length_cons] at hw
          omega
        obtain ⟨p2, rest2, hw2, hc2⟩ := ih rest' hlen j hr2
        refine ⟨.arch p1 p2, rest2, ?_, hc2⟩
        simp [OMA.S_mo_490937.Path.word, hw1, hrest, hw2]

lemma wordC (p : Pth) : ∀ (q : Pth) (r s : List Stp),
    (r = [] ∨ ∃ r', r = OMA.S_mo_490937.Step.down :: r') →
    (s = [] ∨ ∃ s', s = OMA.S_mo_490937.Step.down :: s') →
    p.word ++ r = q.word ++ s → p = q ∧ r = s := by
  induction p with
  | empty =>
    intro q r s hr hs he
    cases q with
    | empty =>
      simp only [OMA.S_mo_490937.Path.word, List.nil_append] at he
      exact ⟨rfl, he⟩
    | level t =>
      simp only [OMA.S_mo_490937.Path.word, List.nil_append, List.cons_append] at he
      rcases hr with rfl | ⟨r', rfl⟩ <;> simp at he
    | arch u t =>
      simp only [OMA.S_mo_490937.Path.word, List.nil_append, List.cons_append] at he
      rcases hr with rfl | ⟨r', rfl⟩ <;> simp at he
  | level t ih =>
    intro q r s hr hs he
    cases q with
    | empty =>
      simp only [OMA.S_mo_490937.Path.word, List.nil_append, List.cons_append] at he
      rcases hs with rfl | ⟨s', rfl⟩ <;> simp at he
    | level t' =>
      simp only [OMA.S_mo_490937.Path.word, List.cons_append, List.cons.injEq, true_and] at he
      obtain ⟨h1, h2⟩ := ih t' r s hr hs he
      exact ⟨by rw [h1], h2⟩
    | arch u' t' =>
      simp [OMA.S_mo_490937.Path.word] at he
  | arch u t ihu iht =>
    intro q r s hr hs he
    cases q with
    | empty =>
      simp only [OMA.S_mo_490937.Path.word, List.nil_append, List.cons_append] at he
      rcases hs with rfl | ⟨s', rfl⟩ <;> simp at he
    | level t' =>
      simp [OMA.S_mo_490937.Path.word] at he
    | arch u' t' =>
      simp only [OMA.S_mo_490937.Path.word, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at he
      obtain ⟨h1, h2⟩ := ihu u' _ _ (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩) he
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨h3, h4⟩ := iht t' r s hr hs h2
      exact ⟨by rw [h1, h3], h4⟩

lemma part2 (w : List Stp) : returns 0 w ↔ ∃! p : Pth, p.word = w := by
  constructor
  · intro hr
    obtain ⟨p, rest, hw, hc⟩ := retB w.length w le_rfl 0 hr
    rcases hc with ⟨rfl, _⟩ | ⟨j, rest', hj, _, _⟩
    · rw [List.append_nil] at hw
      refine ⟨p, hw.symm, fun q hq => ?_⟩
      have : q.word ++ [] = p.word ++ [] := by rw [List.append_nil, List.append_nil, hq, hw]
      exact (wordC q p [] [] (Or.inl rfl) (Or.inl rfl) this).1
    · omega
  · rintro ⟨p, hp, _⟩
    rw [← hp]
    have := (retA p 0 []).2 (by simp [returns])
    simpa using this

/-! ## the slot identity -/

lemma slots_add (a b : Multiset ℕ) : slots (a + b) = slots a + slots b := by
  simp [slots, Multiset.bind_add]

lemma slots_single (x : ℕ) : slots {x} = Multiset.range x := by
  simp [slots]

lemma slots_zero : slots 0 = 0 := by simp [slots]

lemma novert (p : Pth) (hv : p.vertical = false) (h : ℕ) :
    p.upSteps h = 0 ∧ p.valleys h = 0 ∧ p.peaks h = 0 := by
  induction p generalizing h with
  | empty => simp [OMA.S_mo_490937.Path.upSteps, OMA.S_mo_490937.Path.valleys,
      OMA.S_mo_490937.Path.peaks]
  | level t ih =>
    simp only [OMA.S_mo_490937.Path.vertical] at hv
    simp only [OMA.S_mo_490937.Path.upSteps, OMA.S_mo_490937.Path.valleys,
      OMA.S_mo_490937.Path.peaks]
    exact ih hv h
  | arch u t _ _ => simp [OMA.S_mo_490937.Path.vertical] at hv

lemma key (p : Pth) (h : ℕ) : slots (p.peaks h) =
    p.upSteps h + slots (p.valleys h) + (if p.vertical then Multiset.range h else 0) := by
  induction p generalizing h with
  | empty => simp [OMA.S_mo_490937.Path.upSteps, OMA.S_mo_490937.Path.valleys,
      OMA.S_mo_490937.Path.peaks, OMA.S_mo_490937.Path.vertical, slots_zero]
  | level t ih =>
    simp only [OMA.S_mo_490937.Path.upSteps, OMA.S_mo_490937.Path.valleys,
      OMA.S_mo_490937.Path.peaks, OMA.S_mo_490937.Path.vertical]
    exact ih h
  | arch u t ihu iht =>
    have hfirst : slots (if u.vertical then u.peaks (h + 1) else {h + 1}) =
        u.upSteps (h + 1) + slots (u.valleys (h + 1)) + Multiset.range (h + 1) := by
      by_cases hu : u.vertical = true
      · rw [if_pos hu, ihu (h + 1), if_pos hu]
      · have hu' : u.vertical = false := by simpa using hu
        obtain ⟨a1, a2, _⟩ := novert u hu' (h + 1)
        rw [if_neg hu, slots_single, a1, a2, slots_zero, zero_add, zero_add]
    simp only [OMA.S_mo_490937.Path.upSteps, OMA.S_mo_490937.Path.valleys,
      OMA.S_mo_490937.Path.peaks, OMA.S_mo_490937.Path.vertical, if_true]
    rw [slots_add, hfirst, iht h, slots_add, slots_add, Multiset.range_succ]
    by_cases ht : t.vertical = true
    · rw [if_pos ht, if_pos ht, slots_single]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      abel
    · rw [if_neg ht, if_neg ht, slots_zero]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      abel

/-! ## part 4 -/

section
variable (f g : ℕ → ℤ)

def wt (h : ℕ) (p : Pth) : ℤ := ((p.levels h).map f).prod * ((p.upSteps h).map g).prod

noncomputable def Wp (h n : ℕ) : Polynomial ℤ :=
  ∑ p ∈ family n, Polynomial.C (wt f g h p) * Polynomial.X ^ p.rises

lemma Wp_zero (h : ℕ) : Wp f g h 0 = 1 := by
  rw [Wp, family]
  simp [wt, OMA.S_mo_490937.Path.levels, OMA.S_mo_490937.Path.upSteps,
    OMA.S_mo_490937.Path.rises]

lemma Wp_succ (h m : ℕ) : Wp f g h (m + 1) = Polynomial.C (f h) * Wp f g h m +
    Polynomial.C (g h) * Polynomial.X *
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, Wp f g (h + 1) ij.1 * Wp f g h ij.2 := by
  classical
  rw [Wp, family]
  have hdisj : Disjoint ((family m).image OMA.S_mo_490937.Path.level)
      (Finset.univ.biUnion (fun i : Fin (m + 1) =>
        ((family i.val) ×ˢ (family (m - i.val))).image joinPath)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨t, _, rfl⟩ := hp1
    obtain ⟨i, ⟨u, t'⟩, _, he⟩ := hp2
    simp [joinPath] at he
  rw [Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image (fun a _ b _ hab => OMA.S_mo_490937.Path.level.inj hab), Wp,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [wt, OMA.S_mo_490937.Path.levels, OMA.S_mo_490937.Path.upSteps,
      OMA.S_mo_490937.Path.rises, Multiset.map_cons, Multiset.prod_cons, map_mul]
    ring
  · rw [Finset.sum_biUnion]
    · rw [Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (g h) * Polynomial.X *
          (Wp f g (h + 1) i * Wp f g h (m - i))) (m + 1)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_image]
      · rw [Finset.sum_product, Wp, Wp, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp only [joinPath, wt, OMA.S_mo_490937.Path.levels, OMA.S_mo_490937.Path.upSteps,
          OMA.S_mo_490937.Path.rises, Multiset.map_cons, Multiset.prod_cons, Multiset.map_add,
          Multiset.prod_add, map_mul, pow_add, pow_one]
        ring
      · intro a _ b _ hab
        simp only [joinPath, OMA.S_mo_490937.Path.arch.injEq] at hab
        exact Prod.ext hab.1 hab.2
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_product] at hp1 hp2
      obtain ⟨⟨u, t⟩, ⟨hu, _⟩, rfl⟩ := hp1
      obtain ⟨⟨u', t'⟩, ⟨hu', _⟩, he⟩ := hp2
      simp only [joinPath, OMA.S_mo_490937.Path.arch.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 := fam_mem _ _ hu
      have h2 := fam_mem _ _ hu'
      exact hij (Fin.ext (h1.symm.trans h2))

lemma coeff_fraction (d : ℕ) : ∀ h n, n ≤ d →
    PowerSeries.coeff n (fraction f g d h) = Wp f g h n := by
  induction d with
  | zero =>
    intro h n hn
    have : n = 0 := by omega
    subst this
    simp [fraction, Wp_zero]
  | succ d ihd =>
    intro h n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro hn
      have hD : (denom f g h (fraction f g d (h + 1))) * fraction f g (d + 1) h = 1 := by
        rw [fraction]
        exact PowerSeries.mul_invOfUnit _ _ (by simp [denom])
      cases n with
      | zero =>
        rw [fraction, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_invOfUnit, Wp_zero]
        simp
      | succ m =>
        have h1 := congrArg (PowerSeries.coeff (m + 1)) hD
        rw [denom, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), sub_eq_zero] at h1
        rw [h1, add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mul, ihn m (by omega) (by omega), Wp_succ]
        congr 1
        rw [show archCoeff g h = Polynomial.C (g h) * Polynomial.X from rfl]
        congr 1
        apply Finset.sum_congr rfl
        intro ij hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rw [ihd (h + 1) ij.1 (by omega), ihn ij.2 (by omega) (by omega)]

lemma peak_eq (p : Pth) : peakWeight f g p = wt f g 0 p := by
  rw [peakWeight, wt, key p 0]
  simp

lemma part4 (n k d : ℕ) (hnd : n ≤ d) :
    (PowerSeries.coeff n (fraction f g d 0)).coeff k = pathCount f g n k := by
  rw [coeff_fraction f g d 0 n hnd, Wp, Polynomial.finsetSum_coeff, pathCount, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_C_mul_X_pow, peak_eq]
  by_cases hk : p.rises = k
  · rw [if_pos hk.symm, if_pos hk]
  · rw [if_neg (Ne.symm hk), if_neg hk]

end

/-! ## part 5 -/

lemma ncard_choices (l : List ℕ) : Nat.card (Choices l) = l.prod := by
  induction l with
  | nil =>
    show Nat.card PUnit = _
    simp
  | cons n t ih =>
    show Nat.card (Fin n × Choices t) = _
    rw [Nat.card_prod, ih, List.prod_cons, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma part5 (f g : ℕ → ℕ) (n k d : ℕ) (hnd : n ≤ d) :
    (PowerSeries.coeff n (fraction (fun h => (f h : ℤ)) (fun h => (g h : ℤ)) d 0)).coeff k =
      (Fintype.card (Colored f g n k) : ℤ) := by
  rw [part4 _ _ n k d hnd, pathCount, Fintype.card_sigma]
  push_cast
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_eq_nat_card, ncard_choices, Multiset.prod_toList, palettes,
    Multiset.prod_add, peakWeight]
  push_cast
  simp only [Multiset.map_map]
  rfl

end P490937

theorem OMA.solution : type_of% @OMA.S_mo_490937.main :=
  ⟨P490937.part1, P490937.part2, fun p => P490937.part3 p,
    fun f g n k d hnd => P490937.part4 f g n k d hnd,
    fun f g n k d hnd => P490937.part5 f g n k d hnd⟩
