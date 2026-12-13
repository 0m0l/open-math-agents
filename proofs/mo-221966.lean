import OMAStatements.S_mo_221966
import Mathlib

namespace OMA.P_mo_221966

open MvPolynomial OMA.S_mo_221966

noncomputable def mono {n N : ℕ} (w : Fin n → Fin N) : MvPolynomial (Fin N) ℤ := ∏ i, X (w i)

/-! ## Part A: `hsymm` as a sum over monotone words -/

theorem sort_map_mono {N k : ℕ} (w : Fin k → Fin N) (hw : Monotone w) :
    Multiset.sort (Multiset.map w Finset.univ.val) (· ≤ ·) = List.ofFn w := by
  rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  have : (List.ofFn w).SortedLE := (List.sortedLE_ofFn_iff).2 hw
  simpa using this.pairwise

theorem hsymm_eq (N k : ℕ) :
    hsymm (Fin N) ℤ k = ∑ w : Fin k → Fin N, if Monotone w then mono w else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold hsymm
  symm
  refine Finset.sum_bij' (fun w _ => (⟨Multiset.map w Finset.univ.val, by simp⟩ : Sym (Fin N) k))
    (fun s _ => fun i => (Multiset.sort s.1 (· ≤ ·))[i.1]'(by
      rw [Multiset.length_sort, s.2]; exact i.2)) ?_ ?_ ?_ ?_ ?_
  · intro w _; exact Finset.mem_univ _
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a b hab
    have hs : (Multiset.sort s.1 (· ≤ ·)).SortedLE :=
      List.Pairwise.sortedLE (Multiset.pairwise_sort _ _)
    exact hs.getElem_le_getElem_of_le hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    funext i
    simp only
    have := sort_map_mono w hw
    rw [List.getElem_of_eq this]
    simp
  · intro s _
    apply Subtype.ext
    simp only
    rw [Fin.univ_val_map]
    conv_rhs => rw [← Multiset.sort_eq s.1 (· ≤ ·)]
    congr 1
    apply List.ext_getElem
    · simp [Multiset.length_sort, s.2]
    · intro j h1 h2
      simp
  · intro w _
    unfold mono
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl

/-! ## Part B: products of `hsymm` over blocks -/

def Good (n : ℕ) (T : Finset ℕ) {N : ℕ} (w : Fin n → Fin N) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → k.val ∉ T → w i ≤ w k

open Classical in
noncomputable def Fill (n N : ℕ) (T : Finset ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ w : Fin n → Fin N, if Good n T w then mono w else 0

theorem good_empty_iff {n N : ℕ} (w : Fin n → Fin N) : Good n ∅ w ↔ Monotone w := by
  constructor
  · intro h
    cases n with
    | zero => intro a; exact a.elim0
    | succ m =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      exact h (Fin.castSucc i) i.succ (by simp) (by simp)
  · intro h i k hk _
    apply h
    rw [Fin.le_def]; omega

theorem fill_empty (n N : ℕ) : Fill n N ∅ = hsymm (Fin N) ℤ n := by
  classical
  rw [hsymm_eq]
  unfold Fill
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : Monotone w
  · rw [if_pos ((good_empty_iff w).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((good_empty_iff w).1 h')), if_neg h]

theorem nextBd_empty (n : ℕ) : nextBd n ∅ 0 = n := by
  simp [nextBd]

theorem hProd_empty (n N : ℕ) : hProd n N ∅ = hsymm (Fin N) ℤ n := by
  simp [hProd, blockLen, nextBd_empty]

theorem append_lt {a m N : ℕ} (u : Fin a → Fin N) (v : Fin m → Fin N) (i : Fin (a + m))
    (h : i.val < a) : Fin.append u v i = u ⟨i.val, h⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin a, i = Fin.castAdd m j := ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  rw [Fin.append_left]
  rfl

theorem append_ge {a m N : ℕ} (u : Fin a → Fin N) (v : Fin m → Fin N) (i : Fin (a + m))
    (h : a ≤ i.val) : Fin.append u v i = v ⟨i.val - a, by omega⟩ := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin m, i = Fin.natAdd a j :=
    ⟨⟨i.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
  rw [Fin.append_right]
  congr 1
  ext
  simp

theorem good_append {a m N : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < a)
    (u : Fin a → Fin N) (v : Fin m → Fin N) :
    Good (a + m) (insert a s) (Fin.append u v) ↔ Good a s u ∧ Good m ∅ v := by
  constructor
  · intro h
    constructor
    · intro i k hk hks
      have := h (Fin.castAdd m i) (Fin.castAdd m k) (by simpa using hk) (by
        simp only [Fin.coe_castAdd, Finset.mem_insert, not_or]
        exact ⟨by have := k.2; omega, hks⟩)
      simpa [Fin.append_left] using this
    · intro i k hk _
      have := h (Fin.natAdd a i) (Fin.natAdd a k) (by simp; omega) (by
        simp only [Fin.coe_natAdd, Finset.mem_insert, not_or]
        refine ⟨by omega, fun hm => ?_⟩
        have := hs _ hm; omega)
      simpa [Fin.append_right] using this
  · rintro ⟨hu, hv⟩ i k hk hks
    simp only [Finset.mem_insert, not_or] at hks
    by_cases hka : k.val < a
    · rw [append_lt u v i (by omega), append_lt u v k hka]
      exact hu ⟨i.val, by omega⟩ ⟨k.val, hka⟩ (by simpa using hk) hks.2
    · have hka' : a < k.val := by omega
      rw [append_ge u v i (by omega), append_ge u v k (by omega)]
      exact hv _ _ (by simp; omega) (by simp)

theorem mono_append {a m N : ℕ} (u : Fin a → Fin N) (v : Fin m → Fin N) :
    mono (Fin.append u v) = mono u * mono v := by
  unfold mono
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem fill_split {a m N : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < a) :
    Fill (a + m) N (insert a s) = Fill a N s * Fill m N ∅ := by
  classical
  unfold Fill
  rw [← (Fin.appendEquiv a m).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  show (if Good (a + m) (insert a s) (Fin.append u v) then mono (Fin.append u v) else 0) = _
  rw [mono_append]
  by_cases h1 : Good a s u <;> by_cases h2 : Good m ∅ v <;>
    simp [good_append hs, h1, h2]

theorem nextBd_split {a m : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < a) (hm : 0 < m)
    {b : ℕ} (hb : b < a) : nextBd (a + m) (insert a s) b = nextBd a s b := by
  unfold nextBd
  have e : (insert a s).filter (fun c => b < c) = insert a (s.filter (fun c => b < c)) := by
    rw [Finset.filter_insert, if_pos hb]
  simp only [e]
  rw [Finset.min'_insert _ _ (Finset.insert_nonempty _ _)]
  apply min_eq_right
  have : (insert a (s.filter (fun c => b < c))).min' (Finset.insert_nonempty _ _) ≤ a :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  omega

theorem hProd_split {a m N : ℕ} {s : Finset ℕ} (hs : ∀ x ∈ s, x < a) (ha : 0 < a) (hm : 0 < m) :
    hProd (a + m) N (insert a s) = hProd a N s * hsymm (Fin N) ℤ m := by
  unfold hProd
  have hnot : a ∉ insert 0 s := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, fun h => by have := hs _ h; omega⟩
  rw [Finset.insert_comm, Finset.prod_insert hnot, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro b hb
    have hb' : b < a := by
      simp only [Finset.mem_insert] at hb
      rcases hb with hb | hb
      · omega
      · exact hs _ hb
    unfold blockLen
    rw [nextBd_split hs hm hb']
  · unfold blockLen nextBd
    have e : (insert a s).filter (fun c => a < c) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (h | h)
      · omega
      · have := hs _ h; omega
    simp only [e]
    simp

theorem fill_eq_hProd (N : ℕ) (T : Finset ℕ) :
    ∀ n, T ⊆ Finset.Ioo 0 n → Fill n N T = hProd n N T := by
  refine Finset.induction_on_max
    (motive := fun T => ∀ n, T ⊆ Finset.Ioo 0 n → Fill n N T = hProd n N T) T ?_ ?_
  · intro n _
    rw [fill_empty, hProd_empty]
  · intro a s hs ih n hT
    have ha : a ∈ Finset.Ioo 0 n := hT (Finset.mem_insert_self _ _)
    simp only [Finset.mem_Ioo] at ha
    obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
    have hs' : s ⊆ Finset.Ioo 0 a := by
      intro x hx
      have h1 := hT (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_Ioo] at h1 ⊢
      exact ⟨h1.1, hs x hx⟩
    rw [fill_split hs, ih a hs', fill_empty, hProd_split hs ha.1 (by omega)]

/-! ## Part C: inclusion-exclusion -/

theorem ie_lemma {B D : Finset ℕ} (hBD : B ⊆ D) :
    (∑ T ∈ D.powerset, if B ⊆ T then (-1 : ℤ) ^ (D \ T).card else 0) =
      if B = D then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have : (∑ T ∈ D.powerset.filter (fun T => B ⊆ T), (-1 : ℤ) ^ (D \ T).card) =
      ∑ S ∈ (D \ B).powerset, (-1 : ℤ) ^ S.card := by
    refine Finset.sum_bij' (fun T _ => D \ T) (fun S _ => D \ S) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (le_refl _) hT.2
    · intro S hS
      simp only [Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨hBD hx, fun hxS => ?_⟩
      have := hS hxS
      rw [Finset.mem_sdiff] at this
      exact this.2 hx
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      exact Finset.sdiff_sdiff_eq_self hT.1
    · intro S hS
      simp only [Finset.mem_powerset] at hS
      exact Finset.sdiff_sdiff_eq_self (le_trans hS Finset.sdiff_subset)
    · intro T _; rfl
  rw [this, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro h; exact le_antisymm hBD h
  · intro h; rw [h]

def asc {n N : ℕ} (w : Fin n → Fin N) (k : ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → j.val = k → w i ≤ w j

theorem good_iff {n N : ℕ} (T : Finset ℕ) (w : Fin n → Fin N) :
    Good n T w ↔ ∀ k, k ∉ T → asc w k := by
  constructor
  · intro h k hk i j hij hjk
    exact h i j hij (hjk ▸ hk)
  · intro h i j hij hj
    exact h j.val hj i j hij rfl

open Classical in
theorem word_identity {n N : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.Ioo 0 n) (w : Fin n → Fin N) :
    (∑ T ∈ D.powerset, if Good n T w then (-1 : ℤ) ^ (D \ T).card else 0) =
      if IsRibbonFilling n N D w then 1 else 0 := by
  classical
  by_cases hout : ∀ k, k ∉ D → asc w k
  · set B := D.filter (fun k => ¬ asc w k) with hBdef
    have hBD : B ⊆ D := Finset.filter_subset _ _
    have e1 : ∀ T ∈ D.powerset, (Good n T w ↔ B ⊆ T) := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      rw [good_iff]
      constructor
      · intro h x hx
        rw [hBdef, Finset.mem_filter] at hx
        by_contra hxT
        exact hx.2 (h x hxT)
      · intro h k hkT
        by_cases hkD : k ∈ D
        · by_contra hna
          exact hkT (h (by rw [hBdef, Finset.mem_filter]; exact ⟨hkD, hna⟩))
        · exact hout k hkD
    have e2 : IsRibbonFilling n N D w ↔ B = D := by
      constructor
      · intro h
        apply le_antisymm hBD
        intro k hk
        rw [hBdef, Finset.mem_filter]
        refine ⟨hk, fun hasc => ?_⟩
        have hk' := hD hk
        rw [Finset.mem_Ioo] at hk'
        have h1 := (h ⟨k - 1, by omega⟩ ⟨k, hk'.2⟩ (by simp; omega)).1 hk
        have h2 := hasc ⟨k - 1, by omega⟩ ⟨k, hk'.2⟩ (by simp; omega) rfl
        exact absurd h2 (not_le.2 h1)
      · intro h i k hik
        constructor
        · intro hk
          have hkB : k.val ∈ B := by rw [h]; exact hk
          rw [hBdef, Finset.mem_filter] at hkB
          by_contra hlt
          apply hkB.2
          intro i' j' hij' hj'
          have hi : i' = i := Fin.ext (by omega)
          have hj : j' = k := Fin.ext (by omega)
          rw [hi, hj]
          exact not_lt.1 hlt
        · intro hk
          exact hout k.val hk i k hik rfl
    rw [Finset.sum_congr rfl (fun T hT => by rw [if_congr (e1 T hT) rfl rfl]), ie_lemma hBD]
    exact if_congr e2.symm rfl rfl
  · push Not at hout
    obtain ⟨k, hkD, hk⟩ := hout
    have hfill : ¬ IsRibbonFilling n N D w := by
      intro h
      apply hk
      intro i j hij hjk
      exact (h i j hij).2 (hjk ▸ hkD)
    rw [if_neg hfill]
    apply Finset.sum_eq_zero
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [if_neg]
    rw [good_iff]
    intro h
    exact hk (h k (fun hkT => hkD (hT hkT)))

end OMA.P_mo_221966

open OMA.P_mo_221966 OMA.S_mo_221966 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_221966.main := by
  classical
  intro n N D hD
  have hfill : ∀ T ∈ D.powerset, hProd n N T = Fill n N T := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    exact (fill_eq_hProd N T n (le_trans hT hD)).symm
  rw [Finset.sum_congr rfl (fun T hT => by rw [hfill T hT])]
  unfold Fill ribbon
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have hw := word_identity (N := N) hD w
  have e : ∀ T ∈ D.powerset,
      ((-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card * (if Good n T w then mono w else 0)) =
        ((if Good n T w then (-1 : ℤ) ^ (D \ T).card else 0 : ℤ) : MvPolynomial (Fin N) ℤ) *
          mono w := by
    intro T _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Int.cast_sum, hw]
  split_ifs <;> simp [mono]
