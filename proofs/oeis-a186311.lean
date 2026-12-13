import OMAStatements.S_oeis_a186311
import Mathlib

open Finset

set_option maxRecDepth 8000 in
theorem tup : ∃ H S : Finset ℕ, H.card = 23 ∧
    (∀ h ∈ H, h < 100 ∧ ¬ 2 ∣ h ∧ ¬ 5 ∣ h) ∧
    (∀ q ∈ S, q.Prime ∧ q ≤ 100 ∧ ∃ r, ∀ h ∈ H, ¬ q ∣ 100 * r + h) ∧
    ∀ q, q.Prime → q ≤ 23 → q ∈ S ∨ q = 2 ∨ q = 5 := by
  refine ⟨{1, 3, 9, 13, 21, 27, 31, 37, 39, 43, 49, 51, 57, 63, 67, 69, 73, 79, 81, 87, 91,
    93, 97}, {3, 7, 11, 13, 17, 19, 23}, by decide, by decide, fun q hq => ?_, fun q hq h => ?_⟩
  · fin_cases hq <;> refine ⟨by norm_num, by norm_num, ?_⟩
    exacts [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩,
      ⟨3, by decide⟩, ⟨17, by decide⟩]
  · interval_cases q <;> first | decide | norm_num at hq

theorem OMA.solution : type_of% @OMA.S_oeis_a186311.main := by
  intro hD n _ hn
  obtain ⟨H0, S, hc, h0, hS, hsm⟩ := tup
  obtain ⟨H, hH, rfl⟩ := exists_subset_card_eq (s := H0) (n := n) (by omega)
  have pm := Nat.nth_strictMono Nat.infinite_setOf_prime
  let p j := Nat.nth Nat.Prime (j + 101)
  have pp j : (p j).Prime := Nat.prime_nth_prime _
  have pb j : 100 < p j := (by omega : 100 < j + 101).trans_le (pm.id_le _)
  have pi : p.Injective := fun a b h => by have := pm.injective h; omega
  set J := range 100 \ H
  set T := S ∪ J.image p with hT
  have Tp : ∀ q ∈ T, q.Prime := by
    intro q hq
    rcases mem_union.1 hq with hq | hq
    · exact (hS q hq).1
    · obtain ⟨j, _, rfl⟩ := mem_image.1 hq
      exact pp j
  have key q : ∃ r, q ∈ T → (q ≤ 100 → ∀ h ∈ H0, ¬ q ∣ 100 * r + h) ∧
      ∀ j ∈ J, q = p j → q ∣ 100 * r + j := by
    by_cases hq : q ∈ T
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    rcases mem_union.1 hq with hq | hq
    · obtain ⟨r, hr⟩ := (hS q hq).2.2
      refine ⟨r, fun _ => ⟨fun _ => hr, fun j _ e => ?_⟩⟩
      have := pb j
      have := (hS q hq).2.1
      omega
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hq
      have := Fact.mk (pp i)
      have h1 : ((100 : ℕ) : ZMod (p i)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        have := pb i
        omega
      refine ⟨(-(i : ZMod (p i)) / (100 : ℕ)).val,
        fun _ => ⟨fun h => absurd h (not_le.2 (pb i)), fun j _ e => ?_⟩⟩
      rw [← pi e, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, mul_div_cancel₀ _ h1, neg_add_cancel]
  choose a ha using key
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id T (fun q hq => (Tp q hq).ne_zero)
    fun x hx y hy hxy => (Nat.coprime_primes (Tp x hx) (Tp y hy)).2 hxy
  have tr q (hq : q ∈ T) h : q ∣ 100 * k + h ↔ q ∣ 100 * a q + h :=
    Nat.ModEq.dvd_iff (((hk q hq).mul_left 100).add_right h) dvd_rfl
  have pT j (hj : j ∈ J) : p j ∈ T := mem_union_right _ (mem_image_of_mem p hj)
  have hb j (hj : j ∈ J) : p j ∣ 100 * k + j := (tr _ (pT j hj) j).2 ((ha _ (pT j hj)).2 j hj rfl)
  set M := ∏ q ∈ T, q
  have dM q (hq : q ∈ T) : q ∣ M := dvd_prod_of_mem (fun x => x) hq
  have M0 : 0 < M := prod_pos fun q hq => (Tp q hq).pos
  have adm (r : ℕ) (hr : r.Prime) : ∃ t : ℕ, ∀ h ∈ H, ¬ r ∣ 100 * k + h + 100 * M * t := by
    by_cases hrT : r ∈ T
    · refine ⟨0, fun h hh hd => ?_⟩
      rw [mul_zero, add_zero] at hd
      rcases mem_union.1 hrT with hrS | hrJ
      · exact (ha r hrT).1 (hS r hrS).2.1 h (hH hh) ((tr r hrT h).1 hd)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hrJ
        have := (h0 h (hH hh)).1
        have := pb j
        have h2 := (mem_sdiff.1 hj).1
        rw [mem_range] at h2
        exact (mem_sdiff.1 hj).2 (Nat.ModEq.add_left_cancel' (100 * k)
          ((Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 (hb j hj)).symm)
          |>.eq_of_lt_of_lt (by omega) (by omega) ▸ hh)
    · by_cases h25 : r = 2 ∨ r = 5
      · refine ⟨0, fun h hh hd => ?_⟩
        rw [mul_zero, add_zero] at hd
        have := (Nat.dvd_add_right (Dvd.dvd.mul_right (by rcases h25 with rfl | rfl <;> norm_num) k)).1 hd
        rcases h25 with rfl | rfl
        exacts [(h0 h (hH hh)).2.1 this, (h0 h (hH hh)).2.2 this]
      · have : 23 < r := by
          by_contra
          rcases hsm r hr (by omega) with h | h
          exacts [hrT (mem_union_left _ h), h25 h]
        have := Fact.mk hr
        have hu : ((100 * M : ℕ) : ZMod r) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff, hr.dvd_mul]
          rintro (h | h)
          · rcases hr.dvd_mul.1 (show r ∣ 10 * 10 from h) with h | h <;>
              have := Nat.le_of_dvd (by norm_num) h <;> omega
          · obtain ⟨q, hq, hd⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 h
            exact hrT ((Nat.prime_dvd_prime_iff_eq hr (Tp q hq)).1 hd ▸ hq)
        let f h : ZMod r := -((100 * k + h : ℕ) : ZMod r) / ((100 * M : ℕ) : ZMod r)
        obtain ⟨x, hx⟩ : ∃ x, x ∉ H.image f := by
          by_contra! hall
          have := card_le_card hH
          have c := card_image_le (s := H) (f := f)
          rw [eq_univ_iff_forall.2 hall, card_univ, ZMod.card] at c
          omega
        refine ⟨x.val, fun h hh hd => hx (mem_image.2 ⟨h, hh, ?_⟩)⟩
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul (100 * M),
          ZMod.natCast_zmod_val] at hd
        rw [div_eq_iff hu, neg_eq_iff_add_eq_zero]
        linear_combination hd
  obtain ⟨e⟩ : Nonempty (Fin H.card ≃ H) := ⟨H.equivFin.symm⟩
  obtain ⟨t, ht, t0⟩ := (hD H.card (fun i => ((100 * k + (e i : ℕ) : ℕ) : ℤ)) (fun _ => 100 * M)
    (fun _ => by omega) fun r hr => by
      obtain ⟨t, ht⟩ := adm r hr
      refine ⟨t, fun hd => ?_⟩
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff_prime_int.1 hr) _).1 hd
      exact ht _ (e i).2 (by exact_mod_cast hi)).exists_gt 0
  have hP h (hh : h ∈ H) : (100 * (k + M * t) + h).Prime := by
    obtain ⟨q, hq, hqe⟩ := ht (e.symm ⟨h, hh⟩)
    simp only [Equiv.apply_symm_apply] at hqe
    convert hq
    push_cast at hqe
    zify
    linear_combination hqe
  refine ⟨k + M * t, ?_⟩
  unfold OMA.S_oeis_a186311.primesIn
  convert card_image_of_injective H (add_right_injective (100 * (k + M * t)))
  ext x
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, hx⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine ⟨j, ?_, rfl⟩
    by_contra hj
    have hjJ : j ∈ J := mem_sdiff.2 ⟨mem_range.2 (by omega), hj⟩
    have e1 := (Nat.prime_dvd_prime_iff_eq (pp j) hx).1 (by
      rw [show 100 * (k + M * t) + j = (100 * k + j) + M * (100 * t) by ring]
      exact dvd_add (hb j hjJ) (Dvd.dvd.mul_right (dM _ (pT j hjJ)) _))
    have := Nat.le_of_dvd M0 (dM _ (pT j hjJ))
    have := Nat.le_mul_of_pos_right M t0
    omega
  · rintro ⟨h, hh, rfl⟩
    have := (h0 h (hH hh)).1
    exact ⟨⟨by omega, by omega⟩, hP h hh⟩
