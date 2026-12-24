import OMAReductions.R_oeis_a067992_R3

namespace OMA_A067992_R3_H1
open OMA.S_oeis_a067992

private def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
    ∀ m, 0 < m → m < a k → ¬ Admissible a k m

private def Fresh (a : ℕ → ℕ) (n x y : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k - 1)) ≠ ratio y x

private def Primitive (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k < n, Nat.Coprime (a k) (a (k + 1))

private def ArrI (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun k => a (k + 1) = x)

private def DepI (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun k => a k = x)

private def Arr (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (ArrI a N x).image a

private def Dep (a : ℕ → ℕ) (N x : ℕ) : Finset ℕ :=
  (DepI a N x).image (fun k => a (k + 1))

private def Low (x B : ℕ) : Finset ℕ :=
  (Finset.range B).filter (fun k => 0 < k ∧ Nat.Coprime x k)

private theorem ratio_comm (x y : ℕ) : ratio x y = ratio y x := by
  unfold ratio
  exact min_comm _ _

private theorem fresh_comm {a : ℕ → ℕ} {N x y : ℕ} :
    Fresh a N x y ↔ Fresh a N y x := by
  unfold Fresh
  simp only [ratio_comm y x]

private theorem positive (a : ℕ → ℕ) (h : Greedy a) (n : ℕ) : 0 < a n := by
  by_cases hn : n = 0
  · simp [hn, h.1]
  · exact (h.2 n (Nat.pos_of_ne_zero hn)).1

private theorem chosen_fresh {a : ℕ → ℕ} (h : Greedy a) (n : ℕ) :
    Fresh a n (a n) (a (n + 1)) := by
  intro k hk hkn
  simpa only [Nat.add_one_sub_one] using (h.2 (n + 1) (by omega)).2.1 k hk (by omega)

private theorem fresh_lower_bound {a : ℕ → ℕ} (h : Greedy a)
    {n x y : ℕ} (hx : a n = x) (hy : 0 < y) (hf : Fresh a n x y) :
    a (n + 1) ≤ y := by
  by_contra! hlt
  apply (h.2 (n + 1) (by omega)).2.2 y hy hlt
  intro k hk hkn
  simpa only [Nat.add_one_sub_one, hx] using hf k hk (by omega)

private theorem fresh_current_unit_step {a : ℕ → ℕ} (h : Greedy a)
    {n : ℕ} (hf : Fresh a n (a n) 1) : a (n + 1) = 1 := by
  have hb := fresh_lower_bound h rfl (by decide : 0 < (1 : ℕ)) hf
  have hp := positive a h (n + 1)
  omega

private theorem fresh_unit_no_occurrence {a : ℕ → ℕ} (h : Greedy a)
    {N u i : ℕ} (hf : Fresh a N u 1) (hi : i < N) : a i ≠ u := by
  intro he
  have hfi : Fresh a i u 1 := fun k hk hki => hf k hk (by omega)
  have hle := fresh_lower_bound h he (by decide : 0 < (1 : ℕ)) hfi
  have hpos := positive a h (i + 1)
  have hone : a (i + 1) = 1 := by omega
  exact hf (i + 1) (by omega) (by omega) (by simp only [Nat.add_one_sub_one, he, hone])

private theorem endpoints_of_ratio {x y z w : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w)
    (hxy : Nat.Coprime x y) (hzw : Nat.Coprime z w)
    (hr : ratio y x = ratio w z) : (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  have coordinates (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d)
      (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
      (he : (a : ℚ) / b = (c : ℚ) / d) : a = c ∧ b = d := by
    obtain ⟨h1, h2⟩ := Rat.div_int_inj (a := (a : ℤ)) (b := (b : ℤ))
      (c := (c : ℤ)) (d := (d : ℤ)) (by exact_mod_cast hb) (by exact_mod_cast hd)
      (by simpa using hab) (by simpa using hcd) (by simpa using he)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  change min ((y : ℚ) / x) ((x : ℚ) / y) = min ((w : ℚ) / z) ((z : ℚ) / w) at hr
  rcases min_choice ((y : ℚ) / x) ((x : ℚ) / y) with hl | hl
  · rcases min_choice ((w : ℚ) / z) ((z : ℚ) / w) with hm | hm
    · rw [hl, hm] at hr
      obtain ⟨h1, h2⟩ := coordinates y x w z hx hz hxy.symm hzw.symm hr
      exact Or.inl ⟨h2.symm, h1.symm⟩
    · rw [hl, hm] at hr
      obtain ⟨h1, h2⟩ := coordinates y x z w hx hw hxy.symm hzw hr
      exact Or.inr ⟨h1.symm, h2.symm⟩
  · rcases min_choice ((w : ℚ) / z) ((z : ℚ) / w) with hm | hm
    · rw [hl, hm] at hr
      obtain ⟨h1, h2⟩ := coordinates x y w z hy hz hxy hzw.symm hr
      exact Or.inr ⟨h2.symm, h1.symm⟩
    · rw [hl, hm] at hr
      obtain ⟨h1, h2⟩ := coordinates x y z w hy hw hxy hzw hr
      exact Or.inl ⟨h1.symm, h2.symm⟩

private theorem used_edge {a : ℕ → ℕ} (h : Greedy a) {N x y : ℕ}
    (prim : Primitive a N) (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hused : ¬ Fresh a N x y) :
    ∃ k < N, (a k = x ∧ a (k + 1) = y) ∨ (a k = y ∧ a (k + 1) = x) := by
  unfold Fresh at hused
  push Not at hused
  obtain ⟨k, hk, hkn, hr⟩ := hused
  have he : k - 1 + 1 = k := by omega
  have hkp : Nat.Coprime (a (k - 1)) (a k) := by
    simpa only [he] using prim (k - 1) (by omega)
  refine ⟨k - 1, by omega, ?_⟩
  rw [he]
  rcases endpoints_of_ratio (positive a h (k - 1)) (positive a h k) hx hy
    hkp hcop hr with hl | hr
  · exact Or.inl ⟨hl.1.symm, hl.2.symm⟩
  · exact Or.inr ⟨hr.2.symm, hr.1.symm⟩

private theorem departure_below_fresh {a : ℕ → ℕ} (h : Greedy a)
    {N i u v : ℕ} (hf : Fresh a N u v) (hv : 0 < v)
    (hi : i < N) (he : a i = u) : a (i + 1) < v := by
  have hfi : Fresh a i u v := fun k hk hki => hf k hk (by omega)
  have hl := fresh_lower_bound h he hv hfi
  refine lt_of_le_of_ne hl ?_
  intro hn
  exact hf (i + 1) (by omega) (by omega) (by simp only [Nat.add_one_sub_one, he, hn])

private theorem high_used_incoming {a : ℕ → ℕ} (h : Greedy a)
    {N u v z : ℕ} (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v)
    (hcop : Nat.Coprime u z) (hf : Fresh a N u v)
    (hz : v ≤ z) (hused : ¬ Fresh a N u z) :
    ∃ k < N, a k = z ∧ a (k + 1) = u := by
  obtain ⟨k, hk, he⟩ := used_edge h prim hu (by omega) hcop hused
  rcases he with he | he
  · have hl := departure_below_fresh h hf hv hk he.1
    omega
  · exact ⟨k, hk, he⟩

private theorem divisor_arrival_used {a : ℕ → ℕ} (h : Greedy a)
    {i u d : ℕ} (hu : 0 < u) (hd : 1 < d)
    (he : a (i + 1) = d * u) : ¬ Fresh a i (a i) u := by
  intro hf
  have hle := fresh_lower_bound h rfl hu hf
  rw [he] at hle
  nlinarith

private theorem high_arrival_lift {a : ℕ → ℕ} (h : Greedy a)
    {N i u v d : ℕ} (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v)
    (hd : 1 < d) (hf : Fresh a N u v) (hi : i < N)
    (he : a (i + 1) = d * u) (hz : v ≤ a i) :
    ∃ j < i, a j = a i ∧ a (j + 1) = u := by
  have hc : Nat.Coprime u (a i) := by
    have hc := (prim i hi).symm
    rw [he] at hc
    exact hc.of_dvd_left (dvd_mul_left u d)
  have hfr : Fresh a i u v := fun k hk hki => hf k hk (by omega)
  have hused : ¬ Fresh a i u (a i) := fun hfr' =>
    divisor_arrival_used h hu hd he (fresh_comm.mp hfr')
  exact high_used_incoming h (fun k hk => prim k (by omega))
    hu hv hc hfr hz hused

private theorem visit_balance (a : ℕ → ℕ) (N x : ℕ) :
    (ArrI a N x).card + (if a 0 = x then 1 else 0) =
      (DepI a N x).card + (if a N = x then 1 else 0) := by
  induction N with
  | zero => simp [ArrI, DepI]
  | succ N ih =>
    have hfilter (P : ℕ → Prop) [DecidablePred P] :
        ((Finset.range (N + 1)).filter P).card =
          ((Finset.range N).filter P).card + (if P N then 1 else 0) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem]
        simp
      · simp
    unfold ArrI DepI at *
    rw [hfilter, hfilter]
    omega

private theorem edge_ratio_injective {a : ℕ → ℕ} (h : Greedy a)
    {i j : ℕ}
    (he : ratio (a (i + 1)) (a i) = ratio (a (j + 1)) (a j)) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have hf := chosen_fresh h j
    exact False.elim (hf (i + 1) (by omega) (by omega) (by simpa using he))
  · exact hij
  · have hf := chosen_fresh h i
    exact False.elim (hf (j + 1) (by omega) (by omega) (by simpa using he.symm))

private theorem arr_card {a : ℕ → ℕ} (h : Greedy a) (N x : ℕ) :
    (Arr a N x).card = (ArrI a N x).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  exact edge_ratio_injective h (by rw [hi', hj', he])

private theorem dep_card {a : ℕ → ℕ} (h : Greedy a) (N x : ℕ) :
    (Dep a N x).card = (DepI a N x).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  change a (i + 1) = a (j + 1) at he
  exact edge_ratio_injective h (by rw [hi', hj', he])

private theorem arr_dep_disjoint {a : ℕ → ℕ} (h : Greedy a)
    {N x : ℕ} (prim : Primitive a N) (hx : 1 < x) :
    Disjoint (Arr a N x) (Dep a N x) := by
  apply Finset.disjoint_left.mpr
  intro z hz hzd
  obtain ⟨i, hi, hez⟩ := Finset.mem_image.mp hz
  obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hzd
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hij := edge_ratio_injective h (show
    ratio (a (i + 1)) (a i) = ratio (a (j + 1)) (a j) by
      rw [hi'.2, hj'.2, hez, hjz]
      exact ratio_comm _ _)
  subst j
  have hc := prim i (Finset.mem_range.mp hi'.1)
  rw [hi'.2, hj'.2] at hc
  simp at hc
  omega

private theorem dep_low {a : ℕ → ℕ} (h : Greedy a) {N x B : ℕ}
    (prim : Primitive a N) (hB : 0 < B) (hf : Fresh a N x B) :
    Dep a N x ⊆ Low x B := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hi := Finset.mem_range.mp hi
  have hc := prim i hi
  rw [he] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (departure_below_fresh h hf hB hi he), positive a h _, hc⟩

private theorem arr_low {a : ℕ → ℕ} (h : Greedy a) {N x B : ℕ}
    (prim : Primitive a N) :
    (Arr a N x).filter (fun z => z < B) ⊆ Low x B := by
  intro z hz
  obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hc := prim i (Finset.mem_range.mp hi)
  rw [he] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, positive a h _, hc.symm⟩

private theorem dep_low_filter {a : ℕ → ℕ} (h : Greedy a) {N x B : ℕ}
    (prim : Primitive a N) :
    (Dep a N x).filter (fun z => z < B) ⊆ Low x B := by
  intro z hz
  obtain ⟨hd, hlt⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hc := prim i (Finset.mem_range.mp hi)
  rw [he] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, positive a h _, hc⟩

private theorem high_arr_subset {a : ℕ → ℕ} (h : Greedy a) {N u v d : ℕ}
    (prim : Primitive a N) (hu : 0 < u) (hv : 0 < v) (hd : 1 < d)
    (hf : Fresh a N u v) :
    (Arr a N (d * u)).filter (fun z => v ≤ z) ⊆
      (Arr a N u).filter (fun z => v ≤ z) := by
  intro z hz
  obtain ⟨ha, hz⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hi := Finset.mem_range.mp hi
  obtain ⟨j, hj, hej, hju⟩ := high_arrival_lift h prim hu hv hd hf hi he hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans hi), hju⟩, hej⟩, hz⟩

private theorem saturation_subset {a : ℕ → ℕ} (h : Greedy a)
    {N x B : ℕ} (prim : Primitive a N) (hx : 0 < x)
    (hs : ∀ z, 0 < z → z < B → Nat.Coprime x z → ¬ Fresh a N x z) :
    Low x B ⊆ Arr a N x ∪ Dep a N x := by
  intro z hz
  obtain ⟨hz, hpos, hcop⟩ := Finset.mem_filter.mp hz
  obtain ⟨i, hi, he⟩ := used_edge h prim hx hpos hcop
    (hs z hpos (Finset.mem_range.mp hz) hcop)
  rcases he with he | he
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, he.1⟩, he.2⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, he.2⟩, he.1⟩))

private theorem nonunit_dep_balance {a : ℕ → ℕ} (h : Greedy a)
    {N x : ℕ} (hx : 1 < x) :
    (Dep a N x).card + (if a N = x then 1 else 0) = (Arr a N x).card := by
  have hb := visit_balance a N x
  rw [h.1, ← arr_card h, ← dep_card h] at hb
  have hx1 : 1 ≠ x := by omega
  simpa only [hx1, if_false, Nat.add_zero] using hb.symm

private theorem a_one_eq_one {a : ℕ → ℕ} (h : Greedy a) : a 1 = 1 := by
  have h1 := h.2 1 (by decide)
  have hadm : Admissible a 1 1 := fun k hk hlt => by omega
  by_contra hne
  exact h1.2.2 1 (by decide) (by omega) hadm

private theorem a_two_eq_two {a : ℕ → ℕ} (h : Greedy a) : a 2 = 2 := by
  have h0 := h.1
  have h1 := a_one_eq_one h
  have h2 := h.2 2 (by decide)
  have hne1 : a 2 ≠ 1 := by
    intro heq
    have hadm := h2.2.1 1 (by decide) (by decide)
    simp only [Nat.sub_self, Nat.add_one_sub_one, h0, h1, heq] at hadm
    exact hadm rfl
  have hadm2 : Admissible a 2 2 := by
    intro k hk hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [Nat.sub_self, Nat.add_one_sub_one, h0, h1]
    unfold ratio
    norm_num
  have hle2 : a 2 ≤ 2 := by
    by_contra! hgt
    exact h2.2.2 2 (by decide) hgt hadm2
  have hpos := h2.1
  omega

private theorem not_one_mem_dep_two {a : ℕ → ℕ} (h : Greedy a) (N : ℕ) :
    1 ∉ Dep a N 2 := by
  intro hmem
  obtain ⟨i, hi, hi1⟩ := Finset.mem_image.mp hmem
  have hi2 := (Finset.mem_filter.mp hi).2
  have h1 := a_one_eq_one h
  have h2 := a_two_eq_two h
  have heq : i = 1 := edge_ratio_injective h (by
    rw [hi1, hi2, h1, h2]
    exact ratio_comm 1 2)
  subst i
  omega

private theorem a_last_ne_one {a : ℕ → ℕ} (h : Greedy a) {n : ℕ}
    (h2 : 2 = a n ∨ 2 = a (n + 1)) : a (n + 1) ≠ 1 := by
  intro hlast
  have han : a n = 2 := (h2.resolve_right (by omega)).symm
  have h1 := a_one_eq_one h
  have h2a := a_two_eq_two h
  have heq : n = 1 := edge_ratio_injective h (by
    rw [hlast, han, h1, h2a]
    exact ratio_comm 1 2)
  subst n
  omega

private theorem two_le_succ_of_two_endpoint {a : ℕ → ℕ} (h : Greedy a) {n : ℕ}
    (h2 : 2 = a n ∨ 2 = a (n + 1)) : 2 ≤ n + 1 := by
  by_contra! hlt
  have hn0 : n = 0 := by omega
  subst n
  have h0 := h.1
  have h1 := a_one_eq_one h
  rcases h2 with h2 | h2
  · omega
  · simp only [Nat.zero_add, h1] at h2
    omega

-- Departures from 2 and departures from 1 are completely disjoint.
private theorem dep_two_disjoint_dep_one {a : ℕ → ℕ} (h : Greedy a) {N : ℕ}
    (prim : Primitive a N) : Disjoint (Dep a N 2) (Dep a N 1) := by
  apply Finset.disjoint_left.mpr
  intro z hz2 hz1
  obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz2
  obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz1
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hz_ne1 : z ≠ 1 := fun hEq => not_one_mem_dep_two h N (hEq ▸ hz2)
  have hz_ne2 : z ≠ 2 := by
    intro hEq
    have hc := prim i (Finset.mem_range.mp hi'.1)
    rw [hi'.2, hiz, hEq] at hc
    exact (by decide : ¬ Nat.Coprime 2 2) hc
  have hij : i ≠ j := by
    intro hEq
    subst j
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hf1 : Fresh a (i + 1) z 1 := by
      intro k hk hki hr
      have hcf := chosen_fresh h j k hk (by omega)
      apply hcf
      rw [hj'.2, hjz]
      exact hr.trans (ratio_comm 1 z)
    have hnext := fresh_current_unit_step h (by rw [hiz]; exact hf1)
    have heq : i + 1 = j := edge_ratio_injective h (by
      rw [hnext, hiz, hj'.2, hjz]
      exact ratio_comm 1 z)
    rw [← heq, hiz] at hj'
    exact hz_ne1 hj'.2
  · have hf2 : Fresh a (j + 1) z 2 := by
      intro k hk hkj hr
      have hcf := chosen_fresh h i k hk (by omega)
      apply hcf
      rw [hi'.2, hiz]
      exact hr.trans (ratio_comm 2 z)
    have hle := fresh_lower_bound h hjz (by decide : 0 < (2 : ℕ)) hf2
    have hne1 : a (j + 1 + 1) ≠ 1 := by
      intro h1
      have heq : j + 1 = j := edge_ratio_injective h (by
        rw [h1, hjz, hj'.2]
        exact ratio_comm 1 z)
      omega
    have hpos := positive a h (j + 1 + 1)
    have hnext : a (j + 1 + 1) = 2 := by omega
    have heq : j + 1 = i := edge_ratio_injective h (by
      rw [hnext, hjz, hi'.2, hiz]
      exact ratio_comm 2 z)
    rw [← heq, hjz] at hi'
    exact hz_ne2 hi'.2

-- Every departure from 2 other than the current endpoint must arrive at 1.
private theorem dep_two_erase_subset_arr_one {a : ℕ → ℕ} (h : Greedy a) {N : ℕ}
    (prim : Primitive a N) : (Dep a N 2).erase (a N) ⊆ Arr a N 1 := by
  intro z hz
  obtain ⟨hne, hz2⟩ := Finset.mem_erase.mp hz
  obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz2
  have hi' := Finset.mem_filter.mp hi
  have hiN : i < N := Finset.mem_range.mp hi'.1
  have hi1N : i + 1 < N := by
    by_contra! hge
    have heq : i + 1 = N := by omega
    exact hne (hiz.symm.trans (congrArg a heq))
  have hused : ¬ Fresh a N z 1 := fun hfr =>
    fresh_unit_no_occurrence h hfr hi1N hiz
  have hzpos : 0 < z := hiz ▸ positive a h (i + 1)
  obtain ⟨k, hk, hke⟩ := used_edge h prim hzpos (by decide : 0 < (1 : ℕ))
    (Nat.coprime_one_right z) hused
  rcases hke with hke | hke
  · exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hke.2⟩, hke.1⟩
  · have hzd1 : z ∈ Dep a N 1 := Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hke.1⟩, hke.2⟩
    exact False.elim (Finset.disjoint_left.mp (dep_two_disjoint_dep_one h prim) hz2 hzd1)

private theorem low_one_card {v : ℕ} (hv : 0 < v) : (Low 1 v).card = v - 1 := by
  have heq : Low 1 v = (Finset.range v).erase 0 := by
    ext z
    simp only [Low, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
      Nat.coprime_one_left_eq_true, and_true]
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]

private theorem low_two_card (m : ℕ) : (Low 2 (2 * m)).card = m := by
  have heq : Low 2 (2 * m) = (Finset.range m).image (fun k => 2 * k + 1) := by
    ext z
    simp only [Low, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      Nat.coprime_two_left]
    constructor
    · rintro ⟨hzlt, _, ⟨k, hk⟩⟩
      refine ⟨k, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, by omega, ⟨k, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ (fun k₁ k₂ h => by omega), Finset.card_range]

private theorem arr_one_inter_dep_one {a : ℕ → ℕ} (h : Greedy a) (N v : ℕ) :
    (Arr a N 1).filter (fun z => z < v) ∩ Dep a N 1 ⊆ {1} := by
  intro z hz
  obtain ⟨ha, hd⟩ := Finset.mem_inter.mp hz
  have ha' := (Finset.mem_filter.mp ha).1
  obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp ha'
  obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hd
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have heq : i = j := edge_ratio_injective h (by
    rw [hi', hj', hiz, hjz]
    exact ratio_comm 1 z)
  subst j
  exact Finset.mem_singleton.mpr (hiz.symm.trans hj')

private theorem arr_one_balance_bound {a : ℕ → ℕ} (h : Greedy a) {N v : ℕ}
    (prim : Primitive a N) (hv : 0 < v) (hf : Fresh a N 1 v) (hne1 : a N ≠ 1) :
    2 * ((Arr a N 1).filter (fun z => z < v)).card +
      ((Arr a N 1).filter (fun z => v ≤ z)).card + 1 ≤ v := by
  have hbal := visit_balance a N 1
  rw [h.1, ← arr_card h, ← dep_card h] at hbal
  simp only [if_true, hne1, if_false, Nat.add_zero] at hbal
  have hsplit : ((Arr a N 1).filter (fun z => z < v)).card +
      ((Arr a N 1).filter (fun z => v ≤ z)).card = (Arr a N 1).card := by
    simpa only [not_lt] using
      Finset.card_filter_add_card_filter_not (s := Arr a N 1) (fun z => z < v)
  have hA : (Arr a N 1).filter (fun z => z < v) ⊆ Low 1 v := arr_low h prim
  have hD : Dep a N 1 ⊆ Low 1 v := dep_low h prim hv hf
  have hunion : ((Arr a N 1).filter (fun z => z < v) ∪ Dep a N 1).card ≤ v - 1 := by
    have hc := Finset.card_le_card (Finset.union_subset hA hD)
    rwa [low_one_card hv] at hc
  have hinter : ((Arr a N 1).filter (fun z => z < v) ∩ Dep a N 1).card ≤ 1 := by
    have hc := Finset.card_le_card (arr_one_inter_dep_one h N v)
    simpa using hc
  have hci := Finset.card_union_add_card_inter ((Arr a N 1).filter (fun z => z < v)) (Dep a N 1)
  omega

private theorem card_le_card_erase_add_one (s : Finset ℕ) (x : ℕ) :
    s.card ≤ (s.erase x).card + 1 := by
  by_cases hx : x ∈ s
  · rw [Finset.card_erase_add_one hx]
  · rw [Finset.erase_eq_of_notMem hx]
    omega

theorem prove_H1 : OMA.R_oeis_a067992_R3.H1 := by
  intro a n v h0 hg prim _ hv2 heven _ h2 hf _
  have h : Greedy a := ⟨h0, hg⟩
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hN2 : 2 ≤ n + 1 := two_le_succ_of_two_endpoint h h2
  have hne1 : a (n + 1) ≠ 1 := a_last_ne_one h h2
  have hf' : Fresh a (n + 1) 1 (2 * m) := hf
  by_contra! hsat
  have hsat' : ∀ z, 0 < z → z < 2 * (2 * m) → Nat.Coprime 2 z → ¬ Fresh a (n + 1) 2 z := by
    intro z hz hlt hcop hfr
    obtain ⟨k, hk, hkn, hr⟩ := hsat z hz hlt hcop
    exact hfr k hk hkn hr
  let A2lo := (Arr a (n + 1) 2).filter (fun z => z < 2 * m)
  let A2hi := (Arr a (n + 1) 2).filter (fun z => 2 * m ≤ z)
  let D2lo := (Dep a (n + 1) 2).filter (fun z => z < 2 * m)
  let D2hi := (Dep a (n + 1) 2).filter (fun z => 2 * m ≤ z)
  let A1lo := (Arr a (n + 1) 1).filter (fun z => z < 2 * m)
  let A1hi := (Arr a (n + 1) 1).filter (fun z => 2 * m ≤ z)
  have hsat_card : 2 * m ≤ (Arr a (n + 1) 2).card + (Dep a (n + 1) 2).card := by
    have hc := Finset.card_le_card (saturation_subset h prim (by decide : 0 < (2 : ℕ)) hsat')
    have hu := Finset.card_union_le (Arr a (n + 1) 2) (Dep a (n + 1) 2)
    rw [low_two_card (2 * m)] at hc
    omega
  have hsplitA2 : A2lo.card + A2hi.card = (Arr a (n + 1) 2).card := by
    simpa only [A2lo, A2hi, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Arr a (n + 1) 2) (fun z => z < 2 * m)
  have hsplitD2 : D2lo.card + D2hi.card = (Dep a (n + 1) 2).card := by
    simpa only [D2lo, D2hi, not_lt] using
      Finset.card_filter_add_card_filter_not (s := Dep a (n + 1) 2) (fun z => z < 2 * m)
  have hdj2 : Disjoint (Arr a (n + 1) 2) (Dep a (n + 1) 2) :=
    arr_dep_disjoint h prim (by decide : 1 < (2 : ℕ))
  have hlow2 : A2lo.card + D2lo.card ≤ m := by
    have hdj : Disjoint A2lo D2lo :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdj2
    have hsub : A2lo ∪ D2lo ⊆ Low 2 (2 * m) :=
      Finset.union_subset (arr_low h prim) (dep_low_filter h prim)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, low_two_card m] at hc
    exact hc
  have h1A2lo : 1 ≤ A2lo.card := by
    have hmem : 1 ∈ A2lo := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), a_two_eq_two h⟩, a_one_eq_one h⟩, by omega⟩
    exact Finset.card_pos.mpr ⟨1, hmem⟩
  have hbal2 := nonunit_dep_balance h (N := n + 1) (x := 2) (by decide : 1 < (2 : ℕ))
  by_cases hDhi : D2hi.card = 0
  · split at hbal2 <;> omega
  · have hex : ∃ i, i < n + 1 ∧ a i = 2 ∧ 2 * m ≤ a (i + 1) := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hDhi)
      obtain ⟨hzd, hge⟩ := Finset.mem_filter.mp hz
      obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hzd
      obtain ⟨hir, hi2⟩ := Finset.mem_filter.mp hi
      exact ⟨i, Finset.mem_range.mp hir, hi2, hiz.symm ▸ hge⟩
    classical
    let t := Nat.find hex
    have ht : t < n + 1 ∧ a t = 2 ∧ 2 * m ≤ a (t + 1) := Nat.find_spec hex
    have htmin : ∀ i < t, ¬ (i < n + 1 ∧ a i = 2 ∧ 2 * m ≤ a (i + 1)) :=
      fun i hi => Nat.find_min hex hi
    have hDep_t : Dep a t 2 ⊆ D2lo := by
      intro z hz
      obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz
      obtain ⟨hir, hi2⟩ := Finset.mem_filter.mp hi
      have hit : i < t := Finset.mem_range.mp hir
      have hlt : z < 2 * m := by
        by_contra! hge
        exact htmin i hit ⟨hit.trans ht.1, hi2, hiz ▸ hge⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hit.trans ht.1), hi2⟩, hiz⟩, hlt⟩
    have hsat_t : Low 2 (2 * m) ⊆ Arr a t 2 ∪ Dep a t 2 := by
      apply saturation_subset h (fun k hk => prim k (hk.trans ht.1)) (by decide : 0 < (2 : ℕ))
      intro z hz hlt _ hfr
      have hle := fresh_lower_bound h ht.2.1 hz hfr
      omega
    have hbal_t := nonunit_dep_balance h (N := t) (x := 2) (by decide : 1 < (2 : ℕ))
    simp only [ht.2.1, if_true] at hbal_t
    have hD2lo_lower : m ≤ 2 * D2lo.card + 1 := by
      have h1 := Finset.card_le_card hsat_t
      have h2u := Finset.card_union_le (Arr a t 2) (Dep a t 2)
      have h3 := Finset.card_le_card hDep_t
      rw [low_two_card m] at h1
      omega
    have haN_not_D2lo : a (n + 1) ∉ D2lo := by
      intro haN
      have haN_lt : a (n + 1) < 2 * m := (Finset.mem_filter.mp haN).2
      rcases h2 with h2l | h2r
      · have htn : t < n := by
          have hne : t ≠ n := by
            intro hEq
            have hge : 2 * m ≤ a (n + 1) := hEq ▸ ht.2.2
            omega
          omega
        have hfr : Fresh a t 2 (a (n + 1)) := by
          intro k hk hkt hr
          have hcf := chosen_fresh h n k hk (by omega)
          apply hcf
          simpa only [← h2l] using hr
        have hle := fresh_lower_bound h ht.2.1 (positive a h (n + 1)) hfr
        omega
      · have hlow := dep_low_filter h prim haN
        have hcop : Nat.Coprime 2 (a (n + 1)) := (Finset.mem_filter.mp hlow).2.2
        rw [← h2r] at hcop
        exact (by decide : ¬ Nat.Coprime 2 2) hcop
    have hA1lo_lower : D2lo.card + 1 ≤ A1lo.card := by
      have hsub : insert 1 D2lo ⊆ A1lo := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a_one_eq_one h⟩, h.1⟩,
            by omega⟩
        · have hne : z ≠ a (n + 1) := fun hEq => haN_not_D2lo (hEq ▸ hz)
          obtain ⟨hzd, hlt⟩ := Finset.mem_filter.mp hz
          have ha1 := dep_two_erase_subset_arr_one h prim (Finset.mem_erase.mpr ⟨hne, hzd⟩)
          exact Finset.mem_filter.mpr ⟨ha1, hlt⟩
      have hnot1 : 1 ∉ D2lo := fun h1 =>
        not_one_mem_dep_two h (n + 1) (Finset.mem_filter.mp h1).1
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hnot1] at hc
    have hA1hi_lower : A2hi.card + D2hi.card ≤ A1hi.card + 1 := by
      have hA2hi_sub : A2hi ⊆ A1hi := by
        simpa only [A2hi, A1hi, Nat.mul_one] using
          high_arr_subset h prim (u := 1) (v := 2 * m) (d := 2)
            (by decide) (by omega) (by decide) hf'
      have hD2hi_sub : D2hi.erase (a (n + 1)) ⊆ A1hi := by
        intro z hz
        obtain ⟨hne, hzd⟩ := Finset.mem_erase.mp hz
        obtain ⟨hdep, hge⟩ := Finset.mem_filter.mp hzd
        exact Finset.mem_filter.mpr
          ⟨dep_two_erase_subset_arr_one h prim (Finset.mem_erase.mpr ⟨hne, hdep⟩), hge⟩
      have hdj_hi : Disjoint A2hi (D2hi.erase (a (n + 1))) :=
        Disjoint.mono (Finset.filter_subset _ _)
          ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) hdj2
      have hc := Finset.card_le_card (Finset.union_subset hA2hi_sub hD2hi_sub)
      rw [Finset.card_union_of_disjoint hdj_hi] at hc
      have her := card_le_card_erase_add_one D2hi (a (n + 1))
      omega
    have h1bal := arr_one_balance_bound h prim (by omega : 0 < 2 * m) hf' hne1
    change 2 * A1lo.card + A1hi.card + 1 ≤ 2 * m at h1bal
    omega

end OMA_A067992_R3_H1

theorem OMA.solution : OMA.R_oeis_a067992_R3.H1 :=
  OMA_A067992_R3_H1.prove_H1
