import OMAStatements.S_mo_498104

open OMA.S_mo_498104
open Filter Topology
open scoped ENNReal NNReal

namespace MO498104

open Classical in
/-- neighbours -/
noncomputable def nb (h : ℕ) : Finset ℕ := if Even h then {h, h + 1, h / 2} else {h, h + 1}

lemma edge_iff (a b : ℕ) : Edge a b ↔ b ∈ nb a := by
  unfold Edge nb
  by_cases he : Even a <;> simp [he, or_comm, eq_comm]

open Classical in
noncomputable def Fw (P : ℕ → Prop) : ℕ → ℕ → Finset (List ℕ)
  | 0, h => if 1 ≤ h ∧ P h then {[h]} else ∅
  | n + 1, h => if 1 ≤ h ∧ P h then (nb h).biUnion (fun h' => (Fw P n h').image (List.cons h)) else ∅

lemma mem_Fw (P : ℕ → Prop) (n : ℕ) : ∀ (h : ℕ) (l : List ℕ), l ∈ Fw P n h ↔
    (l.length = n + 1 ∧ l.head? = some h ∧ l.IsChain Edge ∧ ∀ x ∈ l, 1 ≤ x ∧ P x) := by
  induction n with
  | zero =>
    intro h l
    by_cases hv : 1 ≤ h ∧ P h
    · simp only [Fw, hv, and_self, if_true, Finset.mem_singleton]
      constructor
      · rintro rfl
        simp [hv]
      · rintro ⟨hl, hh, -, -⟩
        match l, hl, hh with
        | [a], _, hh => simp at hh; simp [hh]
    · simp only [Fw, hv, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨hl, hh, -, hall⟩
      match l, hl, hh with
      | [a], _, hh =>
        simp at hh
        subst hh
        exact hv (hall a (by simp))
  | succ n ih =>
    intro h l
    by_cases hv : 1 ≤ h ∧ P h
    · simp only [Fw, hv, and_self, if_true, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨h', hh', l', hl', rfl⟩
        rw [ih] at hl'
        obtain ⟨hlen, hhd, hch, hall⟩ := hl'
        refine ⟨by simp [hlen], by simp, ?_, ?_⟩
        · rw [List.isChain_cons]
          refine ⟨?_, hch⟩
          intro y hy
          rw [hhd] at hy
          simp at hy
          subst hy
          exact (edge_iff _ _).2 hh'
        · intro x hx
          simp at hx
          rcases hx with rfl | hx
          · exact hv
          · exact hall x hx
      · rintro ⟨hlen, hhd, hch, hall⟩
        match l, hlen, hhd, hch, hall with
        | a :: t, hlen, hhd, hch, hall =>
          simp at hhd
          subst hhd
          match t, hlen, hch with
          | b :: t', hlen, hch =>
            rw [List.isChain_cons] at hch
            refine ⟨b, ?_, b :: t', ?_, rfl⟩
            · exact (edge_iff _ _).1 (hch.1 b (by simp))
            · rw [ih]
              refine ⟨by simpa using hlen, by simp, hch.2, ?_⟩
              intro x hx
              exact hall x (by simp [hx])
    · simp only [Fw, hv, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hhd, hch, hall⟩
      match l, hlen, hhd with
      | a :: t, hlen, hhd =>
        simp at hhd
        subst hhd
        exact hv (hall a (by simp))

noncomputable def cnt (P : ℕ → Prop) (n h : ℕ) : ℕ := (Fw P n h).card

open Classical in
lemma cnt_zero (P : ℕ → Prop) (h : ℕ) : cnt P 0 h = if 1 ≤ h ∧ P h then 1 else 0 := by
  classical
  unfold cnt Fw
  split_ifs <;> simp

open Classical in
lemma cnt_succ (P : ℕ → Prop) (n h : ℕ) :
    cnt P (n + 1) h = if 1 ≤ h ∧ P h then ∑ h' ∈ nb h, cnt P n h' else 0 := by
  classical
  unfold cnt
  by_cases hv : 1 ≤ h ∧ P h
  · simp only [Fw, hv, and_self, if_true]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun h' _ => ?_)
      exact Finset.card_image_of_injective _ (List.cons_injective)
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hla hlb
      simp only [Finset.mem_image] at hla hlb
      obtain ⟨l1, h1, rfl⟩ := hla
      obtain ⟨l2, h2, h3⟩ := hlb
      rw [mem_Fw] at h1 h2
      have e := List.cons_injective h3
      subst e
      have := h1.2.1.symm.trans h2.2.1
      exact hab (Option.some_injective _ this)
  · simp [Fw, hv]

lemma walkCount_eq (P : ℕ → Prop) (n : ℕ) : walkCount P n = cnt P n 1 := by
  unfold walkCount cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext l
  simp [mem_Fw]

open Classical in
noncomputable def R (P : ℕ → Prop) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, h => if 1 ≤ h ∧ P h then f h else 0
  | n + 1, h => if 1 ≤ h ∧ P h then ∑ h' ∈ nb h, R P f n h' else 0

open Classical in
lemma cnt_eq_R (P : ℕ → Prop) (n : ℕ) : ∀ h, (cnt P n h : ℝ) = R P (fun _ => 1) n h := by
  induction n with
  | zero =>
    intro h
    rw [cnt_zero]
    simp only [R]
    split_ifs <;> simp
  | succ n ih =>
    intro h
    rw [cnt_succ]
    simp only [R]
    split_ifs
    · push_cast
      exact Finset.sum_congr rfl (fun h' _ => ih h')
    · simp

lemma R_nonneg (P : ℕ → Prop) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) (n : ℕ) :
    ∀ h, 0 ≤ R P f n h := by
  classical
  induction n with
  | zero =>
    intro h
    simp only [R]
    split_ifs
    · exact hf h
    · exact le_rfl
  | succ n ih =>
    intro h
    simp only [R]
    split_ifs
    · exact Finset.sum_nonneg (fun h' _ => ih h')
    · exact le_rfl

lemma R_upper (P : ℕ → Prop) (g : ℕ → ℝ) (M : ℝ) (hM : ∀ h, 1 ≤ h ∧ P h → g h ≤ M) (n : ℕ) :
    ∀ h, R P g n h ≤ M * R P (fun _ => 1) n h := by
  classical
  induction n with
  | zero =>
    intro h
    simp only [R]
    split_ifs with hv
    · simpa using hM h hv
    · simp
  | succ n ih =>
    intro h
    simp only [R]
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h' _ => ih h')
    · simp

lemma nb_mem {h : ℕ} (hh : 1 ≤ h) {h' : ℕ} (hm : h' ∈ nb h) : 1 ≤ h' ∧ h' ≤ h + 1 := by
  unfold nb at hm
  split_ifs at hm with he
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    obtain ⟨k, hk⟩ := he
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

open Classical in
lemma R_lower (P : ℕ → Prop) (g : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ h, 1 ≤ h ∧ P h → r * g h ≤ ∑ h' ∈ nb h, (if 1 ≤ h' ∧ P h' then g h' else 0)) (n : ℕ) :
    ∀ h, r ^ n * (if 1 ≤ h ∧ P h then g h else 0) ≤ R P g n h := by
  classical
  induction n with
  | zero =>
    intro h
    simp only [R]
    split_ifs <;> simp
  | succ n ih =>
    intro h
    simp only [R]
    split_ifs with hv
    · calc r ^ (n + 1) * g h = r ^ n * (r * g h) := by ring
        _ ≤ r ^ n * ∑ h' ∈ nb h, (if 1 ≤ h' ∧ P h' then g h' else 0) :=
          mul_le_mul_of_nonneg_left (hg h hv) (pow_nonneg hr n)
        _ = ∑ h' ∈ nb h, r ^ n * (if 1 ≤ h' ∧ P h' then g h' else 0) := by rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum (fun h' _ => ih h')
    · simp

lemma R_lowerPhi (g φ : ℕ → ℝ) (hφ : Antitone φ)
    (hg : ∀ j, 1 ≤ j → φ j ≤ g j) (n : ℕ) :
    ∀ h, 1 ≤ h → φ (h + n) * R (fun _ => True) (fun _ => 1) n h ≤ R (fun _ => True) g n h := by
  classical
  induction n with
  | zero =>
    intro h hh
    simp only [R, hh, true_and, if_true, add_zero, mul_one]
    exact hg h hh
  | succ n ih =>
    intro h hh
    simp only [R, hh, true_and, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun h' hm => ?_)
    obtain ⟨h1, h2⟩ := nb_mem hh hm
    calc φ (h + (n + 1)) * R (fun _ => True) (fun _ => 1) n h'
        ≤ φ (h' + n) * R (fun _ => True) (fun _ => 1) n h' :=
          mul_le_mul_of_nonneg_right (hφ (by omega)) (R_nonneg _ _ (fun _ => zero_le_one) n h')
      _ ≤ _ := ih h' h1

lemma sum_nb (F : ℕ → ℝ) {h : ℕ} (hh : 1 ≤ h) :
    ∑ h' ∈ nb h, F h' = F h + F (h + 1) + (if Even h then F (h / 2) else 0) := by
  classical
  unfold nb
  by_cases he : Even h
  · obtain ⟨k, hk⟩ := he
    simp only [if_true, show Even h from ⟨k, hk⟩]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  · simp only [he, if_false]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    ring

lemma R_eig (g : ℕ → ℝ) (r : ℝ) (hg : ∀ h, 1 ≤ h → ∑ h' ∈ nb h, g h' = r * g h) (n : ℕ) :
    ∀ h, 1 ≤ h → R (fun _ => True) g n h = r ^ n * g h := by
  classical
  induction n with
  | zero =>
    intro h hh
    simp [R, hh]
  | succ n ih =>
    intro h hh
    simp only [R, hh, true_and, if_true]
    rw [Finset.sum_congr rfl (fun h' hm => ih h' (nb_mem hh hm).1), ← Finset.mul_sum, hg h hh]
    ring

noncomputable def u (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (r - 1) * u r (n + 1) - (if Even (n + 1) then u r ((n + 1) / 2) else 0)
decreasing_by all_goals omega

lemma u_succ (r : ℝ) {h : ℕ} (hh : 1 ≤ h) :
    u r (h + 1) = (r - 1) * u r h - (if Even h then u r (h / 2) else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  rw [u]

lemma u_eig (r : ℝ) {h : ℕ} (hh : 1 ≤ h) : ∑ h' ∈ nb h, u r h' = r * u r h := by
  rw [sum_nb _ hh, u_succ r hh]
  ring

open Classical in
lemma u_trunc (r : ℝ) (m : ℕ) (hm : u r (m + 1) ≤ 0) :
    ∀ h, 1 ≤ h ∧ h ≤ m →
      r * u r h ≤ ∑ h' ∈ nb h, (if 1 ≤ h' ∧ h' ≤ m then u r h' else 0) := by
  intro h ⟨h1, h2⟩
  rw [sum_nb _ h1]
  have key := u_eig r h1
  rw [sum_nb _ h1] at key
  have e1 : (if 1 ≤ h ∧ h ≤ m then u r h else 0) = u r h := by simp [h1, h2]
  have e3 : (if Even h then (if 1 ≤ h / 2 ∧ h / 2 ≤ m then u r (h / 2) else 0) else 0)
      = if Even h then u r (h / 2) else 0 := by
    split_ifs with he he2
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := he
      exact he2 ⟨by omega, by omega⟩
    · rfl
  rw [e1, e3]
  by_cases hlt : h + 1 ≤ m
  · have e2 : (if 1 ≤ h + 1 ∧ h + 1 ≤ m then u r (h + 1) else 0) = u r (h + 1) := by
      simp [hlt]
    rw [e2]
    linarith
  · have e2 : (if 1 ≤ h + 1 ∧ h + 1 ≤ m then u r (h + 1) else 0) = 0 := by
      simp [hlt]
    have : h = m := by omega
    subst this
    rw [e2]
    linarith

lemma root_pow (s : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (((s ^ n : ℝ≥0) : ℝ≥0∞)) ^ (1 / (n : ℝ)) = (s : ℝ≥0∞) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hn',
    ENNReal.rpow_one]

lemma root_le (x : ℝ≥0∞) (s : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (h : x ≤ ((s ^ n : ℝ≥0) : ℝ≥0∞)) :
    x ^ (1 / (n : ℝ)) ≤ (s : ℝ≥0∞) := by
  calc x ^ (1 / (n : ℝ)) ≤ (((s ^ n : ℝ≥0) : ℝ≥0∞)) ^ (1 / (n : ℝ)) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = s := root_pow s hn

lemma le_root (x : ℝ≥0∞) (s : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) (h : ((s ^ n : ℝ≥0) : ℝ≥0∞) ≤ x) :
    (s : ℝ≥0∞) ≤ x ^ (1 / (n : ℝ)) := by
  calc (s : ℝ≥0∞) = (((s ^ n : ℝ≥0) : ℝ≥0∞)) ^ (1 / (n : ℝ)) := (root_pow s hn).symm
    _ ≤ x ^ (1 / (n : ℝ)) := ENNReal.rpow_le_rpow h (by positivity)

lemma enn_le_of_real (a : ℕ) (b : ℝ≥0) (h : (a : ℝ) ≤ (b : ℝ)) : (a : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by
  rw [← ENNReal.coe_natCast]
  exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using h))

lemma enn_le_of_real' (a : ℕ) (b : ℝ≥0) (h : (b : ℝ) ≤ (a : ℝ)) : (b : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by
  rw [← ENNReal.coe_natCast]
  exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using h))

lemma limsup_ge (P : ℕ → Prop) (r : ℝ≥0) (M : ℝ) (hM : 0 < M)
    (h : ∀ n, (r : ℝ) ^ n ≤ M * (cnt P n 1 : ℝ)) :
    (r : ℝ≥0∞) ≤ limsup (fun n : ℕ => ((cnt P n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  refine ENNReal.le_of_forall_nnreal_lt (fun s hs => ?_)
  have hsr : s < r := by exact_mod_cast hs
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt s.coe_nonneg (by exact_mod_cast hsr)
  apply Filter.le_limsup_of_frequently_le'
  apply Filter.Eventually.frequently
  have ht : Tendsto (fun n : ℕ => ((s : ℝ) / r) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    rw [div_lt_one hr0]
    exact_mod_cast hsr
  have ev : ∀ᶠ n : ℕ in atTop, ((s : ℝ) / r) ^ n < 1 / M :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev, eventually_ge_atTop 1] with n hn hn1
  apply le_root _ _ hn1
  apply enn_le_of_real'
  have h1 : (s : ℝ) ^ n = ((s : ℝ) / r) ^ n * (r : ℝ) ^ n := by
    rw [div_pow]
    field_simp
  have h2 : M * (s : ℝ) ^ n ≤ (r : ℝ) ^ n := by
    rw [h1]
    have hrn : 0 < (r : ℝ) ^ n := pow_pos hr0 n
    have : M * ((s : ℝ) / r) ^ n ≤ 1 := by
      have := (lt_div_iff₀' hM).1 hn
      linarith
    nlinarith
  have h3 := h n
  push_cast
  by_contra hcon
  push Not at hcon
  have : M * (cnt P n 1 : ℝ) < M * (s : ℝ) ^ n := mul_lt_mul_of_pos_left hcon hM
  linarith

lemma limsup_le_of_bound (P : ℕ → Prop) (r : ℝ≥0) (hr : 0 < r) (C : ℝ) (d : ℕ)
    (h : ∀ n : ℕ, (cnt P n 1 : ℝ) ≤ C * ((n : ℝ) + 1) ^ d * (r : ℝ) ^ n) :
    limsup (fun n : ℕ => ((cnt P n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤ (r : ℝ≥0∞) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  obtain ⟨s, hrs, hsc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine le_trans ?_ hsc.le
  refine Filter.limsup_le_of_le (h := ?_)
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hq : 1 < (s : ℝ) / r := by rw [lt_div_iff₀ hr0]; linarith
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt d hq
  have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ d / ((s : ℝ) / r) ^ (n + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ d / ((s : ℝ) / r) ^ (n + 1))
      * ((s : ℝ) / r)) atTop (𝓝 0) := by
    simpa using (h1.const_mul C).mul_const ((s : ℝ) / r)
  have ev : ∀ᶠ n : ℕ in atTop, C * (((n + 1 : ℕ) : ℝ) ^ d / ((s : ℝ) / r) ^ (n + 1))
      * ((s : ℝ) / r) < 1 := h2.eventually (gt_mem_nhds one_pos)
  filter_upwards [ev, eventually_ge_atTop 1] with n hn hn1
  apply root_le _ _ hn1
  apply enn_le_of_real
  have hs0 : (s : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < s).ne'
  have hr0' : (r : ℝ) ≠ 0 := hr0.ne'
  have hqn : 0 < ((s : ℝ) / r) ^ n := by positivity
  have hq1 : 0 < ((s : ℝ) / r) := by positivity
  have h3 : C * ((n : ℝ) + 1) ^ d < ((s : ℝ) / r) ^ n := by
    have e : C * (((n + 1 : ℕ) : ℝ) ^ d / ((s : ℝ) / r) ^ (n + 1)) * ((s : ℝ) / r)
        = C * ((n : ℝ) + 1) ^ d / ((s : ℝ) / r) ^ n := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [e, div_lt_one hqn] at hn
    exact hn
  have h4 : (s : ℝ) ^ n = ((s : ℝ) / r) ^ n * (r : ℝ) ^ n := by
    rw [div_pow]
    field_simp
  push_cast
  calc (cnt P n 1 : ℝ) ≤ C * ((n : ℝ) + 1) ^ d * (r : ℝ) ^ n := h n
    _ ≤ ((s : ℝ) / r) ^ n * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right h3.le (by positivity)
    _ = (s : ℝ) ^ n := h4.symm

lemma u_one (r : ℝ) : u r 1 = 1 := by rw [u]

lemma u_two (r : ℝ) : u r 2 = r - 1 := by
  have := u_succ r (h := 1) le_rfl
  simp only [Nat.reduceAdd, u_one] at this
  rw [this]
  simp

lemma pos_of_not (r : ℝ≥0) (m : ℕ) (hm : 1 ≤ m) (hneg : u r (m + 1) ≤ 0) :
    (r : ℝ≥0∞) ≤ limsup (fun n : ℕ => ((cnt (fun x => x ≤ m) n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)))
      atTop := by
  classical
  set M : ℝ := 1 + ∑ h ∈ Finset.range (m + 1), |u r h| with hMdef
  have hM : 0 < M := by
    have : 0 ≤ ∑ h ∈ Finset.range (m + 1), |u r h| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  apply limsup_ge _ r M hM
  intro n
  have h1 := R_lower (fun x => x ≤ m) (u r) (r : ℝ) r.coe_nonneg
    (fun h hh => by convert u_trunc r m hneg h hh) n 1
  have h2 := R_upper (fun x => x ≤ m) (u r) M (fun h hh => by
    have hh' : h ∈ Finset.range (m + 1) := Finset.mem_range.2 (by have := hh.2; omega)
    have : |u r h| ≤ ∑ h ∈ Finset.range (m + 1), |u r h| :=
      Finset.single_le_sum (f := fun h => |u r h|) (fun _ _ => abs_nonneg _) hh'
    have := le_abs_self (u r h)
    linarith) n 1
  rw [← cnt_eq_R] at h2
  have hv : (1 ≤ 1 ∧ (fun x => x ≤ m) 1) := ⟨le_rfl, hm⟩
  simp only [hv, and_self, if_true, u_one, mul_one] at h1
  linarith

lemma u_half (r : ℝ) (hr : 1 < r) (hpos : ∀ m, 1 ≤ m → 0 < u r m) (h : ℕ) (hh : 2 ≤ h) :
    u r ((h + 1) / 2) ≤ r ^ 2 * u r h := by
  have hr2 : r - 1 ≤ r ^ 2 := by nlinarith
  have hr3 : (r - 1) ^ 2 ≤ r ^ 2 := by nlinarith
  have hr1 : 0 < r - 1 := by linarith
  -- key inequality for even h
  have even_case : ∀ m : ℕ, 1 ≤ m → u r m < (r - 1) * u r (2 * m) := by
    intro m hm
    have h3 := hpos (2 * m + 1) (by omega)
    rw [u_succ r (by omega)] at h3
    have he : Even (2 * m) := ⟨m, by ring⟩
    have e2 : 2 * m / 2 = m := by omega
    simp only [he, if_true, e2] at h3
    linarith
  rcases Nat.even_or_odd' h with ⟨m, hm | hm⟩
  · subst hm
    have : (2 * m + 1) / 2 = m := by omega
    rw [this]
    have h5 := hpos (2 * m) (by omega)
    have := even_case m (by omega)
    nlinarith
  · subst hm
    have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [e1]
    have h5 := u_succ r (h := 2 * m + 1) (by omega)
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    simp only [hodd, if_false, sub_zero] at h5
    have h6 := even_case (m + 1) (by omega)
    have e3 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e3] at h6
    rw [h5] at h6
    have h7 := hpos (2 * m + 1) (by omega)
    have h8 := hpos (m + 1) (by omega)
    -- u(m+1) <= r^2 (r-1) u(2m+1), and want u(m+1) <= r^2 u(2m+1)
    nlinarith

lemma u_lower (r : ℝ) (hr : 1 < r) (hpos : ∀ m, 1 ≤ m → 0 < u r m) :
    ∀ x : ℕ, 1 ≤ x → 1 ≤ r ^ (2 * (Nat.log 2 x + 1)) * u r (x + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hx1 : x = 1
    · subst hx1
      have := u_half r hr hpos 2 le_rfl
      have e : (2 + 1) / 2 = 1 := by norm_num
      rw [e, u_one] at this
      simpa using this
    · have hx2 : 2 ≤ x := by omega
      have ih' := ih (x / 2) (by omega) (by omega)
      have hlog : Nat.log 2 (x / 2) = Nat.log 2 x - 1 := Nat.log_div_base 2 x
      have hlogpos : 0 < Nat.log 2 x := Nat.log_pos (by norm_num) hx2
      have hhalf := u_half r hr hpos (x + 1) (by omega)
      have e : (x + 1 + 1) / 2 = x / 2 + 1 := by omega
      rw [e] at hhalf
      obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 x = k + 1 := ⟨Nat.log 2 x - 1, by omega⟩
      rw [hlog, hk] at ih'
      rw [hk]
      have e2 : k + 1 - 1 = k := by omega
      rw [e2] at ih'
      have hrp : 0 < r ^ (2 * (k + 1)) := pow_pos (by linarith) _
      calc (1 : ℝ) ≤ r ^ (2 * (k + 1)) * u r (x / 2 + 1) := ih'
        _ ≤ r ^ (2 * (k + 1)) * (r ^ 2 * u r (x + 1)) := mul_le_mul_of_nonneg_left hhalf hrp.le
        _ = r ^ (2 * (k + 1 + 1)) * u r (x + 1) := by ring

lemma u_poly (r : ℝ) (hr : 1 < r) (hpos : ∀ m, 1 ≤ m → 0 < u r m) :
    ∃ c : ℕ, ∀ h : ℕ, 1 ≤ h → 1 / ((4 : ℝ) ^ c * ((h : ℝ) + 1) ^ (2 * c)) ≤ u r h := by
  refine ⟨⌈r⌉₊, fun h hh => ?_⟩
  set c := ⌈r⌉₊ with hc
  have hrc : r ≤ (2 : ℝ) ^ c := by
    have h1 : r ≤ (c : ℝ) := Nat.le_ceil r
    have h2 : c < 2 ^ c := Nat.lt_two_pow_self
    have h3 : (c : ℝ) < (2 : ℝ) ^ c := by exact_mod_cast h2
    linarith
  have hr0 : 0 < r := by linarith
  have hden : 0 < (4 : ℝ) ^ c * ((h : ℝ) + 1) ^ (2 * c) := by positivity
  by_cases h1 : h = 1
  · subst h1
    rw [u_one, div_le_one hden]
    have a1 : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) ^ (2 * c) := one_le_pow₀ (by norm_num)
    nlinarith
  · have hx : 1 ≤ h - 1 := by omega
    have hl := u_lower r hr hpos (h - 1) hx
    have e : h - 1 + 1 = h := by omega
    rw [e] at hl
    have hupos := hpos h hh
    have hpow : (2 : ℝ) ^ Nat.log 2 (h - 1) ≤ (h : ℝ) + 1 := by
      have : 2 ^ Nat.log 2 (h - 1) ≤ h - 1 := Nat.pow_log_le_self 2 (by omega)
      have h' : ((2 ^ Nat.log 2 (h - 1) : ℕ) : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      have : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
      linarith
    have hA : r ^ (2 * (Nat.log 2 (h - 1) + 1)) ≤ (4 : ℝ) ^ c * ((h : ℝ) + 1) ^ (2 * c) := by
      calc r ^ (2 * (Nat.log 2 (h - 1) + 1)) ≤ ((2 : ℝ) ^ c) ^ (2 * (Nat.log 2 (h - 1) + 1)) :=
            pow_le_pow_left₀ hr0.le hrc _
        _ = (4 : ℝ) ^ c * ((2 : ℝ) ^ Nat.log 2 (h - 1)) ^ (2 * c) := by
            rw [← pow_mul, ← pow_mul]
            have : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [this, ← pow_mul, ← pow_add]
            congr 1
            ring
        _ ≤ (4 : ℝ) ^ c * ((h : ℝ) + 1) ^ (2 * c) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hpow _
    rw [div_le_iff₀ hden]
    nlinarith

lemma upper_bound (r : ℝ≥0)
    (H : ∀ k : ℕ, limsup (fun n : ℕ => ((cnt (fun x => x ≤ k) n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ)))
      atTop < (r : ℝ≥0∞)) :
    limsup (fun n : ℕ => ((cnt (fun _ => True) n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      ≤ (r : ℝ≥0∞) := by
  have hpos : ∀ m, 1 ≤ m → 0 < u (r : ℝ) m := by
    intro m hm
    by_contra hcon
    push Not at hcon
    by_cases hm1 : m = 1
    · subst hm1
      rw [u_one] at hcon
      linarith
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := pos_of_not r m' (by omega) hcon
      exact absurd (H m') (not_lt.2 this)
  have hr1 : (1 : ℝ) < r := by
    have := hpos 2 (by norm_num)
    rw [u_two] at this
    linarith
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  obtain ⟨c, hc⟩ := u_poly (r : ℝ) hr1 hpos
  set φ : ℕ → ℝ := fun N => 1 / ((4 : ℝ) ^ c * ((N : ℝ) + 1) ^ (2 * c)) with hφ
  have hanti : Antitone φ := by
    intro a b hab
    simp only [hφ]
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1) _
  have hlow := R_lowerPhi (u (r : ℝ)) φ hanti (fun j hj => hc j hj)
  have heig := R_eig (u (r : ℝ)) (r : ℝ) (fun h hh => u_eig (r : ℝ) hh)
  apply limsup_le_of_bound _ r hr0 ((4 : ℝ) ^ c * 2 ^ (2 * c)) (2 * c)
  intro n
  have h1 := hlow n 1 le_rfl
  rw [heig n 1 le_rfl, u_one, mul_one, ← cnt_eq_R] at h1
  simp only [hφ] at h1
  have hden : 0 < (4 : ℝ) ^ c * (((1 + n : ℕ) : ℝ) + 1) ^ (2 * c) := by positivity
  rw [one_div, inv_mul_le_iff₀ hden] at h1
  have h2 : (((1 + n : ℕ) : ℝ) + 1) ^ (2 * c) ≤ 2 ^ (2 * c) * ((n : ℝ) + 1) ^ (2 * c) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (cnt (fun _ => True) n 1 : ℝ) ≤ (4 : ℝ) ^ c * (((1 + n : ℕ) : ℝ) + 1) ^ (2 * c) * (r : ℝ) ^ n := by
        exact h1
    _ ≤ (4 : ℝ) ^ c * (2 ^ (2 * c) * ((n : ℝ) + 1) ^ (2 * c)) * (r : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (4 : ℝ) ^ c * 2 ^ (2 * c) * ((n : ℝ) + 1) ^ (2 * c) * (r : ℝ) ^ n := by ring

lemma cnt_mono (P Q : ℕ → Prop) (hPQ : ∀ x, P x → Q x) (n h : ℕ) : cnt P n h ≤ cnt Q n h := by
  unfold cnt
  apply Finset.card_le_card
  intro l hl
  rw [mem_Fw] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, fun x hx => ⟨(hl.2.2.2 x hx).1, hPQ x (hl.2.2.2 x hx).2⟩⟩

lemma Lmono (P Q : ℕ → Prop) (hPQ : ∀ x, P x → Q x) :
    limsup (fun n : ℕ => ((cnt P n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop ≤
      limsup (fun n : ℕ => ((cnt Q n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop := by
  refine Filter.limsup_le_limsup (h := Filter.Eventually.of_forall (fun n => ?_))
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact_mod_cast cnt_mono P Q hPQ n 1

end MO498104

theorem OMA.solution : type_of% @OMA.S_mo_498104.main := by
  simp only [MO498104.walkCount_eq]
  set L : ℕ → ℝ≥0∞ := fun k => limsup
    (fun n : ℕ => ((MO498104.cnt (fun x => x ≤ k) n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop with hL
  set Linf : ℝ≥0∞ := limsup
    (fun n : ℕ => ((MO498104.cnt (fun _ => True) n 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop with hLinf
  have hmono : Monotone L := by
    intro a b hab
    exact MO498104.Lmono _ _ (fun x hx => le_trans hx hab)
  have hle : ∀ k, L k ≤ Linf := fun k => MO498104.Lmono _ _ (fun _ _ => trivial)
  have hS : (⨆ k, L k) = Linf := by
    apply le_antisymm (iSup_le hle)
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
    have H : ∀ k : ℕ, L k < (r : ℝ≥0∞) := fun k => lt_of_le_of_lt (le_iSup L k) hr1
    have := MO498104.upper_bound r H
    exact absurd hr2 (not_lt.2 this)
  rw [← hS]
  exact tendsto_atTop_iSup hmono
