import OMAStatements.S_mo_115457

namespace OMA.P_mo_115457

open Finset

/-- signed sum -/
noncomputable def T {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) (P : Finset ι) : ℝ :=
  ∑ u ∈ s, (if u ∈ P then (1 : ℝ) else -1) * c u

lemma T_insert_out {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (c : ι → ℝ)
    {P : Finset ι} (hP : P ⊆ s) : T (insert a s) c P = - c a + T s c P := by
  unfold T
  rw [sum_insert ha, if_neg (fun h => ha (hP h))]
  ring

lemma T_insert_in {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (c : ι → ℝ)
    (P : Finset ι) : T (insert a s) c (insert a P) = c a + T s c P := by
  unfold T
  rw [sum_insert ha, if_pos (mem_insert_self a P), one_mul]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have : u ≠ a := fun h => ha (h ▸ hu)
  simp [mem_insert, this]

lemma moment2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    ∑ P ∈ s.powerset, T s c P ^ 2 = 2 ^ s.card * ∑ u ∈ s, c u ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [T]
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, sum_insert ha]
    have h1 : ∑ t ∈ s.powerset, T (insert a s) c t ^ 2 = ∑ t ∈ s.powerset, (- c a + T s c t) ^ 2 :=
      sum_congr rfl fun t ht => by rw [T_insert_out ha c (mem_powerset.mp ht)]
    have h2 : ∑ t ∈ s.powerset, T (insert a s) c (insert a t) ^ 2 =
        ∑ t ∈ s.powerset, (c a + T s c t) ^ 2 :=
      sum_congr rfl fun t _ => by rw [T_insert_in ha c t]
    rw [h1, h2, ← sum_add_distrib]
    have h3 : ∑ t ∈ s.powerset, ((- c a + T s c t) ^ 2 + (c a + T s c t) ^ 2) =
        ∑ t ∈ s.powerset, (2 * c a ^ 2 + 2 * T s c t ^ 2) :=
      sum_congr rfl fun t _ => by ring
    rw [h3, sum_add_distrib, sum_const, ← mul_sum, ih, card_powerset, nsmul_eq_mul]
    push_cast
    ring

lemma moment4 {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    ∑ P ∈ s.powerset, T s c P ^ 4 ≤ 3 * 2 ^ s.card * (∑ u ∈ s, c u ^ 2) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [T]
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, sum_insert ha]
    have h1 : ∑ t ∈ s.powerset, T (insert a s) c t ^ 4 = ∑ t ∈ s.powerset, (- c a + T s c t) ^ 4 :=
      sum_congr rfl fun t ht => by rw [T_insert_out ha c (mem_powerset.mp ht)]
    have h2 : ∑ t ∈ s.powerset, T (insert a s) c (insert a t) ^ 4 =
        ∑ t ∈ s.powerset, (c a + T s c t) ^ 4 :=
      sum_congr rfl fun t _ => by rw [T_insert_in ha c t]
    rw [h1, h2, ← sum_add_distrib]
    have h3 : ∑ t ∈ s.powerset, ((- c a + T s c t) ^ 4 + (c a + T s c t) ^ 4) =
        ∑ t ∈ s.powerset, (2 * c a ^ 4 + 12 * c a ^ 2 * T s c t ^ 2 + 2 * T s c t ^ 4) :=
      sum_congr rfl fun t _ => by ring
    rw [h3, sum_add_distrib, sum_add_distrib, sum_const, ← mul_sum, ← mul_sum, moment2,
      card_powerset, nsmul_eq_mul]
    push_cast
    have hQ : 0 ≤ ∑ u ∈ s, c u ^ 2 := sum_nonneg fun u _ => sq_nonneg _
    have hp : (0 : ℝ) < 2 ^ s.card := by positivity
    rw [show (2:ℝ) ^ (s.card + 1) = 2 * 2 ^ s.card by ring]
    nlinarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2), sq_nonneg (c a),
      mul_nonneg hp.le (mul_nonneg (sq_nonneg (c a)) hQ), mul_nonneg hp.le (sq_nonneg (c a ^ 2))]

lemma abs_ge (t l : ℝ) (hl : 0 ≤ l) : 3 * l ^ 2 * t ^ 2 - t ^ 4 ≤ 2 * l ^ 3 * |t| := by
  have hy := abs_nonneg t
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have ht4 : t ^ 4 = |t| ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, ht2]
  rw [ht2, ht4]
  nlinarith [mul_nonneg (sq_nonneg (|t| - l)) (add_nonneg hy (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl)),
    mul_nonneg hy (mul_nonneg (sq_nonneg (|t| - l)) (add_nonneg hy (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hl)))]

/-- average absolute value bound when all c u ^ 2 = 1/4 -/
lemma abs_sum_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ u, c u ^ 2 = 1 / 4) :
    2 ^ s.card * (9 / 32 * Real.sqrt s.card) ≤ ∑ P ∈ s.powerset, |T s c P| := by
  have hQ : ∑ u ∈ s, c u ^ 2 = s.card / 4 := by
    rw [sum_congr rfl fun u _ => hc u, sum_const, nsmul_eq_mul]; ring
  set r := Real.sqrt s.card with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = s.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (0 : ℝ) < 2 ^ s.card := by positivity
  -- l = r
  have key : ∑ P ∈ s.powerset, (3 * r ^ 2 * T s c P ^ 2 - T s c P ^ 4) ≤
      ∑ P ∈ s.powerset, 2 * r ^ 3 * |T s c P| :=
    sum_le_sum fun P _ => abs_ge _ _ hr0
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, moment2, hQ] at key
  have m4 := moment4 s c
  rw [hQ] at m4
  rw [← hr2] at key m4
  rcases eq_or_lt_of_le hr0 with h0 | hpos
  · rw [← h0]; simp only [mul_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
  · have hS := sum_nonneg (s := s.powerset) fun P _ => abs_nonneg (T s c P)
    have : 2 ^ s.card * (9 / 32 * r) * (2 * r ^ 3) ≤ (∑ P ∈ s.powerset, |T s c P|) * (2 * r ^ 3) := by
      nlinarith [pow_pos hpos 4]
    exact le_of_mul_le_mul_right this (by positivity)

variable {n : ℕ}

noncomputable def bb (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℝ :=
  (if G.Adj u v then (1 : ℝ) else 0) - 1 / 2

noncomputable def ind (S : Finset (Fin n)) (u : Fin n) : ℝ := if u ∈ S then 1 else 0

lemma bb_sq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : bb G u v ^ 2 = 1 / 4 := by
  unfold bb; split_ifs <;> norm_num

lemma bb_symm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : bb G u v = bb G v u := by
  unfold bb; simp [G.adj_comm]

lemma D_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    (OMA.S_mo_115457.cutEdges G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2 =
      ∑ u, ∑ v, bb G u v * ind S u * (1 - ind S v) := by
  have L : (OMA.S_mo_115457.cutEdges G S : ℝ) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, (if G.Adj u v then (1 : ℝ) else 0) := by
    unfold OMA.S_mo_115457.cutEdges
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
  have M : (S.card : ℝ) * (Sᶜ.card : ℝ) / 2 = ∑ u ∈ S, ∑ v ∈ Sᶜ, (1 / 2 : ℝ) := by
    simp only [sum_const, nsmul_eq_mul]; ring
  have R : ∑ u, ∑ v, bb G u v * ind S u * (1 - ind S v) = ∑ u ∈ S, ∑ v ∈ Sᶜ, bb G u v := by
    rw [← Finset.sum_add_sum_compl S]
    have h0 : ∑ u ∈ Sᶜ, ∑ v, bb G u v * ind S u * (1 - ind S v) = 0 :=
      sum_eq_zero fun u hu => sum_eq_zero fun v _ => by simp [ind, mem_compl.mp hu]
    rw [h0, add_zero]
    refine sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ v ∈ S, bb G u v * ind S u * (1 - ind S v) = 0 :=
      sum_eq_zero fun v hv => by simp [ind, hv]
    rw [h1, zero_add]
    exact sum_congr rfl fun v hv => by simp [ind, hu, mem_compl.mp hv]
  rw [L, M, R, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  rfl

lemma split (A : Finset (Fin n)) (F G : Fin n → ℝ) :
    ∑ u, (if u ∈ A then F u else G u) = ∑ u ∈ A, F u + ∑ u ∈ Aᶜ, G u := by
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · exact sum_congr rfl fun u hu => by rw [if_pos hu]
  · exact sum_congr rfl fun u hu => by rw [if_neg (mem_compl.mp hu)]

lemma diff (A : Finset (Fin n)) (b : Fin n → Fin n → ℝ) (hb : ∀ u v, b u v = b v u)
    (p q : Fin n → ℝ) :
    (∑ u, ∑ v, b u v * (if u ∈ A then p u else q u) * (1 - (if v ∈ A then p v else q v))) -
      (∑ u, ∑ v, b u v * (if u ∈ A then p u else 1 - q u) *
        (1 - (if v ∈ A then p v else 1 - q v))) =
      ∑ v ∈ Aᶜ, (1 - 2 * q v) * ∑ u ∈ A, b u v * (2 * p u - 1) := by
  rw [← sum_sub_distrib]
  have key : ∀ u, (∑ v, b u v * (if u ∈ A then p u else q u) * (1 - (if v ∈ A then p v else q v))) -
      (∑ v, b u v * (if u ∈ A then p u else 1 - q u) * (1 - (if v ∈ A then p v else 1 - q v))) =
      if u ∈ A then ∑ v ∈ Aᶜ, b u v * p u * (1 - 2 * q v)
      else ∑ v ∈ A, b u v * (2 * q u - 1) * (1 - p v) + ∑ v ∈ Aᶜ, b u v * (q u - q v) := by
    intro u
    rw [← sum_sub_distrib]
    by_cases hu : u ∈ A
    · have : ∀ v, b u v * (if u ∈ A then p u else q u) * (1 - (if v ∈ A then p v else q v)) -
          b u v * (if u ∈ A then p u else 1 - q u) * (1 - (if v ∈ A then p v else 1 - q v)) =
          if v ∈ A then 0 else b u v * p u * (1 - 2 * q v) := by
        intro v; by_cases hv : v ∈ A <;> simp [hu, hv] <;> ring
      rw [sum_congr rfl fun v _ => this v, split, sum_const_zero, zero_add, if_pos hu]
    · have : ∀ v, b u v * (if u ∈ A then p u else q u) * (1 - (if v ∈ A then p v else q v)) -
          b u v * (if u ∈ A then p u else 1 - q u) * (1 - (if v ∈ A then p v else 1 - q v)) =
          if v ∈ A then b u v * (2 * q u - 1) * (1 - p v) else b u v * (q u - q v) := by
        intro v; by_cases hv : v ∈ A <;> simp [hu, hv] <;> ring
      rw [sum_congr rfl fun v _ => this v, split, if_neg hu]
  rw [sum_congr rfl fun u _ => key u, split, sum_add_distrib]
  have z : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * (q u - q v) = 0 := by
    have e1 : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * (q u - q v) =
        ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * q u - ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * q v := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun u _ => by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
    have e2 : ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * q v = ∑ u ∈ Aᶜ, ∑ v ∈ Aᶜ, b u v * q u := by
      rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hb]
    rw [e1, e2, sub_self]
  have w : ∑ u ∈ Aᶜ, ∑ v ∈ A, b u v * (2 * q u - 1) * (1 - p v) =
      ∑ u ∈ A, ∑ v ∈ Aᶜ, b u v * (2 * q v - 1) * (1 - p u) := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hb]
  rw [z, add_zero, w, ← sum_add_distrib]
  have hr : ∑ v ∈ Aᶜ, (1 - 2 * q v) * ∑ u ∈ A, b u v * (2 * p u - 1) =
      ∑ u ∈ A, ∑ v ∈ Aᶜ, (1 - 2 * q v) * (b u v * (2 * p u - 1)) := by
    simp_rw [mul_sum]; rw [sum_comm]
  rw [hr]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

open Classical in
lemma disc_ge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    |(OMA.S_mo_115457.cutEdges G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2| ≤
      OMA.S_mo_115457.cutDisc G := by
  unfold OMA.S_mo_115457.cutDisc
  exact Finset.le_sup' (fun S : Finset (Fin n) =>
    |(OMA.S_mo_115457.cutEdges G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2|) (mem_univ S)

open Classical in
lemma main_bound (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (Aᶜ.card : ℝ) * (9 / 32 * Real.sqrt A.card) / 2 ≤ OMA.S_mo_115457.cutDisc G := by
  set κ := 9 / 32 * Real.sqrt A.card
  let c : Fin n → Fin n → ℝ := fun v u => bb G u v
  have per : ∀ v, 2 ^ A.card * κ ≤ ∑ P ∈ A.powerset, |T A (c v) P| := fun v =>
    abs_sum_bound A (c v) (fun u => bb_sq G u v)
  have tot : ∑ P ∈ A.powerset, ((Aᶜ.card : ℝ) * κ) ≤
      ∑ P ∈ A.powerset, ∑ v ∈ Aᶜ, |T A (c v) P| := by
    rw [sum_comm, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    calc (2 : ℝ) ^ A.card * ((Aᶜ.card : ℝ) * κ) = ∑ v ∈ Aᶜ, 2 ^ A.card * κ := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun v _ => per v
  obtain ⟨P, hP, hPb⟩ := exists_le_of_sum_le (powerset_nonempty A) tot
  rw [mem_powerset] at hP
  set Q := Aᶜ.filter (fun v => T A (c v) P < 0) with hQdef
  have hd := diff A (bb G) (bb_symm G) (ind P) (ind Q)
  have e1 : ∀ u, (if u ∈ A then ind P u else ind Q u) = ind (P ∪ Q) u := by
    intro u
    by_cases hu : u ∈ A
    · have : u ∉ Q := fun h => (mem_compl.mp (mem_filter.mp h).1) hu
      simp [ind, hu, this]
    · have : u ∉ P := fun h => hu (hP h)
      simp [ind, hu, this]
  have e2 : ∀ u, (if u ∈ A then ind P u else 1 - ind Q u) = ind (P ∪ (Aᶜ \ Q)) u := by
    intro u
    by_cases hu : u ∈ A
    · simp [ind, hu]
    · have : u ∉ P := fun h => hu (hP h)
      by_cases hq : u ∈ Q <;> simp [ind, hu, this, hq]
  simp only [e1, e2] at hd
  rw [← D_eq, ← D_eq] at hd
  have e3 : ∑ v ∈ Aᶜ, (1 - 2 * ind Q v) * ∑ u ∈ A, bb G u v * (2 * ind P u - 1) =
      ∑ v ∈ Aᶜ, |T A (c v) P| := by
    refine sum_congr rfl fun v hv => ?_
    have hT : ∑ u ∈ A, bb G u v * (2 * ind P u - 1) = T A (c v) P := by
      unfold T
      exact sum_congr rfl fun u _ => by simp only [c, ind]; split_ifs <;> ring
    rw [hT]
    by_cases hneg : T A (c v) P < 0
    · have : v ∈ Q := mem_filter.mpr ⟨hv, hneg⟩
      simp only [ind, if_pos this, abs_of_neg hneg]; ring
    · have : v ∉ Q := fun h => hneg (mem_filter.mp h).2
      simp only [ind, if_neg this, abs_of_nonneg (not_lt.mp hneg)]; ring
  rw [e3] at hd
  have d1 := abs_le.mp (disc_ge G (P ∪ Q))
  have d2 := abs_le.mp (disc_ge G (P ∪ (Aᶜ \ Q)))
  linarith [d1.1, d1.2, d2.1, d2.2]

end OMA.P_mo_115457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115457.main) := by
  rintro ⟨N, hN, G, hG⟩
  obtain ⟨K, hK⟩ := hG (9 / 512) (by norm_num)
  have hk := hK (max K 2) (le_max_left _ _)
  have hNk : 2 ≤ N (max K 2) := le_trans (le_max_right K 2) (hN.id_le _)
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (N (max K 2))))) (n := N (max K 2) / 2) (by simp [Nat.div_le_self])
  have hb := OMA.P_mo_115457.main_bound (G (max K 2)) A
  have hAc : (Aᶜ.card : ℝ) = (N (max K 2) : ℝ) - ((N (max K 2) / 2 : ℕ) : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, hA, Nat.cast_sub (Nat.div_le_self _ _)]
  rw [hAc, hA] at hb
  have hx : (2 : ℝ) ≤ (N (max K 2) : ℝ) := by exact_mod_cast hNk
  have hh1 : 2 * ((N (max K 2) / 2 : ℕ) : ℝ) ≤ (N (max K 2) : ℝ) := by
    have : 2 * (N (max K 2) / 2) ≤ N (max K 2) := Nat.mul_div_le (N (max K 2)) 2
    exact_mod_cast this
  have hh2 : (N (max K 2) : ℝ) ≤ 2 * ((N (max K 2) / 2 : ℕ) : ℝ) + 1 := by
    have : N (max K 2) ≤ 2 * (N (max K 2) / 2) + 1 := by omega
    exact_mod_cast this
  set x : ℝ := (N (max K 2) : ℝ)
  set h : ℝ := ((N (max K 2) / 2 : ℕ) : ℝ)
  have hs4 : Real.sqrt (x / 4) = Real.sqrt x / 2 := by
    rw [Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt x / 2 ≤ Real.sqrt h := by
    rw [← hs4]; exact Real.sqrt_le_sqrt (by linarith)
  have hpow : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow] at hk
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hprod : (x / 2) * (Real.sqrt x / 2) ≤ (x - h) * Real.sqrt h :=
    mul_le_mul (by linarith) hsq (by positivity) (by linarith)
  nlinarith [mul_pos (by linarith : (0:ℝ) < x) hsx]
