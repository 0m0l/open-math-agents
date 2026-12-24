import FormalConjectures.ErdosProblems.«162»

section
open Finset Filter Erdos162 Real
open scoped Topology Classical

private def mono {n : ℕ} (c : Sym2 (Fin n) → Bool) (b : Bool) (H : Finset (Fin n)) :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = b

private lemma ramsey {n : ℕ} (c : Sym2 (Fin n) → Bool) (a b : ℕ) (V : Finset (Fin n)) (hsize : 2 ^ (a + b) ≤ #V) :
    (∃ H ⊆ V, #H = a ∧ mono c false H) ∨ (∃ H ⊆ V, #H = b ∧ mono c true H) := by
  have ext : ∀ {b v H}, mono c b H → (∀ y ∈ H, c s(v, y) = b) → mono c b (insert v H) := fun hm h x hx y hy hne => by
    rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
    · exact (hne rfl).elim
    · exact h _ hy'
    · rw [Sym2.eq_swap]; exact h _ hx'
    · exact hm _ hx' _ hy' hne
  match a, b with
  | 0, _ => exact .inl ⟨∅, empty_subset _, rfl, by simp [mono]⟩
  | _, 0 => exact .inr ⟨∅, empty_subset _, rfl, by simp [mono]⟩
  | a + 1, b + 1 =>
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (by positivity) hsize)
    let W := V.erase v; let P := W.filter (c s(v, ·) = false); let Q := W.filter (¬ c s(v, ·) = false)
    have hsum : #P + #Q = #V - 1 := by rw [← card_erase_of_mem hv]; exact card_filter_add_card_filter_not _
    have hpow : 2 ^ ((a + 1) + (b + 1)) = 2 * 2 ^ (a + b + 1) := by rw [show (a + 1) + (b + 1) = (a + b + 1) + 1 by omega, pow_succ, mul_comm]
    have hP : P ⊆ V := (filter_subset _ _).trans (erase_subset _ _)
    have hQ : Q ⊆ V := (filter_subset _ _).trans (erase_subset _ _)
    by_cases hh : 2 ^ (a + b + 1) ≤ #P
    · rcases ramsey c a (b + 1) P (by simpa [Nat.add_assoc] using hh) with ⟨H, hH, hc, hm⟩ | ⟨H, hH, hc, hm⟩
      · have hvH : v ∉ H := fun h => notMem_erase _ _ (mem_filter.1 (hH h)).1
        exact .inl ⟨insert v H, insert_subset hv (hH.trans hP), by simp [hvH, hc], ext hm fun y hy => (mem_filter.1 (hH hy)).2⟩
      · exact .inr ⟨H, hH.trans hP, hc, hm⟩
    · rcases ramsey c (a + 1) b Q (by rw [hpow] at hsize; simpa [Nat.add_right_comm] using (by omega : 2 ^ (a + b + 1) ≤ #Q)) with ⟨H, hH, hc, hm⟩ | ⟨H, hH, hc, hm⟩
      · exact .inl ⟨H, hH.trans hQ, hc, hm⟩
      · have hvH : v ∉ H := fun h => notMem_erase _ _ (mem_filter.1 (hH h)).1
        exact .inr ⟨insert v H, insert_subset hv (hH.trans hQ), by simp [hvH, hc], ext hm fun y hy => Bool.eq_true_of_not_eq_false (mem_filter.1 (hH hy)).2⟩
termination_by a + b

private lemma lower (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (hn : 0 < n) : log n / log 4 < F n α := by
  let k := F n α
  obtain ⟨c, hc⟩ := Nat.sInf_mem (⟨n + 1, fun _ => true, isBalancedAbove_succ n α _⟩ : {j : ℕ | ∃ c, IsBalancedAbove n α c j}.Nonempty)
  have hlt : n < 4 ^ k := by
    by_contra! hp
    have h2 : 2 ^ (k + k) = 4 ^ k := by rw [← two_mul, pow_mul]; norm_num
    have absM (H : Finset (Fin n)) (b : Bool) (hH : #H = k) (hm : mono c b H) : False := by
      have hz : colourEdgeCount c H (!b) = 0 := by
        rw [colourEdgeCount, card_eq_zero, filter_eq_empty_iff]
        intro e; induction e using Sym2.inductionOn with | _ x y =>
          intro he hd; obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.1 he; have := hm x hx y hy (by simpa using hd.1); cases b <;> simp_all
      have hpos := hc H hH.ge (!b); rw [hz, Nat.cast_zero] at hpos; exact (not_lt_of_ge (mul_nonneg hα (Nat.cast_nonneg _))) hpos
    rcases ramsey c k k univ (by simpa [h2] using hp) with ⟨H, _, hs, h⟩ | ⟨H, _, hs, h⟩
    · exact absM H false hs h
    · exact absM H true hs h
  have hl := log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hlt : (n : ℝ) < 4 ^ k)
  rw [log_pow] at hl; exact (div_lt_iff₀ (log_pos (by norm_num))).2 hl

private def edges {n : ℕ} (H : Finset (Fin n)) := H.sym2.filter (¬ ·.IsDiag)

private lemma edge_card {n : ℕ} (H : Finset (Fin n)) : #(edges H) = (#H).choose 2 := by
  rw [edges, sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]

private def cost {V : Type*} [DecidableEq V] (E X : Finset V) (u v : ℝ) : ℝ := u ^ #(E ∩ X) * v ^ #(E \ X)

private lemma mean_cost {V : Type*} [DecidableEq V] [Fintype V] (E : Finset V) (u v : ℝ) :
    (∑ X ∈ (univ : Finset V).powerset, cost E X u v) = 2 ^ Fintype.card V * ((u + v) / 2) ^ #E := by
  let f (e : V) := if e ∈ E then u else 1; let g (e : V) := if e ∈ E then v else 1
  have hprod (X : Finset V) (a : ℝ) : (∏ e ∈ X, if e ∈ E then a else 1) = a ^ #(E ∩ X) := by rw [prod_ite, filter_mem_eq_inter, inter_comm]; simp
  calc _ = ∑ X ∈ (univ : Finset V).powerset, (∏ e ∈ X, f e) * ∏ e ∈ univ \ X, g e :=
        sum_congr rfl fun X _ => by rw [show (∏ e ∈ X, f e) = _ from hprod X u, show (∏ e ∈ univ \ X, g e) = _ from hprod _ v, show E ∩ (univ \ X) = E \ X by ext; simp]; rfl
    _ = ∏ e : V, (f e + g e) := (prod_add f g univ).symm
    _ = ∏ e : V, (if e ∈ E then u + v else 2) := prod_congr rfl fun e _ => by by_cases h : e ∈ E <;> norm_num [f, g, h]
    _ = _ := by
      rw [prod_ite]; have hh : (univ.filter (· ∉ E)) = univ \ E := by ext; simp
      simp only [filter_mem_eq_inter, univ_inter, prod_const, hh, card_sdiff_of_subset (subset_univ E), card_univ, div_pow]
      rw [show (2 : ℝ) ^ Fintype.card V = 2 ^ (Fintype.card V - #E) * 2 ^ #E by rw [← pow_add, Nat.sub_add_cancel E.card_le_univ]]; field_simp

private lemma select {n k : ℕ} (a t : ℝ) (ht : 0 < t)
    (hh : 2 * (∑ H ∈ ((univ : Finset (Fin n)).powerset.filter (k ≤ #·)), ((exp ((a - 1) * t) + exp (a * t)) / 2) ^ (#H).choose 2) < 1) : F n a ≤ k := by
  let u := exp ((a - 1) * t); let v := exp (a * t)
  let A := (univ : Finset (Sym2 (Fin n))).powerset; let S := (univ : Finset (Fin n)).powerset.filter (k ≤ #·)
  let C : ℝ := 2 ^ Fintype.card (Sym2 (Fin n)); let P (H : Finset (Fin n)) (X : Finset (Sym2 (Fin n))) := cost (edges H) X u v + cost (edges H) X v u
  have hmean H : (∑ X ∈ A, P H X) = C * (2 * ((u + v) / 2) ^ (#H).choose 2) := by
    dsimp only [P, A, C]; rw [sum_add_distrib, mean_cost, mean_cost, edge_card, add_comm v u]; ring
  have hm : (∑ X ∈ A, ∑ H ∈ S, P H X) < ∑ _ ∈ A, (1 : ℝ) := by
    rw [sum_comm, sum_congr rfl fun H _ => hmean H, ← mul_sum, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one, show (#A : ℝ) = C by simp [A, C]]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh (by dsimp [C]; positivity)
  obtain ⟨X, _, hX⟩ := exists_lt_of_sum_lt hm
  refine Nat.sInf_le ⟨fun e => decide (e ∈ X), fun H hH b => ?_⟩
  have hHX : P H X < 1 := lt_of_le_of_lt (single_le_sum (f := fun H => P H X) (fun _ _ => by dsimp [P, cost, u, v]; positivity) (mem_filter.2 ⟨mem_powerset.2 (subset_univ H), hH⟩)) hX
  let E := edges H
  have he : ((#H).choose 2 : ℝ) = (#(E ∩ X) : ℝ) + #(E \ X) := by exact_mod_cast ((card_inter_add_card_sdiff E X).trans (edge_card H)).symm
  have hexp (i j : ℕ) (h : (i : ℝ) ≤ a * (i + j)) : 1 ≤ u ^ i * v ^ j := by
    dsimp [u, v]; rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, one_le_exp_iff]; nlinarith [mul_nonneg ht.le (sub_nonneg.2 h)]
  have htrue : colourEdgeCount (fun e => decide (e ∈ X)) H true = #(E ∩ X) := congrArg card (ext fun e => by simp [E, edges, and_assoc])
  have hfalse : colourEdgeCount (fun e => decide (e ∈ X)) H false = #(E \ X) := congrArg card (ext fun e => by simp [E, edges, and_assoc])
  cases b
  · rw [hfalse, he]; by_contra! h
    have := hexp #(E \ X) #(E ∩ X) (by linarith); dsimp [P, cost] at hHX
    linarith [show 0 ≤ u ^ #(E ∩ X) * v ^ #(E \ X) by dsimp [u, v]; positivity, mul_comm (u ^ #(E \ X)) (v ^ #(E ∩ X))]
  · rw [htrue, he]; by_contra! h
    have := hexp #(E ∩ X) #(E \ X) h; dsimp [P, cost] at hHX
    linarith [show 0 ≤ v ^ #(E ∩ X) * u ^ #(E \ X) by dsimp [u, v]; positivity]

theorem OMA.solution : type_of% @Erdos162.erdos_162.variants.bounds := fun a ha ha' => by
  obtain ⟨t, ht, hr'⟩ : ∃ t : ℝ, 0 < t ∧ (exp ((a - 1) * t) + exp (a * t)) / 2 < 1 := by
    let f (x : ℝ) := (exp ((a - 1) * x) + exp (a * x)) / 2
    have hd : HasDerivAt f (a - 1 / 2) 0 := by
      rw [show a - 1 / 2 = (exp ((a - 1) * id 0) * ((a - 1) * 1) + exp (a * id 0) * (a * 1)) / 2 by norm_num; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul (a - 1)).exp).add (((hasDerivAt_id (0 : ℝ)).const_mul a).exp)).div_const 2
    obtain ⟨t, ht, h⟩ := (Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      (hd.tendsto_slope_zero_right.eventually_lt_const (by linarith : a - 1 / 2 < 0))).exists
    simp only [zero_add, show f 0 = 1 by norm_num [f], smul_eq_mul] at h
    exact ⟨t, ht, sub_neg.1 (neg_of_mul_neg_right h (inv_pos.2 ht).le)⟩
  let r := (exp ((a - 1) * t) + exp (a * t)) / 2; have hr : 0 < r := by dsimp [r]; positivity
  let D := -log r; have hD : 0 < D := neg_pos.2 (log_neg hr hr')
  let c := (log 4)⁻¹; have hc : 0 < c := inv_pos.2 (log_pos (by norm_num))
  refine ⟨c, c + 4 / D + 3, hc, by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hD], ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 < log n := (lt_log_iff_exp_lt (by positivity)).2 <| (exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hn4
  refine ⟨by simpa [c, div_eq_inv_mul] using lower n a ha (by omega), ?_⟩
  let q := 4 * log n / D + 1; have hq : 0 < q := by dsimp [q]; positivity
  let k := ⌈q⌉₊; have hle : q ≤ k := Nat.le_ceil _; have hk : 0 < k := by exact_mod_cast lt_of_lt_of_le hq hle
  have hcut h (hh : k ≤ h) : r ^ h.choose 2 ≤ (1 / (4 * (n : ℝ))) ^ h := by
    have hln := log_le_log (by norm_num : (0 : ℝ) < 4) hn4
    have he : 4 * log n ≤ ((h : ℝ) - 1) * D := (div_le_iff₀ hD).1 (by linarith [hle.trans (by exact_mod_cast hh : (k : ℝ) ≤ h)])
    refine (log_le_log_iff (pow_pos hr _) (pow_pos (by positivity) _)).1 ?_
    rw [log_pow, log_pow, Nat.cast_choose_two, one_div, log_inv, log_mul (by norm_num) (by positivity)]
    dsimp [D] at he; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sub_nonneg.2 he), mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sub_nonneg.2 hln)]
  have htot : 2 * (∑ H ∈ ((univ : Finset (Fin n)).powerset.filter (k ≤ #·)), r ^ (#H).choose 2) < 1 := by
    let x : ℝ := 1 / (4 * (n : ℝ)); let S := (univ : Finset (Fin n)).powerset
    have hs : S.filter (k ≤ #·) ⊆ S.erase ∅ := fun H hH => mem_erase.2 ⟨by rintro rfl; have := (mem_filter.1 hH).2; simp at this; omega, (mem_filter.1 hH).1⟩
    have ha : (∑ H ∈ S.filter (k ≤ #·), r ^ (#H).choose 2) ≤ ∑ H ∈ S.erase ∅, x ^ #H :=
      (sum_le_sum fun H hH => hcut _ (mem_filter.1 hH).2).trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)
    have hm := sum_erase_add S (fun H : Finset (Fin n) => x ^ #H) (empty_mem_powerset _)
    rw [show (∑ H ∈ S, x ^ #H) = (x + 1) ^ n by simpa [S] using sum_pow_mul_eq_add_pow x (1 : ℝ) (univ : Finset (Fin n))] at hm
    simp only [card_empty, pow_zero] at hm
    have hpow : (x + 1) ^ n ≤ exp (1 / 4) := (pow_le_pow_left₀ (by dsimp [x]; positivity) (add_one_le_exp x) _).trans_eq (by rw [← exp_nat_mul]; congr 1; dsimp [x]; field_simp)
    have h2 := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
    change 2 * (∑ H ∈ S.filter (k ≤ #·), r ^ (#H).choose 2) < 1; linarith
  have hFn : (F n a : ℝ) ≤ k := by exact_mod_cast select a t ht htot
  have hup : (k : ℝ) < (4 / D) * log n + 1 + 1 := by have := Nat.ceil_lt_add_one hq.le; dsimp [q] at this; linarith [show 4 * log n / D = (4 / D) * log n by ring]
  nlinarith [mul_pos hc (lt_trans (by norm_num : (0 : ℝ) < 1) hl)]

end
