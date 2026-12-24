import FormalConjectures.ErdosProblems.«636»

section
open Finset SimpleGraph Real Filter
open scoped Classical

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @Erdos636.erdos_636.variants.best_possible := ⟨10, by norm_num, 40, by
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Nat.log 2 n; set k := 2 * L + 6 with hk'
  set ρ : ℝ := √(n : ℝ); have hsq : ρ ^ 2 = n := sq_sqrt (by positivity)
  have hρ : 2 ≤ ρ := by nlinarith only [hsq, hn', sqrt_nonneg n]
  set τ : ℝ := ρ⁻¹; have hτ0 : 0 < τ := by positivity
  have hτ : τ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hρ
  have hτρ : τ * ρ = 1 := inv_mul_cancel₀ (by positivity)
  let P (S : Finset (Fin n)) := S.sym2.filter (¬·.IsDiag)
  have hP S : #(P S) = (#S).choose 2 := by rw [← Sym2.card_image_offDiag, ← Sym2.filter_image_mk_not_isDiag, ← sym2_eq_image]
  let σ (f : Sym2 (Fin n) → Bool) (e : Sym2 (Fin n)) : ℝ := if f e then 1 else -1
  let c (h b : Bool) : ℝ := (if h then 1 else τ) * (if b then 1 else -1)
  let w (S : Finset (Fin n)) (h : Bool) : ℝ := if h then (if #S = k then ((2 : ℝ) ^ k.choose 2)⁻¹ else 0) else (exp (2 * n))⁻¹
  let g (f : Sym2 (Fin n) → Bool) (i : Finset (Fin n) × Bool × Bool) : ℝ := w i.1 i.2.1 * ∏ e ∈ P i.1, (1 + c i.2.1 i.2.2 * σ f e)
  let F f : ℝ := ∑ i, g f i
  have hf0 f h b e : 0 ≤ 1 + c h b * σ f e := by simp only [c, σ]; split_ifs <;> linarith
  have hw S h : 0 ≤ w S h := by simp only [w]; split_ifs <;> positivity
  have key (Q : Finset (Sym2 (Fin n))) (a : ℝ) : ∑ f : Sym2 (Fin n) → Bool, ∏ e ∈ Q, (1 + a * σ f e) = 2 ^ Fintype.card (Sym2 (Fin n)) :=
    (by rw [Fintype.prod_sum]; simp [prod_ite_mem, σ] : _ = ∏ e, ∑ b : Bool, (if e ∈ Q then 1 + a * (if b then 1 else -1) else (1 : ℝ))).trans <|
      (prod_congr rfl fun _ _ => (by simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; split_ifs <;> ring : _ = (2 : ℝ))).trans (by simp)
  have hn0 : 8 * n.choose k ≤ 2 ^ k.choose 2 :=
    (Nat.mul_le_mul (le_refl 8) ((Nat.choose_le_pow n k).trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le k))).trans <|
      (show 2 ^ 3 * (2 ^ (L + 1)) ^ k = 2 ^ ((L + 1) * k + 3) by ring) ▸ Nat.pow_le_pow_right two_pos (by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, show k - 1 = 2 * L + 5 by omega, hk']; nlinarith)
  have he : (2 : ℝ) ^ (n + 2) ≤ exp (2 * n) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2 : ℝ) ≤ exp 1) _).trans (by rw [← exp_nat_mul, mul_one]; exact exp_le_exp.2 (by push_cast; linarith))
  have hW : ∑ i : Finset (Fin n) × Bool × Bool, w i.1 i.2.1 < 1 := by
    have h1 : (n.choose k : ℝ) * ((2 : ℝ) ^ k.choose 2)⁻¹ ≤ 1 / 8 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; have := (by exact_mod_cast hn0 : (8 : ℝ) * n.choose k ≤ 2 ^ k.choose 2); linarith
    have h2 : (2 : ℝ) ^ n * (exp (2 * n))⁻¹ ≤ 1 / 4 := by rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; rw [pow_add] at he; linarith
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w]; simp [sum_add_distrib, sum_ite]; linarith
  obtain ⟨f, -, hf⟩ := exists_lt_of_sum_lt (s := univ) (f := F) (g := fun _ => (1 : ℝ)) (by
    simp only [F, g]; rw [sum_comm]; simp only [← mul_sum, key, ← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast; exact mul_lt_of_lt_one_left (by positivity) hW)
  have ht S h b : w S h * ∏ e ∈ P S, (1 + c h b * σ f e) < 1 :=
    (single_le_sum (f := g f) (fun i _ => mul_nonneg (hw _ _) (prod_nonneg fun e _ => hf0 f _ _ e)) (mem_univ (S, h, b))).trans_lt hf
  have he' (y : ℝ) (hy : y ^ 2 = τ ^ 2) (hy' : -1 / 2 ≤ y) : exp (y - 2 * τ ^ 2) ≤ 1 + y := by
    have h1 : 0 < 1 + y := by linarith
    rw [← hy, ← le_log_iff_exp_le h1]; have := one_sub_inv_le_log_of_pos h1
    have : (1 + y)⁻¹ ≤ 1 - y + 2 * y ^ 2 := (inv_le_iff_one_le_mul₀' h1).2 (by nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 + 2 * y)])
    linarith
  have hd S b : c false b * ∑ e ∈ P S, σ f e < 4 * n := by
    have hm : (#(P S) : ℝ) ≤ n ^ 2 := by rw [hP]; exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left ((card_le_univ S).trans (by simp)) 2)
    have hl : exp (c false b * ∑ e ∈ P S, σ f e - 2 * τ ^ 2 * #(P S)) ≤ ∏ e ∈ P S, (1 + c false b * σ f e) := by
      rw [show c false b * ∑ e ∈ P S, σ f e - 2 * τ ^ 2 * #(P S) = ∑ e ∈ P S, (c false b * σ f e - 2 * τ ^ 2) by rw [sum_sub_distrib, mul_sum, sum_const, nsmul_eq_mul]; ring, exp_sum]
      exact prod_le_prod (fun _ _ => (exp_pos _).le) fun e _ => by simp only [c, σ, Bool.false_eq_true, ite_false]; split_ifs <;> exact he' _ (by ring) (by linarith)
    have := (mul_le_mul_of_nonneg_left hl (hw S false)).trans_lt (ht S false b)
    simp only [w, Bool.false_eq_true, ite_false] at this; rw [inv_mul_lt_iff₀ (exp_pos _), mul_one, exp_lt_exp] at this
    have : τ ^ 2 * #(P S) ≤ n := by
      have : τ ^ 2 * n = 1 := by rw [← hsq, ← mul_pow, hτρ, one_pow]
      nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg τ), congrArg (· * (n : ℝ)) this]
    linarith
  let G : SimpleGraph (Fin n) := fromEdgeSet {e | f e}
  have hcl (H : SimpleGraph (Fin n)) (b : Bool) (hH : ∀ x y, H.Adj x y → σ f s(x, y) = c true b) : H.cliqueNum < k := by
    by_contra! hk; obtain ⟨U, hU⟩ := H.exists_isNClique_cliqueNum; obtain ⟨S, hSU, hS⟩ := exists_subset_card_eq (hU.card_eq ▸ hk)
    have := ht S true b
    rw [prod_congr rfl (g := fun _ => 2) fun e he => by
      induction e using Sym2.ind with | h x y =>
        simp only [P, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
        rw [hH x y (hU.isClique (hSU he.1.1) (hSU he.1.2) he.2)]; cases b <;> norm_num [c]] at this
    simp [w, hS, hP] at this
  have hk : (k : ℝ) ≤ 10 * log n := by
    have h1 : 1 ≤ log n := (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_d9])
    have h2 := log_le_log (by positivity) (show ((2 ^ L : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    push_cast at h2; rw [log_pow] at h2; simp only [k]; push_cast; nlinarith [log_two_gt_d9]
  refine ⟨G, (Nat.cast_lt.2 (hcl G true fun x y h => by simp_all [G, σ, c])).trans_le hk, ?_, ?_⟩
  · rw [← cliqueNum_compl]; refine (Nat.cast_lt.2 (hcl Gᶜ false fun x y h => ?_)).trans_le hk
    simp only [G, compl_adj, fromEdgeSet_adj, Set.mem_ofPred_eq] at h; simp [σ, c, show f s(x, y) = false by simpa [h.1] using h.2]
  rintro ⟨𝒮, hp, hz⟩
  let D := ⌈4 * n * ρ⌉₊
  let tag (s : Set (Fin n)) : ℕ × ℤ := (s.ncard, 2 * ((G.induce s).edgeSet.ncard : ℤ) - (s.ncard.choose 2 : ℕ))
  have hI s (_ : s ∈ 𝒮) : tag s ∈ ((range (n + 1) ×ˢ Icc (-(D : ℤ)) D : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
    obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin n), ↑S = s := ⟨s.toFinset, by simp⟩
    have hE : (G.induce (S : Set (Fin n))).edgeSet.ncard = #((P S).filter (f ·)) := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, ← card_filter_edgeFinset_toFinset_subset, filter_edgeFinset_toFinset_subset]
      congr 1; ext e; simp only [mem_inter, mem_edgeFinset, mem_filter, G, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, P]; tauto
    have hg : ∑ e ∈ P S, σ f e = 2 * #((P S).filter (f ·)) - #(P S) := by
      have := card_filter_add_card_filter_not (s := P S) (fun e => f e = true)
      simp only [σ, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]; rw [← this]; push_cast; ring
    have h1 := hd S true; have h2 := hd S false; simp only [c, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg] at h1 h2
    have hbd : |(2 * #((P S).filter (f ·)) - #(P S) : ℝ)| < 4 * n * ρ := by
      rw [← hg, abs_lt, show ∑ e ∈ P S, σ f e = τ * (∑ e ∈ P S, σ f e) * ρ by rw [mul_right_comm, hτρ, one_mul]]
      constructor <;> nlinarith [mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < ρ), mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < ρ)]
    refine mem_coe.2 (mem_product.2 ⟨mem_range.2 ?_, mem_Icc.2 (abs_le.1 ?_)⟩)
    · simp only [tag, Set.ncard_coe_finset]; exact Nat.lt_succ_of_le ((card_le_univ S).trans_eq (Fintype.card_fin n))
    · simp only [tag, Set.ncard_coe_finset, hE]; rw [← hP]; dsimp only [D]; exact_mod_cast (hbd.trans_le (Nat.le_ceil _)).le
  have hi : Set.InjOn tag 𝒮 := fun s hs t ht he => by
    by_contra hne; simp only [tag, Prod.mk.injEq] at he
    rcases hp hs ht hne with h | h
    · exact h he.1
    · rw [he.1] at he; omega
  have hc := Set.ncard_le_ncard_of_injOn tag hI hi (finite_toSet _)
  rw [Set.ncard_coe_finset, card_product, card_range, Int.card_Icc, show ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 by omega] at hc
  rw [rpow_div_two_eq_sqrt _ (by positivity), show (5 : ℝ) = (5 : ℕ) by norm_num, rpow_natCast] at hz
  nlinarith only [hz, (by exact_mod_cast hc : (𝒮.ncard : ℝ) ≤ (n + 1) * (2 * D + 1)), mul_le_mul (by linarith : (n : ℝ) + 1 ≤ 2 * n) (by nlinarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (n : ℝ) * ρ), hρ, hn'] : 2 * (D : ℝ) + 1 ≤ 9 * n * ρ) (by positivity) (by positivity),
    show (n : ℝ) ^ 2 * ρ = ρ ^ 5 by rw [← hsq]; ring, pow_pos (by linarith : (0 : ℝ) < ρ) 5]⟩

end
