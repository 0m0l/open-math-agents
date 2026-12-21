import FormalConjectures.ErdosProblems.«36»

open Finset Erdos36 Filter
open scoped BigOperators Topology

private def cell (b x : ℤ) : ℤ := (x - 1) / b
private def tri (t : ℤ) : ℤ := 512 - 4 * min (t % 512) (512 - t % 512)
private def wave (t : ℤ) : ℤ := if t % 512 < 256 then 1 else -1
private def cost1 (t : ℤ) := 5 * t ^ 2 + 3 * 512 * tri t
private def cost2 (t : ℤ) := 25 * t ^ 2
private def pen (f : ℤ → ℤ) (L q : ℤ) := max 0 (max (L - f q) (L - f (q + 1)))
private def win := Ico (-1025 : ℤ) 1025

private def pTot (f : ℤ → ℤ) : ℕ → ℤ | 0 => 0 | n + 1 => pTot f n + f ((n : ℤ) - 1025)

private lemma pTot_eq (f : ℤ → ℤ) (n : ℕ) : pTot f n = ∑ q ∈ Ico (-1025 : ℤ) ((n : ℤ) - 1025), f q := by
  induction n with
  | zero => simp [pTot]
  | succ n ih =>
    have hs : Ico (-1025 : ℤ) ((n.succ : ℤ) - 1025) = insert ((n : ℤ) - 1025) (Ico (-1025 : ℤ) ((n : ℤ) - 1025)) := by
      ext q; simp only [mem_Ico, mem_insert, Nat.cast_succ]; omega
    rw [hs, sum_insert (by simp), pTot, ih, add_comm]

private lemma c1_sum : 357 * (∑ q ∈ win, pen cost1 (8 * 512 ^ 2) q) ≤ (8000 - 5 * 685) * (512 : ℤ) ^ 3 := by
  change 357 * (∑ q ∈ Ico (-1025 : ℤ) ((2050 : ℕ) - 1025 : ℤ), _) ≤ _; rw [← pTot_eq]
  set_option maxRecDepth 12000 in decide +kernel

private lemma c2_sum : 357 * (∑ q ∈ win, pen cost2 (49 * 512 ^ 2) q) ≤ (49000 - 25 * 652) * (512 : ℤ) ^ 3 := by
  change 357 * (∑ q ∈ Ico (-1025 : ℤ) ((2050 : ℕ) - 1025 : ℤ), _) ≤ _; rw [← pTot_eq]
  set_option maxRecDepth 12000 in decide +kernel

private lemma sum_cells {b : ℤ} (hb : 0 < b) (F : ℤ → ℤ) :
    (∑ x ∈ Icc (1 : ℤ) (1024 * b), F (cell b x)) = b * ∑ j ∈ Ico (0 : ℤ) 1024, F j := by
  rw [← sum_fiberwise_of_maps_to' (s := Icc (1 : ℤ) (1024 * b)) (g := cell b) (t := Ico (0 : ℤ) 1024)
    (fun _ h => by
      unfold cell; rw [mem_Ico, Int.le_ediv_iff_mul_le hb, Int.ediv_lt_iff_lt_mul hb, zero_mul]
      rw [mem_Icc] at h; omega) F, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have fib : ((Icc (1 : ℤ) (1024 * b)).filter fun x => cell b x = j) = Ico (1 + j * b) (1 + (j + 1) * b) := by
    ext x; have hj' := mem_Ico.mp hj
    have := mul_nonneg hj'.1 hb.le; have := mul_le_mul_of_nonneg_right (show j + 1 ≤ 1024 by omega) hb.le
    rw [mem_filter, mem_Icc, mem_Ico]; unfold cell
    rw [show (x - 1) / b = j ↔ j ≤ (x - 1) / b ∧ (x - 1) / b < j + 1 by omega,
      Int.le_ediv_iff_mul_le hb, Int.ediv_lt_iff_lt_mul hb]; omega
  rw [fib, sum_const, Int.card_Ico, show 1 + (j + 1) * b - (1 + j * b) = b by ring, nsmul_eq_mul, Int.toNat_of_nonneg hb.le]

private lemma sum_per {F : ℤ → ℤ} (hF : ∀ t, F (t % 512) = F t) (v : ℤ) :
    (∑ r ∈ Ico (0 : ℤ) 512, F (r + v)) = ∑ r ∈ Ico (0 : ℤ) 512, F r :=
  sum_bij' (fun r _ => (r + v) % 512) (fun r _ => (r - v) % 512)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩)
    (fun r hr => by have := mem_Ico.mp hr; omega) (fun r hr => by have := mem_Ico.mp hr; omega)
    fun _ _ => (hF _).symm

private lemma corr_shift (u v : ℤ) : (∑ r ∈ Ico (0 : ℤ) 512, wave (r + u) * wave (r + v)) = tri (u - v) := by
  let j := (u - v) % 512; let F (t : ℤ) := wave (t + j) * wave t
  have hF (t : ℤ) : F (t % 512) = F t := by dsimp [F, wave]; rw [Int.emod_add_emod, Int.emod_emod]
  have hj : 0 ≤ j ∧ j < 512 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have si {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 512) :
      ∑ r ∈ Ico (0 : ℤ) 512, (if r ∈ Ico a b then (1 : ℤ) else 0) = b - a := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (Ico_subset_Ico ha hb)]
    simp only [sum_const, Int.card_Ico, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
  have spl (a b c d : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ 512) (h3 : 0 ≤ c) (h4 : c ≤ d) (h5 : d ≤ 512)
      (hf : ∀ r ∈ Ico (0 : ℤ) 512, wave (r + j) * wave r = 1 - 2 * (if r ∈ Ico a b then (1 : ℤ) else 0) - 2 * (if r ∈ Ico c d then 1 else 0)) :
      (∑ r ∈ Ico (0 : ℤ) 512, wave (r + j) * wave r) = 512 - 2 * (b - a) - 2 * (d - c) := by
    rw [sum_congr rfl hf, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, si h0 h1 h2, si h3 h4 h5]
    norm_num [Int.card_Ico]
  have hci : (∑ r ∈ Ico (0 : ℤ) 512, F r) = tri j := by
    unfold tri; rw [Int.emod_eq_of_lt hj.1 hj.2]
    refine if h : j ≤ 256 then
      (spl (256 - j) 256 (512 - j) 512 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_).trans (by omega)
    else (spl 0 (512 - j) 256 (768 - j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_).trans (by omega)
    all_goals
      intro r hr; have hr' := mem_Ico.mp hr
      have h1 : r % 512 = r := Int.emod_eq_of_lt hr'.1 hr'.2
      have h2 : (r + j) % 512 = if r + j < 512 then r + j else r + j - 512 := by
        split_ifs with hlt
        · exact Int.emod_eq_of_lt (by omega) hlt
        · omega
      simp only [wave, h1, h2, mem_Ico]; split_ifs <;> omega
  calc _ = ∑ r ∈ Ico (0 : ℤ) 512, F (r + v) := sum_congr rfl fun r _ => by
        dsimp [F, j, wave]; rw [Int.add_emod_emod, show r + v + (u - v) = r + u by omega]
    _ = ∑ r ∈ Ico (0 : ℤ) 512, F r := sum_per hF v
    _ = tri j := hci
    _ = _ := by simp [tri, j]

private lemma test_bd (A B : Finset ℤ) {b : ℤ} (hb : 0 < b) (C : ℕ) (hC : ∀ k, Overlap A B k ≤ C)
    (f : ℤ → ℤ) (L z : ℤ) (hout : ∀ q ∉ win, pen f L q = 0) :
    ((A.card : ℤ) * B.card) * L - b * C * (∑ q ∈ win, pen f L q) ≤ ∑ p ∈ A.product B, f (cell b p.1 - cell b p.2 - z) := by
  let S := A.product B; let bin (p : ℤ × ℤ) := (p.1 - p.2) / b - z; let U := S.image bin ∪ win; let w := pen f L
  have cbin (j : ℤ) : ((S.filter fun p => bin p = j).card : ℤ) ≤ b * C := by
    let T := Ico ((j + z) * b) ((j + z + 1) * b)
    have hm (p : ℤ × ℤ) (hp : p ∈ S.filter fun p => bin p = j) : p.1 - p.2 ∈ T := by
      have hp' : (p.1 - p.2) / b - z = j := (mem_filter.mp hp).2
      exact mem_Ico.mpr ⟨(Int.le_ediv_iff_mul_le hb).mp (by omega), (Int.ediv_lt_iff_lt_mul hb).mp (by omega)⟩
    have he : (S.filter fun p => bin p = j).card ≤ T.card * C := by
      rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 - p.2) (t := T) hm]
      calc _ ≤ ∑ _ ∈ T, C := sum_le_sum fun k _ => (card_le_card fun p hp => by
            obtain ⟨hp, hk⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hk⟩).trans (hC k)
        _ = _ := by simp
    have ht : (T.card : ℤ) = b := by dsimp [T]; rw [Int.card_Ico, show (j + z + 1) * b - (j + z) * b = b by ring, Int.toNat_of_nonneg hb.le]
    rw [← ht]; exact_mod_cast he
  have hup : (∑ p ∈ S, w (bin p)) ≤ b * C * ∑ q ∈ win, w q := by
    rw [(sum_fiberwise_of_maps_to' (s := S) (g := bin) (t := U) (fun p hp => mem_union_left _ (mem_image_of_mem _ hp)) w).symm]
    calc _ ≤ ∑ j ∈ U, b * C * w j := sum_le_sum fun j _ => by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (cbin j) (le_max_left _ _)
      _ = ∑ j ∈ win, b * C * w j := (sum_subset subset_union_right fun j _ hn => by rw [show w j = 0 from hout _ hn, mul_zero]).symm
      _ = _ := (mul_sum ..).symm
  have hdiff : ∑ p ∈ S, (L - f (cell b p.1 - cell b p.2 - z)) ≤ ∑ p ∈ S, w (bin p) := sum_le_sum fun p _ => by
    have hd : cell b p.1 - cell b p.2 = (p.1 - p.2) / b ∨ cell b p.1 - cell b p.2 = (p.1 - p.2) / b + 1 := by
      unfold cell
      have := Int.emod_add_mul_ediv (p.1 - 1) b; have := Int.emod_add_mul_ediv (p.2 - 1) b
      have := Int.emod_nonneg (p.1 - 1) hb.ne'; have := Int.emod_nonneg (p.2 - 1) hb.ne'
      have := Int.emod_lt_of_pos (p.1 - 1) hb; have := Int.emod_lt_of_pos (p.2 - 1) hb
      have hxy : p.1 - p.2 = ((p.1 - 1) % b - (p.2 - 1) % b) + b * ((p.1 - 1) / b - (p.2 - 1) / b) := by rw [mul_sub]; omega
      rw [hxy, Int.add_mul_ediv_left _ _ hb.ne']
      have := (Int.le_ediv_iff_mul_le hb).mpr (by simp; omega : -1 * b ≤ (p.1 - 1) % b - (p.2 - 1) % b)
      have := (Int.ediv_lt_iff_lt_mul hb).mpr (by simp; omega : (p.1 - 1) % b - (p.2 - 1) % b < 1 * b)
      omega
    rcases hd with h | h
    · rw [h]; exact (le_max_left ..).trans (le_max_right ..)
    · rw [show cell b p.1 - cell b p.2 - z = bin p + 1 by dsimp [bin]; omega]; exact (le_max_right ..).trans (le_max_right ..)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, show (S.card : ℤ) = (A.card : ℤ) * B.card by simp [S, Finset.product_eq_sprod]] at hdiff
  change _ ≤ ∑ p ∈ S, _; linarith

private lemma prod_mom (A B : Finset ℤ) (u : ℤ → ℤ) (z : ℤ) :
    (∑ p ∈ A.product B, (u p.1 - u p.2 - z) ^ 2) =
      B.card * (∑ a ∈ A, (u a) ^ 2) + A.card * (∑ b ∈ B, (u b) ^ 2) - 2 * (∑ a ∈ A, u a) * (∑ b ∈ B, u b) -
        2 * z * (B.card * (∑ a ∈ A, u a) - A.card * (∑ b ∈ B, u b)) + (A.card : ℤ) * B.card * z ^ 2 := by
  have sep (f g : ℤ → ℤ) : (∑ p ∈ A.product B, f p.1 * g p.2) = (∑ a ∈ A, f a) * ∑ b ∈ B, g b := by
    rw [Finset.product_eq_sprod, sum_product, sum_mul_sum]
  calc _ = ∑ p ∈ A.product B, ((u p.1) ^ 2 * 1 + 1 * (u p.2) ^ 2 - 2 * (u p.1 * u p.2) - (2 * z) * (u p.1 * 1 - 1 * u p.2) + z ^ 2) :=
        sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum (A.product B) (fun p => u p.1 * u p.2) 2,
          ← mul_sum (A.product B) (fun p => u p.1 * 1 - 1 * u p.2) (2 * z), sum_sub_distrib,
          sep (fun a => (u a) ^ 2) (fun _ => 1), sep (fun _ => 1) (fun a => (u a) ^ 2), sep u u, sep u (fun _ => 1), sep (fun _ => 1) u, sum_const]
        simp only [sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul, Finset.product_eq_sprod]; ring

private lemma min_blocks (A B : Finset ℤ) {b : ℤ} (hb : 0 < b) (hd : Disjoint A B) (hu : A ∪ B = Icc 1 (1024 * b))
    (ha : (A.card : ℤ) = 512 * b) (hc : (B.card : ℤ) = 512 * b) (C : ℕ) (hC : ∀ k, Overlap A B k ≤ C) :
    357 * (512 * b) < 1000 * (C : ℤ) := by
  by_contra! hcontra
  let n := 512 * b; have hn : 0 < n := by dsimp [n]; omega
  let u := cell b
  have tot (f : ℤ → ℤ) : (∑ a ∈ A, f (u a)) + (∑ a ∈ B, f (u a)) = b * ∑ i ∈ Ico (0 : ℤ) 1024, f i := by
    rw [← sum_union hd, hu]; exact sum_cells hb f
  have hs : (∑ a ∈ A, u a) + (∑ a ∈ B, u a) = 523776 * b := by
    have := tot fun j => j; rw [show (∑ j ∈ Ico (0 : ℤ) 1024, j) = 523776 by decide +kernel, mul_comm] at this; exact this
  have hsq : (∑ a ∈ A, (u a) ^ 2) + (∑ a ∈ B, (u a) ^ 2) = 357389824 * b := by
    have := tot (· ^ 2); rw [show (∑ j ∈ Ico (0 : ℤ) 1024, j ^ 2) = 357389824 by decide +kernel, mul_comm] at this; exact this
  let v := (∑ a ∈ A, u a) - (∑ a ∈ B, u a); let z := v / n
  have hz : 3 * (∑ p ∈ A.product B, (u p.1 - u p.2) ^ 2) + 3 * (∑ p ∈ A.product B, (u p.1 - u p.2 - z) ^ 2) ≤ (4 * 512 ^ 2 + 3) * n ^ 2 := by
    have hv : 0 ≤ v - z * n ∧ v - z * n < n := by
      rw [show v - z * n = v % n by dsimp [z]; rw [Int.emod_def]; ring]
      exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
    have hrem : (v - z * n) ^ 2 ≤ n ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ n - (v - z * n) by omega) (show 0 ≤ n + (v - z * n) by omega)]
    have h0 := prod_mom A B u 0
    simp only [sub_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h0
    rw [h0, prod_mom A B u z, ha, hc]
    have hsum := congrArg (· ^ 2) hs; have hsq' := congrArg (n * ·) hsq
    dsimp [v, n] at hrem hsq' ⊢; nlinarith only [hsum, hsq', hrem]
  have pout (q : ℤ) (hq : q ∉ win) : pen cost1 (8 * 512 ^ 2) q = 0 ∧ pen cost2 (49 * 512 ^ 2) q = 0 := by
    change q ∉ Ico (-1025 : ℤ) 1025 at hq; rw [mem_Ico] at hq
    have htri (t : ℤ) : -512 ≤ tri t := by
      have := Int.emod_nonneg t (by decide : (512 : ℤ) ≠ 0); have := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 512); unfold tri; omega
    have hsq' (t : ℤ) (ht : t ≤ -1024 ∨ 1024 ≤ t) : 1024 ^ 2 ≤ t ^ 2 := by
      rcases ht with ht | ht <;> [nlinarith [sq_nonneg (t + 1024)]; nlinarith [sq_nonneg (t - 1024)]]
    have := hsq' q (by omega); have := hsq' (q + 1) (by omega); have := htri q; have := htri (q + 1)
    simp only [pen, cost1, cost2, max_eq_left_iff, max_le_iff]; constructor <;> constructor <;> nlinarith
  have f1 := test_bd A B hb C hC cost1 (8 * 512 ^ 2) 0 fun j h => (pout j h).1
  have f2 := test_bd A B hb C hC cost2 (49 * 512 ^ 2) z fun j h => (pout j h).2
  have ht : (∑ p ∈ A.product B, tri (u p.1 - u p.2)) ≤ 0 := by
    let ph (r x : ℤ) := wave (r + u x)
    have wz (s : ℤ) : ∑ j ∈ Ico (0 : ℤ) 1024, wave (s + j) = 0 := by
      have half : (∑ j ∈ Ico (0 : ℤ) 512, wave (j + s)) = 0 := by
        rw [sum_per (F := wave) fun t => by simp [wave]]
        change (∑ r ∈ Ico (0 : ℤ) 512, if r % 512 < 256 then (1 : ℤ) else -1) = 0; decide +kernel
      rw [← Ico_union_Ico_eq_Ico (by norm_num) (by norm_num : (512 : ℤ) ≤ 1024), sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
      have h2 : (∑ j ∈ Ico (512 : ℤ) 1024, wave (s + j)) = ∑ j ∈ Ico (0 : ℤ) 512, wave (j + s) := by
        rw [show (512 : ℤ) = 0 + 512 by norm_num, show (1024 : ℤ) = 512 + 512 by norm_num, ← sum_Ico_add']
        exact sum_congr rfl fun j _ => by simp [wave, show s + (j + 512) = j + s + 512 by ring]
      rw [h2, half]; simpa [add_comm] using half
    calc _ = ∑ p ∈ A.product B, ∑ r ∈ Ico (0 : ℤ) 512, ph r p.1 * ph r p.2 := sum_congr rfl fun _ _ => (corr_shift _ _).symm
      _ = ∑ r ∈ Ico (0 : ℤ) 512, ∑ p ∈ A.product B, ph r p.1 * ph r p.2 := sum_comm
      _ ≤ 0 := sum_nonpos fun r _ => by
          simp only [Finset.product_eq_sprod, sum_product]; rw [← sum_mul_sum]
          have zs : (∑ x ∈ A, ph r x) + (∑ x ∈ B, ph r x) = 0 := by
            rw [← sum_union hd, hu]; change (∑ x ∈ Icc 1 (1024 * b), (fun j => wave (r + j)) (cell b x)) = 0
            rw [sum_cells hb (fun j => wave (r + j)), wz, mul_zero]
          nlinarith [sq_nonneg (∑ x ∈ A, ph r x), congrArg ((∑ x ∈ A, ph r x) * ·) zs]
  have hf1 : ((512 * b) * (512 * b)) * (8 * 512 ^ 2) - b * C * (∑ q ∈ win, pen cost1 (8 * 512 ^ 2) q) ≤
      5 * (∑ p ∈ A.product B, (cell b p.1 - cell b p.2) ^ 2) + 3 * 512 * (∑ p ∈ A.product B, tri (cell b p.1 - cell b p.2)) := by
    rw [ha, hc] at f1; refine f1.trans_eq ?_; simp only [sub_zero, cost1, sum_add_distrib, mul_sum]
  have hf2 : ((512 * b) * (512 * b)) * (49 * 512 ^ 2) - b * C * (∑ q ∈ win, pen cost2 (49 * 512 ^ 2) q) ≤
      25 * (∑ p ∈ A.product B, (cell b p.1 - cell b p.2 - z) ^ 2) := by
    rw [ha, hc] at f2; refine f2.trans_eq ?_; simp only [cost2, mul_sum]
  have scl (s : ℤ) (hs0 : 0 ≤ s) (K : ℤ) (h : 357 * s ≤ K * 512 ^ 3) : 1000 * (b * (C : ℤ) * s) ≤ K * 512 ^ 2 * (512 * b) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcontra (mul_nonneg hb.le hs0),
      mul_le_mul_of_nonneg_right h (mul_nonneg (by decide : (0 : ℤ) ≤ 512) (sq_nonneg b))]
  have hb1 := scl (∑ q ∈ win, pen cost1 (8 * 512 ^ 2) q) (sum_nonneg fun _ _ => le_max_left _ _) (8000 - 5 * 685) c1_sum
  have hb2 := scl (∑ q ∈ win, pen cost2 (49 * 512 ^ 2) q) (sum_nonneg fun _ _ => le_max_left _ _) (49000 - 25 * 652) c2_sum
  change (∑ p ∈ A.product B, tri (cell b p.1 - cell b p.2)) ≤ 0 at ht
  change 3 * (∑ p ∈ A.product B, (cell b p.1 - cell b p.2) ^ 2) + 3 * (∑ p ∈ A.product B, (cell b p.1 - cell b p.2 - z) ^ 2) ≤ (4 * 512 ^ 2 + 3) * (512 * b) ^ 2 at hz
  nlinarith only [hb1, hb2, hf1, hf2, ht, hz, sq_pos_of_pos hb]

private def blocks (b : ℤ) (A : Finset ℤ) : Finset ℤ := (A.product (Ico 0 b)).image fun p => 1 + b * (p.1 - 1) + p.2

private lemma mem_blk {b z : ℤ} (hb : 0 < b) {A : Finset ℤ} : z ∈ blocks b A ↔ (z - 1) / b + 1 ∈ A := by
  constructor
  · intro hz; obtain ⟨⟨x, r⟩, hp, rfl⟩ := mem_image.mp hz; obtain ⟨hx, hr⟩ := mem_product.mp hp; obtain ⟨hr1, hr2⟩ := mem_Ico.mp hr
    rwa [show 1 + b * (x - 1) + r - 1 = r + b * (x - 1) by omega, Int.add_mul_ediv_left _ _ hb.ne',
      Int.ediv_eq_zero_of_lt hr1 hr2, zero_add, sub_add_cancel]
  · intro hz; refine mem_image.mpr ⟨((z - 1) / b + 1, (z - 1) % b),
      mem_product.mpr ⟨hz, mem_Ico.mpr ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩⟩, ?_⟩
    have := Int.emod_add_mul_ediv (z - 1) b; dsimp; rw [add_sub_cancel_right]; omega

private lemma ex_min (m : ℕ) : ∃ A B : Finset ℤ, Disjoint A B ∧ A ∪ B = Icc 1 (2 * m : ℤ) ∧ A.card = B.card ∧ MaxOverlap A B = M m := by
  let T : Set ℕ := {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ) (_ : Disjoint A B) (_ : A ∪ B = Icc 1 (2 * m : ℤ)) (_ : A.card = B.card)}
  have hT : T.Nonempty := ⟨_, Icc 1 (m : ℤ), Ioc (m : ℤ) (2 * m : ℤ),
    disjoint_left.2 fun z h1 h2 => by simp at h1 h2; omega,
    by ext z; simp only [mem_union, mem_Icc, mem_Ioc]; omega,
    by rw [Int.card_Icc, Int.card_Ioc]; congr 1; omega, rfl⟩
  obtain ⟨A, B, hd, hu, hc, he⟩ := (show M m ∈ T from csInf_mem hT)
  exact ⟨A, B, hd, hu, hc, he⟩

theorem OMA.solution : type_of% @Erdos36.minimum_overlap.variants.lower.haugland_1996 := by
  have qle (n : ℕ) : MinOverlapQuotient n ≤ 1 := by
    obtain ⟨A, B, hd, hu, he, hm⟩ := ex_min n
    have hA : A.card = n := by have := card_union_of_disjoint hd; rw [hu, Int.card_Icc] at this; omega
    have hx : M n ≤ n := by
      rw [← hm, ← hA]
      exact ciSup_le fun k => card_le_card_of_injOn Prod.fst (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
        fun _ hp _ hq h => Prod.ext h (by have := (mem_filter.mp hp).2; have := (mem_filter.mp hq).2; omega)
    by_cases h : n = 0
    · simp [MinOverlapQuotient, h]
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr (by simpa using (show (M n : ℝ) ≤ n by exact_mod_cast hx))
  have flow {n : ℕ} (hn : 0 < n) : (357 / 1000 : ℝ) ≤ MinOverlapQuotient n := by
    obtain ⟨A, B, hd, hu, he, hm⟩ := ex_min n
    have hAB : A.card = n ∧ B.card = n := by have := card_union_of_disjoint hd; rw [hu, Int.card_Icc] at this; omega
    have hb : (0 : ℤ) < 512 := by decide
    have cblk (X : Finset ℤ) : (blocks 512 X).card = X.card * 512 := by
      have hInj : Set.InjOn (fun p : ℤ × ℤ => 1 + 512 * (p.1 - 1) + p.2) (↑(X.product (Ico (0 : ℤ) 512)) : Set (ℤ × ℤ)) := fun p hp q hq h => by
        obtain ⟨hp1, hp2⟩ := mem_Ico.mp (mem_product.mp (mem_coe.mp hp)).2
        obtain ⟨hq1, hq2⟩ := mem_Ico.mp (mem_product.mp (mem_coe.mp hq)).2
        dsimp at h; exact Prod.ext (by omega) (by omega)
      rw [blocks, card_image_of_injOn hInj, Finset.product_eq_sprod, card_product, Int.card_Ico]; rfl
    have hdisj : Disjoint (blocks 512 A) (blocks 512 B) := disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp hd ((mem_blk hb).mp h1) ((mem_blk hb).mp h2)
    have hunion : blocks 512 A ∪ blocks 512 B = Icc 1 (1024 * n : ℤ) := by
      ext z; rw [mem_union, mem_blk hb, mem_blk hb, ← mem_union, hu, mem_Icc, mem_Icc,
        show (1 ≤ (z - 1) / 512 + 1 ∧ (z - 1) / 512 + 1 ≤ 2 * n) ↔ (0 ≤ (z - 1) / 512 ∧ (z - 1) / 512 < 2 * n) by omega,
        Int.le_ediv_iff_mul_le hb, Int.ediv_lt_iff_lt_mul hb, zero_mul]; omega
    have hov (k : ℤ) : Overlap (blocks 512 A) (blocks 512 B) k ≤ M n * 512 := by
      let ps := ((blocks 512 A).product (blocks 512 B)).filter fun p => p.1 - p.2 = k
      change ps.card ≤ M n * 512
      rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => (p.1 - 1) % 512) (t := Ico 0 512)
        fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩]
      calc _ ≤ ∑ _ ∈ Ico (0 : ℤ) 512, M n := sum_le_sum fun r _ => by
            let d := -((r - k) / 512)
            have hC : (ps.filter fun p => (p.1 - 1) % 512 = r).card ≤ Overlap A B d :=
              card_le_card_of_injOn (fun p : ℤ × ℤ => ((p.1 - 1) / 512 + 1, (p.2 - 1) / 512 + 1))
                (fun p hp => by
                  obtain ⟨hp', hr⟩ := mem_filter.mp (mem_coe.mp hp); obtain ⟨hmem, hk⟩ := mem_filter.mp hp'; obtain ⟨ha', hc'⟩ := mem_product.mp hmem
                  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_blk hb).mp ha', (mem_blk hb).mp hc'⟩, ?_⟩
                  have := Int.emod_add_mul_ediv (p.1 - 1) 512
                  change (p.1 - 1) % 512 = r at hr
                  have hR : p.2 - 1 = (r - k) + 512 * ((p.1 - 1) / 512) := by omega
                  change (p.1 - 1) / 512 + 1 - ((p.2 - 1) / 512 + 1) = d
                  rw [hR, Int.add_mul_ediv_left _ _ hb.ne']; dsimp [d]; omega)
                (fun p hp q hq hpq => by
                  obtain ⟨hp', hrp⟩ := mem_filter.mp (mem_coe.mp hp); obtain ⟨hq', hrq⟩ := mem_filter.mp (mem_coe.mp hq)
                  have := (mem_filter.mp hp').2; have := (mem_filter.mp hq').2
                  have hD : (p.1 - 1) / 512 = (q.1 - 1) / 512 := by have := congrArg Prod.fst hpq; dsimp at this; omega
                  have hpE := Int.emod_add_mul_ediv (p.1 - 1) 512; have hqE := Int.emod_add_mul_ediv (q.1 - 1) 512
                  change (p.1 - 1) % 512 = r at hrp; change (q.1 - 1) % 512 = r at hrq; rw [hD] at hpE
                  exact Prod.ext (by omega) (by omega))
            exact hC.trans (hm ▸ le_ciSup ⟨(A.product B).card, fun _ ⟨_, h⟩ => h ▸ card_filter_le _ _⟩ d)
        _ = M n * 512 := by simp [Int.card_Ico, Nat.mul_comm]
    have h' := min_blocks (blocks 512 A) (blocks 512 B) (by exact_mod_cast hn) hdisj hunion
      (by rw [cblk, hAB.1]; push_cast; ring) (by rw [cblk, hAB.2]; push_cast; ring) (M n * 512) hov
    push_cast at h'
    exact (le_div_iff₀ (by exact_mod_cast hn)).mpr (by
      have hr : (357 : ℝ) * n ≤ 1000 * M n := by exact_mod_cast (by omega : (357 : ℤ) * n ≤ 1000 * M n)
      linarith)
  have h : (357 / 1000 : ℝ) ≤ Filter.atTop.liminf MinOverlapQuotient :=
    le_liminf_of_le (isCoboundedUnder_ge_of_le _ qle) ((eventually_gt_atTop (0 : ℕ)).mono fun _ hn => flow hn)
  refine lt_of_lt_of_le ?_ h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_lt' (by norm_num : 0 < (357 / 1000 : ℝ))).mpr (by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : ((4 : ℝ) - (357 / 1000) ^ 2) ^ 2 < 15)])
