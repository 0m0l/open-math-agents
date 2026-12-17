import FormalConjectures.ErdosProblems.«345»
import Mathlib.Algebra.Group.ForwardDiff

open Filter Finset Function
open scoped Topology BigOperators

namespace OMA.E345

private lemma even_prog (k d W : ℕ) (lo hi : Finset ℕ) (hlo : lo ⊆ range W) (hhi : hi ⊆ range W)
    (hdiff : ∀ b, (∑ i ∈ hi, (2 * (b + i + 1)) ^ k) = (∑ i ∈ lo, (2 * (b + i + 1)) ^ k) + d) :
    ∀ T b, ∃ S, ∀ j ≤ T, ∃ s : Finset ℕ,
      (∀ x ∈ s, Even x ∧ 2 * (b + 1) ≤ x ∧ x < 2 * (b + T * W + 1)) ∧ ∑ x ∈ s, x ^ k = S + d * j := by
  intro T; induction T with
  | zero => exact fun b => ⟨0, fun j hj => ⟨∅, by simp, by simp [show j = 0 by omega]⟩⟩
  | succ T ih =>
    intro b
    obtain ⟨B, hB⟩ := ih (b + W)
    let e i := 2 * (b + i + 1)
    have he : Injective e := fun _ _ h => by dsimp [e] at h; omega
    have comb (t : Finset ℕ) (ht : t ⊆ range W) j (hj : j ≤ T) :
        ∃ s : Finset ℕ, (∀ x ∈ s, Even x ∧ 2 * (b + 1) ≤ x ∧ x < 2 * (b + (T + 1) * W + 1)) ∧
          ∑ x ∈ s, x ^ k = (∑ i ∈ t, e i ^ k) + (B + d * j) := by
      obtain ⟨u, hu, hus⟩ := hB j hj
      have hf x (hx : x ∈ t.image e) : Even x ∧ 2 * (b + 1) ≤ x ∧ x < 2 * (b + W + 1) := by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; have := mem_range.1 (ht hi)
        exact ⟨⟨b + i + 1, by dsimp [e]; omega⟩, by dsimp [e]; omega, by dsimp [e]; omega⟩
      have hd : Disjoint (t.image e) u := disjoint_left.2 fun x hx hxu => (not_lt_of_ge (hu x hxu).2.1) (hf x hx).2.2
      refine ⟨t.image e ∪ u, fun x hx => ?_, by rw [sum_union hd, sum_image he.injOn, hus]⟩
      rw [show (T + 1) * W = T * W + W by ring]
      rcases mem_union.1 hx with h | h
      · obtain ⟨e1, l, u1⟩ := hf x h; exact ⟨e1, l, by omega⟩
      · obtain ⟨e1, l, u1⟩ := hu x h; exact ⟨e1, by omega, by omega⟩
    refine ⟨(∑ i ∈ lo, e i ^ k) + B, fun j hj => ?_⟩
    cases j with
    | zero => simpa using comb lo hlo 0 (Nat.zero_le _)
    | succ j =>
      obtain ⟨s, hs, hsum⟩ := comb hi hhi j (by omega)
      exact ⟨s, hs, by rw [hsum, show (∑ i ∈ hi, e i ^ k) = (∑ i ∈ lo, e i ^ k) + d from hdiff b]; ring⟩

private lemma iter_diff (f : ℤ → ℤ) (k : ℕ) (c : ℤ) (hf : ∀ x, (fwdDiff (1 : ℤ))^[k + 1] f x = c) (m : ℕ) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[k] (fun y => f (y + m) - f y) x = m * c := by
  let g := (fwdDiff (1 : ℤ))^[k] f
  have hg y : g (y + 1) - g y = c := by simpa only [g, iterate_succ_apply', fwdDiff] using hf y
  have h1 : (fwdDiff (1 : ℤ))^[k] (fun y => f (y + m) - f y) x =
      (fwdDiff (1 : ℤ))^[k] (fun y => f (y + m)) x - (fwdDiff (1 : ℤ))^[k] f x := by
    change (fwdDiff (1 : ℤ))^[k] ((fun y => f (y + m)) - f) x = _
    simpa only [fwdDiff_aux.coe_fwdDiffₗ_pow, Pi.sub_apply] using
      congrFun (map_sub (fwdDiff_aux.fwdDiffₗ ℤ ℤ (1 : ℤ) ^ k) (fun y : ℤ => f (y + m)) f) x
  rw [h1, fwdDiff_iter_comp_add]; clear h1
  change g (x + m) - g x = m * c
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [← add_assoc]; linear_combination hg (x + m) + ih

private lemma signed_off (k : ℕ) :
    ∃ W F : ℕ, ∃ lo hi : Finset ℕ, 0 < W ∧ 0 < F ∧ lo ⊆ range W ∧ hi ⊆ range W ∧
      ∀ (f : ℤ → ℤ) (c : ℤ), (∀ x, (fwdDiff (1 : ℤ))^[k] f x = c) →
        ∀ x : ℤ, (∑ i ∈ hi, f (x + i)) - (∑ i ∈ lo, f (x + i)) = F * c := by
  induction k with
  | zero => exact ⟨1, 1, ∅, {0}, by decide, by decide, empty_subset _, by decide, fun _ _ hf x => by simpa using hf x⟩
  | succ k ih =>
    obtain ⟨W, F, lo, hi, hW, hF, hlo, hhi, hprev⟩ := ih
    let sh := addLeftEmbedding W
    have hsh (s : Finset ℕ) (hs : s ⊆ range W) : s.map sh ⊆ range (W + W) := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj; exact mem_range.2 (Nat.add_lt_add_left (mem_range.1 (hs hi)) W)
    have hsub (s : Finset ℕ) (hs : s ⊆ range W) : s ⊆ range (W + W) := hs.trans (range_mono (Nat.le_add_right W W))
    have hdj (s t : Finset ℕ) (ht : t ⊆ range W) : Disjoint (s.map sh) t := disjoint_left.2 fun j hj hJ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj; have : W + i < W := mem_range.1 (ht hJ); omega
    refine ⟨W + W, F * W, lo.map sh ∪ hi, hi.map sh ∪ lo, by omega, Nat.mul_pos hF hW,
      union_subset (hsh _ hlo) (hsub _ hhi), union_subset (hsh _ hhi) (hsub _ hlo), fun f c hf x => ?_⟩
    have h := hprev (fun y => f (y + W) - f y) (W * c) (iter_diff f k c hf W) x
    simp only [sum_sub_distrib] at h
    rw [sum_union (hdj _ _ hlo), sum_union (hdj _ _ hhi), sum_map, sum_map]
    have ha (i : ℕ) : x + ((W + i : ℕ) : ℤ) = x + i + W := by push_cast; ring
    simp only [sh, addLeftEmbedding_apply, ha, Nat.cast_mul]; linear_combination h

private lemma seed_int (k d u : ℕ) (hd : 0 < d) (he : Even d) (hu : d * d + 1 < u)
    (hprog : ∀ T, ∃ S, ∀ j ≤ T, ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x ∧ Even x) ∧ ∑ x ∈ s, x ^ k = S + d * j) (W : ℕ) :
    ∃ L, ∀ n ∈ Icc L (L + W), ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x ∧ (Even x ∨ x < u)) ∧ ∑ x ∈ s, x ^ k = n := by
  let e : ℕ ↪ ℕ := ⟨fun i => 1 + d * i, fun _ _ h => Nat.mul_left_cancel hd (Nat.add_left_cancel h)⟩
  let bsum r := ∑ i ∈ range r, e i ^ k
  let B := bsum d
  obtain ⟨S, hS⟩ := hprog (B + W)
  refine ⟨S + B, fun n hn => ?_⟩
  obtain ⟨hnl, hnu⟩ := mem_Icc.1 hn
  let r := (n - S) % d; have hr : r < d := Nat.mod_lt _ hd
  have hvl : bsum r ≤ B := sum_le_sum_of_subset (range_mono hr.le)
  have hmod : bsum r ≡ r [MOD d] := by
    have : bsum r ≡ ∑ _ ∈ range r, 1 [MOD d] := Nat.ModEq.sum fun i _ => by
      change (1 + d * i) ^ k ≡ 1 [MOD d]
      simpa only [one_pow] using (show 1 + d * i ≡ 1 [MOD d] by simpa only [Nat.add_comm] using Nat.ModEq.modulus_mul_add (m := d) (a := i) (b := 1)).pow k
    simpa using this
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : bsum r ≤ n - S)).1 (hmod.trans (Nat.mod_modEq (n - S) d))
  have hjd : j ≤ d * j := by simpa using Nat.mul_le_mul_right j (show 1 ≤ d from hd)
  obtain ⟨s, hs, hsum⟩ := hS j (by omega)
  let t := (range r).map e
  have ht x (hx : x ∈ t) : 0 < x ∧ Odd x ∧ x < u := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
    have := Nat.mul_le_mul_left d ((mem_range.1 hi).le.trans hr.le)
    change 0 < 1 + d * i ∧ Odd (1 + d * i) ∧ 1 + d * i < u
    exact ⟨by omega, (he.mul_right i).one_add, by omega⟩
  have hdj : Disjoint s t := disjoint_left.2 fun x hx hxt => (Nat.not_even_iff_odd.2 (ht x hxt).2.1) (hs x hx).2
  refine ⟨s ∪ t, fun x hx => (mem_union.1 hx).elim (fun h => ⟨(hs x h).1, Or.inl (hs x h).2⟩) (fun h => ⟨(ht x h).1, Or.inr (ht x h).2.2⟩), ?_⟩
  rw [sum_union hdj, hsum, sum_map]; dsimp [bsum] at hj; omega

end OMA.E345

open OMA.E345 in
theorem OMA.solution : type_of% @Erdos345.kthPowers_isAddComplete := fun k hk => by
  classical
  obtain ⟨W, F, lo, hi, hW, hF, hlo, hhi, hso⟩ := signed_off k
  let d := 2 ^ k * (F * k.factorial)
  have hd : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos hF (Nat.factorial_pos _))
  have he : Even d := by obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp only [d, pow_succ', mul_assoc]; exact even_two_mul _
  have hdiff b : (∑ i ∈ hi, (2 * (b + i + 1)) ^ k) = (∑ i ∈ lo, (2 * (b + i + 1)) ^ k) + d := by
    have hI := sub_eq_iff_eq_add.1 (hso (fun z : ℤ => z ^ k) k.factorial (congrFun fwdDiff_iter_eq_factorial) ((b : ℤ) + 1))
    have hN : (∑ i ∈ hi, (b + i + 1) ^ k) = (∑ i ∈ lo, (b + i + 1) ^ k) + F * k.factorial := by
      exact_mod_cast (by simpa only [add_right_comm (b : ℤ) 1, add_comm ((F : ℤ) * k.factorial)] using hI :
        (∑ i ∈ hi, ((b : ℤ) + i + 1) ^ k) = (∑ i ∈ lo, ((b : ℤ) + i + 1) ^ k) + (F : ℤ) * k.factorial)
    simp only [mul_pow, ← mul_sum, d, ← mul_add, hN]
  have hprog T : ∃ S, ∀ j ≤ T, ∃ s : Finset ℕ, (∀ x ∈ s, 0 < x ∧ Even x) ∧ ∑ x ∈ s, x ^ k = S + d * j := by
    obtain ⟨S, hS⟩ := even_prog k d W lo hi hlo hhi hdiff T 0
    exact ⟨S, fun j hj => by obtain ⟨s, hs, hsum⟩ := hS j hj; exact ⟨s, fun x hx => ⟨by have := (hs x hx).2.1; omega, (hs x hx).1⟩, hsum⟩⟩
  have hlim : Tendsto (fun j : ℕ => (1 + 2 * (j : ℝ)⁻¹) ^ k) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, one_pow] using ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul 2).const_add 1).pow k
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 2 (by norm_num))
  let u := 2 * max (N + 1) (d * d + 1) + 1
  have huG j (hj : u ≤ j) : (j + 2) ^ k ≤ 2 * j ^ k := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by dsimp [u] at hj; omega)
    have hle : ((j : ℝ) + 2) ^ k ≤ 2 * (j : ℝ) ^ k := by
      rw [show (j : ℝ) + 2 = (1 + 2 * (j : ℝ)⁻¹) * j by field_simp, mul_pow]
      exact mul_le_mul_of_nonneg_right (hN j (by have := le_max_left (N + 1) (d * d + 1); dsimp [u] at hj; omega)).le (by positivity)
    exact_mod_cast hle
  obtain ⟨L, hL⟩ := seed_int k d u hd he (by have := le_max_right (N + 1) (d * d + 1); dsimp [u]; omega) hprog (u ^ k)
  let wd t := u ^ k + ∑ j ∈ range t, (u + 2 * j) ^ k
  have hSt t : (u + 2 * t) ^ k ≤ wd t ∧ t ≤ wd t ∧ ∀ n ∈ Icc L (L + wd t), ∃ s : Finset ℕ,
      (∀ x ∈ s, 0 < x ∧ (Even x ∨ x < u + 2 * t)) ∧ ∑ j ∈ s, j ^ k = n := by
    induction t with
    | zero => exact ⟨by simp [wd], Nat.zero_le _, by simpa [wd] using hL⟩
    | succ t ih =>
      obtain ⟨hP, hC, hR⟩ := ih
      have ws : wd (t + 1) = wd t + (u + 2 * t) ^ k := by simp only [wd, sum_range_succ, Nat.add_assoc]
      have hfp : 0 < u + 2 * t := by dsimp [u]; omega
      have hpp : 0 < (u + 2 * t) ^ k := pow_pos hfp _
      refine ⟨by rw [show u + 2 * (t + 1) = (u + 2 * t) + 2 by omega, ws]; exact (huG _ (by omega)).trans (by omega),
        by rw [ws]; omega, fun n hn => ?_⟩
      obtain ⟨hnl, hnu⟩ := mem_Icc.1 hn; rw [ws] at hnu
      by_cases ho : n ≤ L + wd t
      · obtain ⟨s, hs, hsum⟩ := hR n (mem_Icc.2 ⟨hnl, ho⟩)
        exact ⟨s, fun x hx => ⟨(hs x hx).1, (hs x hx).2.imp_right (by omega)⟩, hsum⟩
      · obtain ⟨s, hs, hsum⟩ := hR (n - (u + 2 * t) ^ k) (mem_Icc.2 ⟨by omega, by omega⟩)
        have hfr : u + 2 * t ∉ s := fun h => by
          rcases (hs _ h).2 with ⟨a, ha⟩ | hlt
          · dsimp [u] at ha; omega
          · omega
        refine ⟨insert (u + 2 * t) s, fun x hx => (mem_insert.1 hx).elim (fun h => h ▸ ⟨hfp, Or.inr (by omega)⟩)
          (fun h => ⟨(hs x h).1, (hs x h).2.imp_right (by omega)⟩), by rw [sum_insert hfr, hsum]; omega⟩
  refine eventually_atTop.2 ⟨L, fun n hn => ?_⟩
  obtain ⟨s, hs, hsum⟩ := (hSt n).2.2 n (mem_Icc.2 ⟨hn, by have := (hSt n).2.1; omega⟩)
  exact ⟨s.image (· ^ k), fun x hx => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact ⟨j, (hs j hj).1, rfl⟩,
    by rw [sum_image (Nat.pow_left_injective hk.ne').injOn]; exact hsum.symm⟩
