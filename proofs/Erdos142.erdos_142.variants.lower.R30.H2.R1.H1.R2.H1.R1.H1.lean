import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H1_R1

-- Credit: @NathanNT
open Finset Filter Real

-- A union of q collections, each of at most (q-a)^r bad tuples, cannot
-- exhaust the q^r choices when the expected number of hits exceeds log q.
private lemma below_all_tuples {q a r : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (h : log q * (q : ℝ) < r * (a : ℝ)) :
    q * (q - a) ^ r < q ^ r := by
  have hp : (0 : ℝ) < q := by positivity
  have hu : ((q : ℝ) - a) / q ≤ exp (-(a : ℝ) / q) := by
    rw [sub_div, div_self hp.ne', sub_eq_add_neg, add_comm, ← neg_div]
    exact Real.add_one_le_exp _
  have hn : 0 ≤ ((q : ℝ) - a) / q :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) hp.le
  have ht : (q : ℝ) * (((q : ℝ) - a) / q) ^ r < 1 := by
    calc
      _ ≤ (q : ℝ) * exp (-(a : ℝ) / q) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu r) hp.le
      _ = exp (log q + (r : ℝ) * (-(a : ℝ) / q)) := by
        rw [Real.exp_add, Real.exp_log hp, Real.exp_nat_mul]
      _ < 1 := by
        apply Real.exp_lt_one_iff.mpr
        have := (lt_div_iff₀ hp).mpr h
        rw [neg_div, mul_neg, ← mul_div_assoc]
        linarith
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at ht
  have hcast : ((q * (q - a) ^ r : ℕ) : ℝ) < (↑(q ^ r : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha] using ht
  exact_mod_cast hcast

-- For a fixed x the shifts hitting A are y-x mod q for y in A.
private theorem cyclic_cover {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (A : Finset ℕ) (hA : A ⊆ range q)
    (h : log q * (q : ℝ) < r * (A.card : ℝ)) :
    ∃ t : Fin r → ℕ, ∃ c : ℕ → Fin r, ∀ x < q, (x + t (c x)) % q ∈ A := by
  let D := range q
  let f := fun x y : ℕ => (y + q - x) % q
  let hit := fun x => A.image (f x)
  let bad := fun x => Fintype.piFinset fun _ : Fin r => D \ hit x
  let allT := Fintype.piFinset fun _ : Fin r => D
  have recover (x) (hx : x < q) (y) (hy : y ∈ A) : (x + f x y) % q = y := by
    unfold f
    rw [Nat.add_mod_mod, show x + (y + q - x) = y + q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (mem_range.mp (hA hy))]
  have cost (x) (hx : x ∈ D) : (bad x).card = (q - A.card) ^ r := by
    have sub : hit x ⊆ D := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ hq)
    have inj : Set.InjOn (f x) (↑A : Set ℕ) := by
      intro y hy z hz he
      rw [← recover x (mem_range.mp hx) y hy, ← recover x (mem_range.mp hx) z hz, he]
    have hc : (hit x).card = A.card := card_image_of_injOn inj
    simp only [bad, Fintype.card_piFinset, card_sdiff_of_subset sub, hc, prod_const,
      card_univ, Fintype.card_fin, show D.card = q from card_range q]
  have lt : (D.biUnion bad).card < allT.card := by
    calc
      _ ≤ ∑ x ∈ D, (bad x).card := card_biUnion_le
      _ = q * (q - A.card) ^ r := by rw [sum_congr rfl cost]; simp [D]
      _ < q ^ r := below_all_tuples hq (by simpa using card_le_card hA) h
      _ = _ := by simp [allT,D]
  obtain ⟨t,htt,hgood⟩ := exists_mem_notMem_of_card_lt_card lt
  have select (x : ℕ) : ∃ i : Fin r, x < q → (x + t i) % q ∈ A := by
    by_cases hx : x < q
    · by_contra hn
      apply hgood
      refine mem_biUnion.mpr ⟨x,mem_range.mpr hx,Fintype.mem_piFinset.mpr ?_⟩
      intro i
      refine mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp htt i,?_⟩
      intro hi
      obtain ⟨y,hy,he⟩ := mem_image.mp hi
      apply hn
      exact ⟨i,fun _ => by rw [← he,recover x hx y hy]; exact hy⟩
    · exact ⟨⟨0,hr⟩,fun h => (hx h).elim⟩
  choose c hc using select
  exact ⟨t,c,hc⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2_H1_R1.H1 := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 10), eventually_gt_atTop 0] with N hL hN
  intro A hA hsize
  let L := log (N : ℝ)
  let r := ⌈9 * L ^ 5⌉₊
  let q := 4 * N + 1
  change 10 ≤ L at hL
  have hL0 : 0 < L := by linarith
  have hr : 9 * L ^ 5 ≤ (r : ℝ) := Nat.le_ceil _
  have hr0 : 0 < r := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hr)
  have hq : 0 < q := by unfold q; omega
  refine ⟨r,?_,cyclic_cover hq hr0 A hA ?_⟩
  · have he : (r : ℝ) < 9 * L ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
    change (r : ℝ) ≤ 10 * L ^ 5
    linarith [one_le_pow₀ (by linarith : 1 ≤ L) (n := 5)]
  · have hq' : (q : ℝ) ≤ 5 * N := by exact_mod_cast (show q ≤ 5 * N by unfold q; omega)
    have hl := Real.log_le_log (by positivity) hq'
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have hl' : log (q : ℝ) ≤ 3 * L / 2 := by
      change log (q : ℝ) ≤ log 5 + L at hl
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 5)]
    change (N : ℝ) ≤ L ^ 4 * A.card at hsize
    calc
      _ ≤ (3 * L / 2) * (5 * N) := mul_le_mul hl' hq' (by positivity) (by positivity)
      _ < 9 * L * N := by nlinarith [show 0 < L * (N : ℝ) by positivity]
      _ ≤ 9 * L * (L ^ 4 * A.card) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = 9 * L ^ 5 * A.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
