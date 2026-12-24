import FormalConjectures.ErdosProblems.«1182»

namespace OMA.E1182
open Finset
open scoped Classical

def w {V : Type*} [Fintype V] (p : ℝ) (S : Finset (Sym2 V)) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card (Sym2 V) - S.card)

def tE {N : ℕ} (t : Fin N × Fin N × Fin N) : Finset (Sym2 (Fin N)) :=
  {s(t.1, t.2.1), s(t.1, t.2.2), s(t.2.1, t.2.2)}

def ts (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

noncomputable def Astat (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 3 : ℝ) * (Real.log n) ^ (2 / 3 : ℝ)
noncomputable def prob (n : ℕ) : ℝ := (n : ℝ) ^ (-2 / 3 : ℝ) * (Real.log n) ^ (1 / 3 : ℝ)

lemma sum_w_subset {V : Type*} [Fintype V] (p : ℝ) (T : Finset (Sym2 V)) :
    ∑ S ∈ (univ : Finset (Sym2 V)).powerset.filter (T ⊆ ·), w p S = p ^ T.card := by
  let E : Finset (Sym2 V) := univ
  let g (i : Sym2 V) : ℝ := if i ∈ T then 0 else 1 - p
  have hsum : ∑ S ∈ E.powerset, (∏ _ ∈ S, p) * ∏ i ∈ E \ S, g i = p ^ T.card := by
    rw [← prod_add (fun _ : Sym2 V => p) g E]
    have hterm : ∀ i : Sym2 V, p + g i = if i ∈ T then p else 1 := by grind
    simp_rw [hterm]; rw [prod_ite_mem_eq]; simp
  rw [← hsum, sum_filter]; refine sum_congr rfl fun S hS => ?_
  by_cases hT : T ⊆ S
  · simp only [hT, if_true, w, prod_const]
    have hg : ∏ i ∈ E \ S, g i = (1 - p) ^ (E \ S).card := by
      calc _ = ∏ _ ∈ E \ S, (1 - p) := by grind [prod_congr]
        _ = _ := prod_const _
    rw [hg, card_sdiff_of_subset (mem_powerset.1 hS)]; rfl
  · simp only [hT, if_false]; obtain ⟨i, hiT, hiS⟩ := not_subset.1 hT
    exact (mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.2 ⟨mem_univ _, hiS⟩) (by simp [g, hiT]))).symm

lemma sum_w_chernoff {V : Type*} [Fintype V] (p : ℝ) (F : Finset (Sym2 V)) :
    ∑ S ∈ (univ : Finset (Sym2 V)).powerset, w p S * (1 / 2 : ℝ) ^ (S ∩ F).card = (1 - p / 2) ^ F.card := by
  let E : Finset (Sym2 V) := univ
  let f (i : Sym2 V) : ℝ := if i ∈ F then p / 2 else p
  let g (_ : Sym2 V) : ℝ := 1 - p
  calc _ = ∑ S ∈ E.powerset, (∏ i ∈ S, f i) * ∏ i ∈ E \ S, g i := sum_congr rfl fun S hS => by
        rw [w, show Fintype.card (Sym2 V) - S.card = (E \ S).card by rw [card_sdiff_of_subset (mem_powerset.1 hS)]; rfl]
        have hf : ∏ i ∈ S, f i = p ^ S.card * (1 / 2 : ℝ) ^ (S ∩ F).card := by
          have : ∀ i, f i = p * (if i ∈ F then (1 / 2 : ℝ) else 1) := by grind
          simp_rw [this]; rw [prod_mul_distrib, prod_const]; simp
        rw [hf]; simp [g, prod_const]; ring
    _ = ∏ i ∈ E, (f i + g i) := (prod_add f g E).symm
    _ = (1 - p / 2) ^ F.card := by
      have : ∀ i : Sym2 V, f i + g i = if i ∈ F then 1 - p / 2 else 1 := by grind
      simp_rw [this]; rw [prod_ite_mem_eq]; simp

lemma prob_le_one {n : ℕ} (hn : 2 ≤ n) : prob n ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hl : Real.log n ≤ (n : ℝ) ^ 2 := by nlinarith [Real.log_le_sub_one_of_pos hnpos, sq_nonneg ((n : ℝ) - 1)]
  have hr : (Real.log n) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc _ ≤ ((n : ℝ) ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hl (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; ring
  calc prob n ≤ (n : ℝ) ^ (-2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 1 := by rw [← Real.rpow_add hnpos]; norm_num

lemma not_good_large {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hq : 1000 * Astat n ≤ G.edgeSet.ncard) :
    ¬ Erdos1182.IsTriangleGood G := by
  let N := 2 * n - 1
  let Ω := (univ : Finset (Sym2 (Fin N))).powerset
  let p := prob n
  let c : ℝ := 10 * n * Real.log n
  let T (S : Finset (Sym2 (Fin N))) := ((ts N).filter (tE · ⊆ S)).card
  let Fφ (φ : Fin n ↪ Fin N) := G.edgeFinset.image (Sym2.map φ)
  let Bφ (φ : Fin n ↪ Fin N) := Ω.filter fun S => ((S ∩ Fφ φ).card : ℝ) ≤ c
  let A := Ω.filter fun S => c ≤ (T S : ℝ)
  let B := univ.biUnion Bφ
  have hnpos : (0 : ℝ) < n := by positivity
  have hlpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp0 : 0 ≤ p := by unfold p prob; positivity
  have hp1 : p ≤ 1 := prob_le_one hn
  have hw : ∀ S : Finset (Sym2 (Fin N)), 0 ≤ w p S := fun _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)
  have hc3 : (n : ℝ) ^ 3 * p ^ 3 = n * Real.log n := by
    unfold p prob; rw [mul_pow, ← mul_assoc]
    have h1 : (n : ℝ) ^ 3 * ((n : ℝ) ^ (-2 / 3 : ℝ)) ^ 3 = n := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnpos.le, ← Real.rpow_add hnpos]; norm_num
    have h2 : ((Real.log n) ^ (1 / 3 : ℝ)) ^ 3 = Real.log n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]; simp
    rw [h1, h2]
  have hpA : p * Astat n = n * Real.log n := by
    unfold p prob Astat
    calc _ = ((n : ℝ) ^ (-2 / 3 : ℝ) * (n : ℝ) ^ (5 / 3 : ℝ)) * ((Real.log n) ^ (1 / 3 : ℝ) * (Real.log n) ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hnpos, ← Real.rpow_add hlpos]; norm_num
  have hA : ∑ S ∈ A, w p S ≤ 4 / 5 := by
    have hmarkov : c * ∑ S ∈ A, w p S ≤ ∑ S ∈ Ω, w p S * (T S : ℝ) := by
      rw [mul_sum]
      exact (sum_le_sum fun S hS => by have := (mem_filter.1 hS).2; nlinarith [hw S]).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun S _ _ => mul_nonneg (hw S) (Nat.cast_nonneg _))
    have hexp : ∑ S ∈ Ω, w p S * (T S : ℝ) = ((ts N).card : ℝ) * p ^ 3 := by
      calc _ = ∑ S ∈ Ω, w p S * ∑ t ∈ ts N, (if tE t ⊆ S then (1 : ℝ) else 0) := by simp [T]
        _ = ∑ t ∈ ts N, ∑ S ∈ Ω, w p S * (if tE t ⊆ S then (1 : ℝ) else 0) := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ => mul_sum ..
        _ = ∑ t ∈ ts N, p ^ 3 := sum_congr rfl fun t ht => by
          have h3 : (tE t).card = 3 := by
            rcases t with ⟨a, b, d⟩; simp only [ts, mem_filter, mem_univ, true_and] at ht
            have : s(a, b) ≠ s(a, d) := by grind
            have : s(a, b) ≠ s(b, d) := by grind
            have : s(a, d) ≠ s(b, d) := by grind
            simp [tE, *]
          rw [← h3, ← sum_w_subset p (tE t), sum_filter]; dsimp only [Ω]; simp only [mul_ite, mul_one, mul_zero]; exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
        _ = _ := by simp
    have htriR : ((ts N).card : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
      have h1 : (ts N).card ≤ N ^ 3 := (card_le_card (subset_univ _)).trans_eq (by simp [pow_succ, mul_assoc])
      have h2 : (N : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : N ≤ 2 * n)
      calc ((ts N).card : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast h1
        _ ≤ (2 * (n : ℝ)) ^ 3 := by gcongr
        _ = _ := by ring
    have h8 : ((ts N).card : ℝ) * p ^ 3 ≤ 8 * n * Real.log n := by
      calc _ ≤ 8 * (n : ℝ) ^ 3 * p ^ 3 := mul_le_mul_of_nonneg_right htriR (pow_nonneg hp0 3)
        _ = 8 * ((n : ℝ) ^ 3 * p ^ 3) := by ring
        _ = _ := by rw [hc3]; ring
    have hcpos : 0 < c := by positivity
    nlinarith
  have hB : ∑ S ∈ B, w p S < 1 / 5 := by
    have hFcard : ∀ φ : Fin n ↪ Fin N, (Fφ φ).card = G.edgeSet.ncard := fun φ => by
      rw [card_image_of_injective _ (fun x y hxy => by
        revert hxy; refine Sym2.inductionOn₂ x y fun a b c d hcd => ?_
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hcd; rw [Sym2.eq_iff]
        rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨φ.injective h1, φ.injective h2⟩
        · exact Or.inr ⟨φ.injective h1, φ.injective h2⟩)]
      simpa [SimpleGraph.edgeFinset] using (Set.ncard_eq_toFinset_card G.edgeSet).symm
    have hBφ : ∀ φ : Fin n ↪ Fin N, ∑ S ∈ Bφ φ, w p S ≤ Real.exp (-490 * n * Real.log n) := fun φ => by
      have hch : ∑ S ∈ Bφ φ, w p S ≤ (2 : ℝ) ^ c * (1 - p / 2) ^ (Fφ φ).card := calc
        _ ≤ ∑ S ∈ Bφ φ, (2 : ℝ) ^ c * (w p S * (1 / 2 : ℝ) ^ (S ∩ Fφ φ).card) := sum_le_sum fun S hS => by
          have hk : (2 : ℝ) ^ (S ∩ Fφ φ).card ≤ (2 : ℝ) ^ c := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mem_filter.1 hS).2
          have : (2 : ℝ) ^ (S ∩ Fφ φ).card * (1 / 2 : ℝ) ^ (S ∩ Fφ φ).card = 1 := by simp
          have h1 : 1 ≤ (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (S ∩ Fφ φ).card := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (S ∩ Fφ φ).card]
          nlinarith [hw S]
        _ ≤ ∑ S ∈ Ω, (2 : ℝ) ^ c * (w p S * (1 / 2 : ℝ) ^ (S ∩ Fφ φ).card) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun S _ _ => by positivity [hw S]
        _ = _ := by rw [← mul_sum]; congr 1; convert sum_w_chernoff p (Fφ φ)
      rw [hFcard φ] at hch
      have hbase0 : 0 ≤ 1 - p / 2 := by linarith
      have hpow : (1 - p / 2) ^ G.edgeSet.ncard ≤ Real.exp (-500 * n * Real.log n) := by
        calc _ ≤ (Real.exp (-p / 2)) ^ G.edgeSet.ncard := pow_le_pow_left₀ hbase0 (by linarith [Real.add_one_le_exp (-p / 2)]) _
          _ = Real.exp (-(G.edgeSet.ncard * p) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hq hp0])
      have h2c : (2 : ℝ) ^ c ≤ Real.exp c := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.2 (by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), (by positivity : 0 ≤ c)])
      exact hch.trans ((mul_le_mul h2c hpow (pow_nonneg hbase0 _) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; dsimp [c]; ring))
    have hBle : ∑ S ∈ B, w p S ≤ ∑ φ : Fin n ↪ Fin N, ∑ S ∈ Bφ φ, w p S := by
      have hBsub : B ⊆ Ω := biUnion_subset.2 fun _ _ => filter_subset ..
      calc _ ≤ ∑ S ∈ B, ∑ φ : Fin n ↪ Fin N, if ((S ∩ Fφ φ).card : ℝ) ≤ c then w p S else 0 := sum_le_sum fun S hSB => by
            obtain ⟨φ, _, hSφ⟩ := mem_biUnion.1 hSB
            have hc' : ((S ∩ Fφ φ).card : ℝ) ≤ c := (mem_filter.1 hSφ).2
            exact (by simp [hc'] : w p S ≤ _).trans (single_le_sum (fun ψ _ => by split_ifs <;> [exact hw S; exact le_rfl]) (mem_univ φ))
        _ = ∑ φ : Fin n ↪ Fin N, ∑ S ∈ B, if ((S ∩ Fφ φ).card : ℝ) ≤ c then w p S else 0 := sum_comm
        _ ≤ ∑ φ : Fin n ↪ Fin N, ∑ S ∈ Ω, if ((S ∩ Fφ φ).card : ℝ) ≤ c then w p S else 0 :=
          sum_le_sum fun φ _ => sum_le_sum_of_subset_of_nonneg hBsub fun S _ _ => by split_ifs <;> [exact hw S; exact le_rfl]
        _ = _ := sum_congr rfl fun _ _ => (sum_filter ..).symm
    have hemb : (Fintype.card (Fin n ↪ Fin N) : ℝ) ≤ Real.exp (2 * n * Real.log n) := by
      have h1 : Fintype.card (Fin n ↪ Fin N) ≤ N ^ n :=
        (Fintype.card_le_of_injective (fun f : Fin n ↪ Fin N => (f : Fin n → Fin N)) fun _ _ h => DFunLike.ext _ _ (congrFun h)).trans_eq (by simp)
      have h2 : (Fintype.card (Fin n ↪ Fin N) : ℝ) ≤ (2 * (n : ℝ)) ^ n :=
        (by exact_mod_cast h1 : _ ≤ (N : ℝ) ^ n).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : N ≤ 2 * n)) n)
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)] at h2
      have hlm : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log n := by
        rw [Real.log_mul (by norm_num) hnpos.ne']; linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hn : (2 : ℝ) ≤ n)]
      exact h2.trans (Real.exp_le_exp.2 (by nlinarith))
    have hsm : Real.exp (-488 * n * Real.log n) < 1 / 5 := by
      have hl5 : Real.log 5 ≤ 3 * Real.log 2 := by
        calc Real.log 5 ≤ Real.log (8 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2n : 2 * Real.log 2 ≤ n * Real.log n := by nlinarith [Real.log_le_log (by norm_num) hn2]
      calc _ < Real.exp (-Real.log 5) := Real.exp_lt_exp.2 (by linarith)
        _ = 1 / 5 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
    calc _ ≤ ∑ _ : Fin n ↪ Fin N, Real.exp (-490 * n * Real.log n) := hBle.trans (sum_le_sum fun φ _ => hBφ φ)
      _ = (Fintype.card (Fin n ↪ Fin N) : ℝ) * Real.exp (-490 * n * Real.log n) := by simp
      _ ≤ Real.exp (2 * n * Real.log n) * Real.exp (-490 * n * Real.log n) := mul_le_mul_of_nonneg_right hemb (Real.exp_pos _).le
      _ = Real.exp (-488 * n * Real.log n) := by rw [← Real.exp_add]; congr 1; ring
      _ < 1 / 5 := hsm
  have htot : ∑ S ∈ Ω, w p S = 1 := by simpa [Ω] using sum_w_chernoff (V := Fin N) p ∅
  have hABsub : A ∪ B ⊆ Ω := union_subset (filter_subset ..) (biUnion_subset.2 fun _ _ => filter_subset ..)
  have hAB : ∑ S ∈ A ∪ B, w p S < 1 := by
    have : ∑ S ∈ A ∪ B, w p S ≤ ∑ S ∈ A, w p S + ∑ S ∈ B, w p S := by
      rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun S _ => hw S)
    linarith
  have hne : (Ω \ (A ∪ B)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have : Ω ⊆ A ∪ B := sdiff_eq_empty_iff_subset.1 h
    rw [Subset.antisymm hABsub this] at hAB; linarith
  obtain ⟨S0, hS0⟩ := hne
  have hS0Ω := (mem_sdiff.1 hS0).1; have hnotAB := (mem_sdiff.1 hS0).2
  have htri : (T S0 : ℝ) < c := lt_of_not_ge fun h => hnotAB (mem_union_left _ (mem_filter.2 ⟨hS0Ω, h⟩))
  have hF : ∀ φ : Fin n ↪ Fin N, c < ((S0 ∩ Fφ φ).card : ℝ) := fun φ =>
    lt_of_not_ge fun h => hnotAB (mem_union_right _ (mem_biUnion.2 ⟨φ, mem_univ _, mem_filter.2 ⟨hS0Ω, h⟩⟩))
  let Bad := (ts N).filter (tE · ⊆ S0)
  let D := Bad.image fun t => s(t.1, t.2.1)
  let S1 := S0 \ D
  let H : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (S1 : Set (Sym2 (Fin N)))
  have hnoK3 : ¬ SimpleGraph.IsContained (⊤ : SimpleGraph (Fin 3)) H := by
    rintro ⟨f⟩
    have hadj (i j : Fin 3) (hij : i ≠ j) : s(f i, f j) ∈ S1 := by
      simpa [H, SimpleGraph.fromEdgeSet_adj] using (f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj i j from hij)).1
    have h01 := hadj 0 1 (by decide); have h02 := hadj 0 2 (by decide); have h12 := hadj 1 2 (by decide)
    have hbad : (f 0, f 1, f 2) ∈ Bad := mem_filter.2 ⟨by simp [ts]; exact ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩, fun e he => by
      simp only [tE, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact (mem_sdiff.1 ‹_›).1⟩
    exact (mem_sdiff.1 h01).2 (mem_image.2 ⟨(f 0, f 1, f 2), hbad, rfl⟩)
  have hnoG : ¬ SimpleGraph.IsContained G Hᶜ := by
    rintro ⟨φ⟩
    have hsub : S0 ∩ Fφ φ.toEmbedding ⊆ (S1 ∩ Fφ φ.toEmbedding) ∪ (D ∩ Fφ φ.toEmbedding) := fun e he => by
      by_cases heD : e ∈ D
      · exact mem_union_right _ (mem_inter.2 ⟨heD, (mem_inter.1 he).2⟩)
      · exact mem_union_left _ (mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_inter.1 he).1, heD⟩, (mem_inter.1 he).2⟩)
    have hcard : (S0 ∩ Fφ φ.toEmbedding).card ≤ (S1 ∩ Fφ φ.toEmbedding).card + D.card :=
      (card_le_card hsub).trans ((card_union_le ..).trans (add_le_add_right (card_le_card inter_subset_left) _))
    have hpos : 0 < (S1 ∩ Fφ φ.toEmbedding).card := by
      by_contra hz
      have h1 : (S0 ∩ Fφ φ.toEmbedding).card ≤ Bad.card := (by omega : (S0 ∩ Fφ φ.toEmbedding).card ≤ D.card).trans card_image_le
      have h2 : ((S0 ∩ Fφ φ.toEmbedding).card : ℝ) ≤ (T S0 : ℝ) := by exact_mod_cast h1
      linarith [hF φ.toEmbedding]
    obtain ⟨e, he⟩ := card_pos.1 hpos
    obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_inter.1 he).2
    refine Sym2.inductionOn g (fun a b hg heS1 => ?_) hg (mem_inter.1 he).1
    have hAdjG : G.Adj a b := G.mem_edgeSet.1 (by simpa using hg)
    have hH : H.Adj (φ a) (φ b) := (SimpleGraph.fromEdgeSet_adj _).2 ⟨by change s(φ.toEmbedding a, φ.toEmbedding b) ∈ S1; simpa [Sym2.map_mk] using heS1, fun h => hAdjG.ne (φ.injective h)⟩
    exact ((SimpleGraph.compl_adj H _ _).1 (φ.toHom.map_adj hAdjG)).2 hH
  unfold Erdos1182.IsTriangleGood SimpleGraph.graphRamsey
  let good : Set ℕ := {M | ∀ C : SimpleGraph (Fin M), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}
  change sInf good ≠ N; intro heq
  by_cases hgood : good.Nonempty
  · exact ((show N ∈ good by simpa [heq] using Nat.sInf_mem hgood) H).elim hnoK3 hnoG
  · rw [Set.not_nonempty_iff_eq_empty.1 hgood] at heq; simp [N] at heq; omega

end OMA.E1182

open OMA.E1182 Filter in
theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.f_upper := by
  refine ⟨2000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hApos : 0 < Astat n := by unfold Astat; have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn); positivity
  let K := ⌊1000 * Astat n⌋₊
  have hf_le : Erdos1182.f n ≤ K := by
    unfold Erdos1182.f
    by_cases hne : {q : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = q ∧ Erdos1182.IsTriangleGood G}.Nonempty
    · refine csSup_le hne fun q ⟨G, _, hq, hG⟩ => by_contra fun h => ?_
      rw [← hq] at h
      exact not_good_large hn G ((Nat.floor_lt (by positivity)).1 (Nat.lt_of_not_ge h)).le hG
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
  have hfR : (Erdos1182.f n : ℝ) ≤ 1000 * Astat n :=
    (by exact_mod_cast hf_le : (Erdos1182.f n : ℝ) ≤ K).trans (Nat.floor_le (by positivity))
  rw [mul_assoc]; change (Erdos1182.f n : ℝ) < 2000 * Astat n; linarith
