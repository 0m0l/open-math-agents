import FormalConjectures.ErdosProblems.«43»

open scoped Pointwise
open Finset

private lemma sidon_lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0; have : A = ∅ := subset_empty.1 (by simpa using hA); simp [this]
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := Nat.floor u + 1
  have hu_nn : 0 ≤ u := by positivity
  have hr_gt : u < r := by push_cast [r]; exact Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by push_cast [r]; linarith [Nat.floor_le hu_nn]
  by_cases hkr : k ≤ r
  · linarith [Nat.cast_le (α := ℝ).2 hkr, Real.sqrt_nonneg (N : ℝ)]
  let e := A.orderIsoOfFin rfl; let a (i : Fin k) : ℕ := e i
  have ha_mono : StrictMono a := fun _ _ h => e.strictMono h
  let P : Finset (ℕ × ℕ) := (Icc 1 r).biUnion fun d => (range (k - d)).image fun j => (d, j)
  have hP_mem : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := fun ⟨d, j⟩ hp => by
    simp only [P, mem_biUnion, mem_Icc, mem_image, mem_range] at hp
    rcases hp with ⟨d', ⟨hd1, hd2⟩, j', hj', heq⟩; rcases Prod.ext_iff.1 heq with ⟨rfl, rfl⟩; exact ⟨hd1, hd2, by omega⟩
  let diffFn (p : ℕ × ℕ) : ℕ := if h : p.2 + p.1 < k then a ⟨p.2 + p.1, h⟩ - a ⟨p.2, by omega⟩ else 0
  have hdiff_inj : Set.InjOn diffFn (P : Set (ℕ × ℕ)) := fun ⟨d₁, j₁⟩ h1 ⟨d₂, j₂⟩ h2 heq => by
    have hm1 := hP_mem _ (mem_coe.1 h1); have hm2 := hP_mem _ (mem_coe.1 h2)
    simp only [diffFn, dif_pos hm1.2.2, dif_pos hm2.2.2] at heq
    have hpair := IsSidon.eq_of_tsub hS (e ⟨j₁ + d₁, hm1.2.2⟩).2 (e ⟨j₁, by omega⟩).2 (e ⟨j₂ + d₂, hm2.2.2⟩).2 (e ⟨j₂, by omega⟩).2
      (ha_mono (Fin.mk_lt_mk.2 (by omega))) (ha_mono (Fin.mk_lt_mk.2 (by omega))) heq
    have hj : j₁ = j₂ := congrArg Fin.val (ha_mono.injective hpair.2)
    have hjd : j₁ + d₁ = j₂ + d₂ := congrArg Fin.val (ha_mono.injective hpair.1)
    ext <;> omega
  let D := P.image diffFn
  have hD_card : D.card = P.card := card_image_of_injOn hdiff_inj
  have hdisj : (Icc 1 r : Set ℕ).PairwiseDisjoint fun d => (range (k - d)).image fun j => (d, j) := fun _ _ _ _ hne =>
    disjoint_left.2 fun _ h1 h2 => by
      simp only [mem_image] at h1 h2; rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩; exact hne (congrArg Prod.fst (e1.trans e2.symm))
  have htri : ∀ m, 2 * ∑ d ∈ Icc 1 m, d = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hP_card : P.card = r * k - r * (r + 1) / 2 := by
    dsimp [P]; rw [card_biUnion hdisj, sum_congr rfl fun d _ => (card_image_of_injective _ fun _ _ h => congrArg Prod.snd h).trans (card_range _)]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib, sum_congr rfl fun d hd => Nat.sub_add_cancel (by have := (mem_Icc.1 hd).2; omega)]; simp [Nat.card_Icc]
    have hsum_d : ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 := by have := htri r; omega
    rw [← hsum_d]; exact Nat.eq_sub_of_add_eq h1
  have h_lower : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, diffFn p := by
    have hsum_D_eq : ∑ x ∈ D, x = ∑ p ∈ P, diffFn p := sum_image fun x hx y hy h => hdiff_inj hx hy h
    rw [← hD_card, ← hsum_D_eq]
    let f := D.orderIsoOfFin rfl
    have hge : ∀ i (hi : i < D.card), i + 1 ≤ (f ⟨i, hi⟩ : ℕ) := by
      intro i; induction i with
      | zero =>
        intro hi
        obtain ⟨⟨d, j⟩, hp, hfj⟩ := mem_image.1 (f ⟨0, hi⟩).2; have hm := hP_mem _ hp; dsimp at hm
        have hlt := ha_mono (show (⟨j, by omega⟩ : Fin k) < ⟨j + d, hm.2.2⟩ from Fin.mk_lt_mk.2 (by omega))
        rw [← hfj]; simp only [diffFn, dif_pos hm.2.2]; omega
      | succ i ih =>
        intro hi; have := ih (by omega)
        have : (f ⟨i, by omega⟩ : ℕ) < (f ⟨i + 1, hi⟩ : ℕ) :=
          f.strictMono (show (⟨i, by omega⟩ : Fin D.card) < ⟨i + 1, hi⟩ from Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
        omega
    have hsum_eq : ∑ x ∈ D, x = ∑ i : Fin D.card, (f i : ℕ) :=
      (sum_coe_sort D id).symm.trans (Fintype.sum_equiv f.toEquiv (fun i => (f i : ℕ)) (fun x : ↥D => (x : ℕ)) fun _ => rfl).symm
    have hle : ∑ i : Fin D.card, (i.val + 1) ≤ ∑ x ∈ D, x := hsum_eq ▸ sum_le_sum fun i _ => hge i.val i.isLt
    have hid : 2 * ∑ i : Fin D.card, (i.val + 1) = D.card * (D.card + 1) := by
      rw [Fin.sum_univ_eq_sum_range (· + 1)]
      have aux : ∀ m, 2 * ∑ i ∈ range m, (i + 1) = m * (m + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
      exact aux D.card
    omega
  have h_upper : ∑ p ∈ P, diffFn p ≤ (r * (r + 1) / 2) * N := by
    dsimp [P]; rw [sum_biUnion hdisj]
    have h_each : ∀ d ∈ Icc 1 r, ∑ p ∈ (range (k - d)).image (fun j => (d, j)), diffFn p ≤ d * N := fun d hd => by
      have hd1 := (mem_Icc.1 hd).1; have hdr := (mem_Icc.1 hd).2
      rw [sum_image fun _ _ _ _ h => congrArg Prod.snd h]
      let a' (i : ℕ) : ℝ := if h : i < k then (a ⟨i, h⟩ : ℝ) else 0
      have hcast : ((∑ j ∈ range (k - d), diffFn (d, j) : ℕ) : ℝ) = ∑ j ∈ range (k - d), (a' (j + d) - a' j) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun j hj => ?_; rw [mem_range] at hj
        simp only [diffFn, dif_pos (by omega : j + d < k), a', dif_pos (by omega : j < k)]
        exact Nat.cast_sub (ha_mono.monotone (Fin.mk_le_mk.2 (by omega)))
      have htele : ∑ j ∈ range (k - d), (a' (j + d) - a' j) ≤ (d : ℝ) * N := by
        rw [sum_sub_distrib, show ∑ j ∈ range (k - d), a' (j + d) = ∑ i ∈ Ico d k, a' i from
          sum_bij (fun j _ => j + d) (fun j hj => by rw [mem_range] at hj; rw [mem_Ico]; omega) (fun _ _ _ _ h => by omega)
            (fun i hi => by rw [mem_Ico] at hi; exact ⟨i - d, mem_range.2 (by omega), by omega⟩) fun _ _ => rfl,
          ← sum_inter_add_sum_sdiff (Ico d k) (range (k - d)) a', ← sum_inter_add_sum_sdiff (range (k - d)) (Ico d k) a', inter_comm (range (k - d))]
        have hnn : 0 ≤ ∑ i ∈ range (k - d) \ Ico d k, a' i := sum_nonneg fun i _ => by dsimp [a']; split_ifs <;> positivity
        have hcard_le : ((Ico d k \ range (k - d)).card : ℝ) ≤ d := by
          exact_mod_cast (card_le_card (fun x hx => by simp only [mem_sdiff, mem_Ico, mem_range] at hx ⊢; omega : Ico d k \ range (k - d) ⊆ Ico (k - d) k)).trans (by rw [Nat.card_Ico]; omega)
        have hbd : ∑ i ∈ Ico d k \ range (k - d), a' i ≤ ((Ico d k \ range (k - d)).card : ℝ) * (N : ℝ) :=
          (sum_le_sum (g := fun _ => (N : ℝ)) fun i hi => by
            have hik := (mem_Ico.1 (mem_sdiff.1 hi).1).2; simp only [a', dif_pos hik]; exact_mod_cast (mem_Icc.1 (hA (e ⟨i, hik⟩).2)).2).trans_eq (by simp)
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      exact_mod_cast hcast.symm ▸ htele
    calc _ ≤ ∑ d ∈ Icc 1 r, d * N := sum_le_sum h_each
      _ = (∑ d ∈ Icc 1 r, d) * N := (sum_mul ..).symm
      _ = (r * (r + 1) / 2) * N := by congr 1; have := htri r; omega
  have heven : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hineq_nat : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
    have : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by rw [← mul_assoc, Nat.mul_div_cancel' heven]
    linarith
  have hP_real : (P.card : ℝ) = (r : ℝ) * k - r * ((r : ℝ) + 1) / 2 := by
    rw [hP_card, Nat.cast_sub (Nat.div_le_of_le_mul (by nlinarith [show r + 1 ≤ k by omega])), Nat.cast_div heven (by norm_num)]; push_cast; ring
  have hineq_real : (P.card : ℝ) ^ 2 ≤ (r : ℝ) * ((r : ℝ) + 1) * N := by
    have : (P.card : ℝ) * ((P.card : ℝ) + 1) ≤ (r : ℝ) * ((r : ℝ) + 1) * N := by exact_mod_cast hineq_nat
    nlinarith [(Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)]
  by_contra! hgt
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNreal.le]; norm_num
  have hP_gt : (r : ℝ) * ((N : ℝ).sqrt + u / 2) < P.card := by rw [hP_real]; nlinarith [(Nat.cast_pos.2 (show 0 < r by omega) : (0 : ℝ) < r)]
  have hP_sq : (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) < (P.card : ℝ) ^ 2 := by
    have h2 : ((r : ℝ) * ((N : ℝ).sqrt + u / 2)) ^ 2 = (r : ℝ) ^ 2 * ((N : ℝ) + u * (N : ℝ).sqrt + u ^ 2 / 4) := by
      rw [mul_pow, show ((N : ℝ).sqrt + u / 2) ^ 2 = (N : ℝ).sqrt ^ 2 + u * (N : ℝ).sqrt + u ^ 2 / 4 by ring, Real.sq_sqrt hNreal.le]
    rw [← h2]; nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (by positivity : (0 : ℝ) ≤ (N : ℝ).sqrt + u / 2)]
  have hru : (N : ℝ) < (r : ℝ) * u * (N : ℝ).sqrt := by
    have hNeq : (N : ℝ) = u * u * (N : ℝ).sqrt := by
      calc (N : ℝ) = (N : ℝ).sqrt * (N : ℝ).sqrt := by rw [← sq, Real.sq_sqrt hNreal.le]
        _ = u ^ 2 * (N : ℝ).sqrt := by rw [hu2]
        _ = u * u * (N : ℝ).sqrt := by ring
    nlinarith [Real.rpow_pos_of_pos hNreal (4⁻¹ : ℝ), Real.sqrt_pos.2 hNreal]
  nlinarith [show 0 ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]

private lemma ruzsa_split (m : ℕ) (hm : 1 ≤ m) (hp : (2 * m + 1).Prime) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 (m * (2 * m + 1)) ∧ B ⊆ Icc 1 (m * (2 * m + 1)) ∧
      IsSidon (A : Set ℕ) ∧ IsSidon (B : Set ℕ) ∧ A.card = m ∧ B.card = m ∧ (A - A) ∩ (B - B) = {0} := by
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have : IsCyclic (ZMod (2 * m + 1))ˣ := ZMod.isCyclic_units_prime hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (2 * m + 1))ˣ)
  have hord : orderOf g = 2 * m := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  have hco : Nat.Coprime (2 * m) (2 * m + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  let G (i : ℕ) : ZMod (2 * m + 1) := (g ^ i : (ZMod (2 * m + 1))ˣ)
  let x (i : ℕ) : ℕ := (Nat.chineseRemainder hco i (G i).val : ℕ)
  have hx1 (i : ℕ) : x i ≡ i [MOD 2 * m] := (Nat.chineseRemainder hco i (G i).val).2.1
  have hx2 (i : ℕ) : x i ≡ (G i).val [MOD 2 * m + 1] := (Nat.chineseRemainder hco i (G i).val).2.2
  have hlt (i : ℕ) : x i < 2 * m * (2 * m + 1) := Nat.chineseRemainder_lt_mul hco _ _ (by omega) (by omega)
  have hpar (i : ℕ) : x i % 2 = i % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 m) (hx1 i)
  have hS : ∀ i₁ i₂ i₃ i₄, i₁ < 2 * m → i₂ < 2 * m → i₃ < 2 * m → i₄ < 2 * m →
      x i₁ + x i₂ = x i₃ + x i₄ → (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) := fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ h₄ hsum => by
    have hA : i₁ + i₂ ≡ i₃ + i₄ [MOD 2 * m] := (hsum ▸ (hx1 i₁).add (hx1 i₂)).symm.trans ((hx1 i₃).add (hx1 i₄))
    have hB : (G i₁).val + (G i₂).val ≡ (G i₃).val + (G i₄).val [MOD 2 * m + 1] := (hsum ▸ (hx2 i₁).add (hx2 i₂)).symm.trans ((hx2 i₃).add (hx2 i₄))
    have hsumG : G i₁ + G i₂ = G i₃ + G i₄ := by have := (ZMod.natCast_eq_natCast_iff ..).2 hB; simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have hprodG : G i₁ * G i₂ = G i₃ * G i₄ := by
      dsimp [G]; rw [← pow_add, ← pow_add, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, pow_eq_pow_iff_modEq.2 (hord.symm ▸ hA)]
    have hinj (a b : ℕ) (ha : a < 2 * m) (hb : b < 2 * m) (hab : G a = G b) : a = b :=
      pow_injOn_Iio_orderOf (show a < orderOf g by rw [hord]; exact ha) (show b < orderOf g by rw [hord]; exact hb) (Units.ext hab)
    rcases mul_eq_zero.1 (show (G i₁ - G i₃) * (G i₁ - G i₄) = 0 by linear_combination G i₁ * hsumG - hprodG) with h | h
    · exact Or.inl ⟨hinj _ _ h₁ h₃ (by linear_combination h), hinj _ _ h₂ h₄ (by linear_combination hsumG - h)⟩
    · exact Or.inr ⟨hinj _ _ h₁ h₄ (by linear_combination h), hinj _ _ h₂ h₃ (by linear_combination hsumG - h)⟩
  have hM : 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) := by ring
  have hpe (j : ℕ) : x (2 * j) % 2 = 0 := by have := hpar (2 * j); omega
  have hpo (j : ℕ) : x (2 * j + 1) % 2 = 1 := by have := hpar (2 * j + 1); omega
  have hxinj (i j : ℕ) (hi : i < 2 * m) (hj : j < 2 * m) (hij : x i = x j) : i = j := by
    rcases hS i i j j hi hi hj hj (by rw [hij]) with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  refine ⟨(range m).image fun j => x (2 * j) / 2 + 1, (range m).image fun j => x (2 * j + 1) / 2 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; obtain ⟨j, -, rfl⟩ := mem_image.1 ha; have := hlt (2 * j); rw [mem_Icc]; omega
  · intro a ha; obtain ⟨j, -, rfl⟩ := mem_image.1 ha; have := hlt (2 * j + 1); rw [mem_Icc]; omega
  · intro _ ha₁ _ hb₁ _ ha₂ _ hb₂ hsum
    simp only [mem_coe, mem_image, mem_range] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨k₁, hk₁, rfl⟩ := ha₁; obtain ⟨l₁, hl₁, rfl⟩ := hb₁; obtain ⟨k₂, hk₂, rfl⟩ := ha₂; obtain ⟨l₂, hl₂, rfl⟩ := hb₂
    have := hpe k₁; have := hpe l₁; have := hpe k₂; have := hpe l₂
    rcases hS (2 * k₁) (2 * k₂) (2 * l₁) (2 * l₂) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : k₁ = l₁ := by omega
      obtain rfl : k₂ = l₂ := by omega
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : k₁ = l₂ := by omega
      obtain rfl : k₂ = l₁ := by omega
      exact Or.inr ⟨rfl, rfl⟩
  · intro _ ha₁ _ hb₁ _ ha₂ _ hb₂ hsum
    simp only [mem_coe, mem_image, mem_range] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨k₁, hk₁, rfl⟩ := ha₁; obtain ⟨l₁, hl₁, rfl⟩ := hb₁; obtain ⟨k₂, hk₂, rfl⟩ := ha₂; obtain ⟨l₂, hl₂, rfl⟩ := hb₂
    have := hpo k₁; have := hpo l₁; have := hpo k₂; have := hpo l₂
    rcases hS (2 * k₁ + 1) (2 * k₂ + 1) (2 * l₁ + 1) (2 * l₂ + 1) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : k₁ = l₁ := by omega
      obtain rfl : k₂ = l₂ := by omega
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : k₁ = l₂ := by omega
      obtain rfl : k₂ = l₁ := by omega
      exact Or.inr ⟨rfl, rfl⟩
  · rw [card_image_of_injOn fun j₁ hj₁ j₂ hj₂ hj => by
      have := mem_range.1 (mem_coe.1 hj₁); have := mem_range.1 (mem_coe.1 hj₂); have := hpe j₁; have := hpe j₂
      have := hxinj (2 * j₁) (2 * j₂) (by omega) (by omega) (by omega); omega, card_range]
  · rw [card_image_of_injOn fun j₁ hj₁ j₂ hj₂ hj => by
      have := mem_range.1 (mem_coe.1 hj₁); have := mem_range.1 (mem_coe.1 hj₂); have := hpo j₁; have := hpo j₂
      have := hxinj (2 * j₁ + 1) (2 * j₂ + 1) (by omega) (by omega) (by omega); omega, card_range]
  · ext d; simp only [mem_inter, mem_sub, mem_image, mem_range, mem_singleton]; constructor
    · rintro ⟨⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, hd₁⟩, ⟨_, ⟨l₁, hl₁, rfl⟩, _, ⟨l₂, hl₂, rfl⟩, hd₂⟩⟩
      by_contra hne; have := hpe k₁; have := hpe k₂; have := hpo l₁; have := hpo l₂
      rcases hS (2 * k₁) (2 * l₂ + 1) (2 * l₁ + 1) (2 * k₂) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩
      · omega
      · obtain rfl : k₁ = k₂ := by omega
        omega
    · rintro rfl; exact ⟨⟨_, ⟨0, by omega, rfl⟩, _, ⟨0, by omega, rfl⟩, Nat.sub_self _⟩, ⟨_, ⟨0, by omega, rfl⟩, _, ⟨0, by omega, rfl⟩, Nat.sub_self _⟩⟩

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @Erdos43.erdos_43.parts.ii := by
  rintro ⟨c, hc, o, ho, hev⟩
  set c' := min c 1; have hc'pos : 0 < c' := lt_min hc one_pos; have hc'1 : c' ≤ 1 := min_le_right _ _
  have ho' : ∀ᶠ N in Filter.atTop, |o N| ≤ c' / 2 := (ho.def (by positivity : (0 : ℝ) < c' / 2)).mono fun N hN => by simpa using hN
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hev.and ho')
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (N0 + ⌈(22 / c') ^ 4⌉₊ + 5)
  obtain ⟨m, rfl⟩ : Odd p := hpp.odd_of_ne_two (by omega)
  obtain ⟨A, B, hA, hB, hSA, hSB, hcA, hcB, hdisj⟩ := ruzsa_split m (by omega) hpp
  have hle : 2 * m + 1 ≤ m * (2 * m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hbound, hoN⟩ := hN0 (m * (2 * m + 1)) (by omega)
  have key := hbound A B hA hB hSA hSB (hcA.trans hcB.symm) hdisj; rw [hcA, hcB] at key
  set N : ℝ := ((m * (2 * m + 1) : ℕ) : ℝ); set u : ℝ := N ^ (4⁻¹ : ℝ); set F := Erdos43.f (m * (2 * m + 1))
  have hNm : N = 2 * (m : ℝ) ^ 2 + m := by dsimp [N]; push_cast; ring
  have hN : (22 / c') ^ 4 < N := by
    have : ((⌈(22 / c') ^ 4⌉₊ : ℕ) : ℝ) < N := by dsimp [N]; exact_mod_cast (by omega : ⌈(22 / c') ^ 4⌉₊ < m * (2 * m + 1))
    linarith [Nat.le_ceil ((22 / c') ^ 4)]
  have hNpos : 0 < N := lt_trans (pow_pos (div_pos (by norm_num) hc'pos) 4) hN
  have hu1 : 1 ≤ u := Real.one_le_rpow (by dsimp [N]; exact_mod_cast (show 1 ≤ m * (2 * m + 1) by nlinarith)) (by norm_num)
  have hu2 : u ^ 2 = N.sqrt := by dsimp [u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]; norm_num
  have hu4 : u ^ 4 = N := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt hNpos.le]
  have hF : (F : ℝ) ≤ u ^ 2 + u + 1 := by
    rw [hu2]
    have hsup : F ≤ Nat.floor (N.sqrt + u + 1) := Finset.sup_le fun B hB => by
      rw [mem_filter, mem_powerset] at hB; exact Nat.le_floor (sidon_lindstrom _ B hB.1 hB.2)
    exact (Nat.cast_le.2 hsup).trans (Nat.floor_le (by positivity))
  have hCle : ((F.choose 2 : ℕ) : ℝ) ≤ (u ^ 2 + u + 1) ^ 2 / 2 := by
    rw [Nat.cast_choose_two ℝ F]
    nlinarith [mul_le_mul hF hF (Nat.cast_nonneg F : (0 : ℝ) ≤ F) (by nlinarith [sq_nonneg u]), (Nat.cast_nonneg F : (0 : ℝ) ≤ F)]
  have hM : ((m.choose 2 + m.choose 2 : ℕ) : ℝ) = (m : ℝ) * (m - 1) := by push_cast [Nat.cast_choose_two]; ring
  have ht : 1 - c + o (m * (2 * m + 1)) ≤ 1 - c' / 2 := by linarith [(abs_le.1 hoN).2, min_le_left c 1]
  have h1 : (m : ℝ) * (m - 1) ≤ (1 - c' / 2) * ((u ^ 2 + u + 1) ^ 2 / 2) :=
    hM ▸ key.trans ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left hCle (by linarith)))
  have hu12 : u ≤ u ^ 2 := by nlinarith
  have hu23 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have hsq : (u ^ 2 + u + 1) ^ 2 ≤ u ^ 4 + 8 * u ^ 3 := by nlinarith
  have h1' := mul_le_mul_of_nonneg_left (show (u ^ 2 + u + 1) ^ 2 / 2 ≤ (u ^ 4 + 8 * u ^ 3) / 2 by linarith) (by linarith : 0 ≤ 1 - c' / 2)
  have hmu : (m : ℝ) ≤ u ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), sq_nonneg u]
  have key' : c' / 2 * u ^ 4 ≤ 11 * u ^ 3 := by nlinarith [mul_nonneg hc'pos.le (pow_pos (by linarith : 0 < u) 3).le]
  have h3 : u ≤ 22 / c' := (le_div_iff₀ hc'pos).2 (by nlinarith [pow_pos (by linarith : 0 < u) 3])
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ u) h3 4]
