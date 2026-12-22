import OMAReductions.R_erdos_866_R1

open Finset

lemma u6_mono {k : ℕ} {A B : Finset ℕ} (h : A ⊆ B)
    (hc : OMA.S_erdos_866.HasPairwiseSums k A) :
    OMA.S_erdos_866.HasPairwiseSums k B := by
  obtain ⟨b, hi, hp, hs⟩ := hc
  exact ⟨b, hi, hp, fun i j hij => h (hs i j hij)⟩

lemma u6_difference (Q u B : ℕ) (S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2) :
    ∃ d, 0 < d ∧ d ∉ T ∧ B ≤ (S.filter (fun x => x + d ∈ S)).card := by
  classical
  let P := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 - p.1 ∈ T)
  let W := P.filter (fun p => p.2 - p.1 ∉ T)
  have hsplit : V.card + W.card = P.card :=
    card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 - p.1 ∈ T)
  have hv : V.card ≤ T.card * S.card := by
    apply (card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 - p.1, p.1)) ?_ ?_).trans_eq
      (card_product T S)
    · intro p hp
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.2, hp.1.1.1⟩
    · intro p hp q hq he
      simp only [V, P, mem_coe, mem_filter, mem_product] at hp hq
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> dsimp at * <;> omega
  have hp : S.card * (S.card - 1) ≤ 2 * P.card + 1 := by
    have he : P.card = S.card * (S.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    omega
  have hs : 0 < S.card := by omega
  have hcalc : Q * B ≤ W.card := by
    have hsub : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hs
    nlinarith
  have hQ : 0 < Q := by
    obtain ⟨x, hx⟩ := card_pos.mp hs
    have := mem_Icc.mp (hS hx)
    omega
  have hw : W.Nonempty := card_pos.mp (by nlinarith)
  let U := (Icc 1 Q) \ T
  have maps : ∀ p ∈ W, p.2 - p.1 ∈ U := by
    intro p hp
    simp only [W, P, mem_filter, mem_product] at hp
    have h1 := mem_Icc.mp (hS hp.1.1.1)
    have h2 := mem_Icc.mp (hS hp.1.1.2)
    simp only [U, mem_sdiff, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hu : U.Nonempty := by
    obtain ⟨p, hp⟩ := hw
    exact ⟨_, maps p hp⟩
  have huc : U.card ≤ Q := by
    have := card_le_card (sdiff_subset : U ⊆ Icc 1 Q)
    simpa using this
  obtain ⟨d, hd, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hu
    ((Nat.mul_le_mul_right B huc).trans hcalc)
  have hd' := mem_sdiff.mp hd
  refine ⟨d, (mem_Icc.mp hd'.1).1, hd'.2, hc.trans ?_⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp ⊢
    refine ⟨hp.1.1.1.1, ?_⟩
    have he : p.1 + d = p.2 := by omega
    rw [he]
    exact hp.1.1.1.2
  · intro p hp q hq he
    simp only [mem_coe, mem_filter, W, P, mem_product] at hp hq
    apply Prod.ext <;> dsimp at * <;> omega

lemma u6_extend (Q u B : ℕ) (D S T : Finset ℕ)
    (hS : S ⊆ Icc (u + 1) (u + Q))
    (hsize : 4 * T.card + 4 ≤ S.card) (hB : 0 < B)
    (hpow : 4 * Q * B ≤ S.card ^ 2)
    (hinv : ∀ x ∈ S, x ∈ D ∧ (∀ d ∈ T, x + d ∈ D) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → x + a + b ∈ D)) :
    ∃ S' T' : Finset ℕ, S' ⊆ Icc (u + 1) (u + Q) ∧
      T'.card = T.card + 1 ∧ B ≤ S'.card ∧
      (∀ x ∈ S', x ∈ D ∧ (∀ d ∈ T', x + d ∈ D) ∧
        (∀ a ∈ T', ∀ b ∈ T', a ≠ b → x + a + b ∈ D)) := by
  classical
  obtain ⟨d, hd, hdt, hc⟩ := u6_difference Q u B S T hS hsize hB hpow
  refine ⟨S.filter (fun x => x + d ∈ S), insert d T,
    (filter_subset _ _).trans hS, card_insert_of_notMem hdt, hc, ?_⟩
  intro x hx
  obtain ⟨hx, hxd⟩ := mem_filter.mp hx
  obtain ⟨hxD, hsingle, hpair⟩ := hinv x hx
  obtain ⟨hxdD, hsingle', hpair'⟩ := hinv (x + d) hxd
  refine ⟨hxD, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxdD
    · exact hsingle a ha
  · intro a ha b hb hab
    by_cases had : a = d
    · subst a
      have hbT : b ∈ T := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact hsingle' b hbT
    · have haT : a ∈ T := (mem_insert.mp ha).resolve_left had
      by_cases hbd : b = d
      · subst b
        simpa only [Nat.add_right_comm] using hsingle' a haT
      · exact hpair a haT b ((mem_insert.mp hb).resolve_left hbd) hab

lemma u6_cube (H u : ℕ) (hH : H = 2 ^ 451) (D : Finset ℕ)
    (hD : D ⊆ Icc (u + 1) (u + H)) (hc : 2 ^ 446 ≤ D.card) :
    OMA.S_erdos_866.HasPairwiseSums 6 (D.image (fun x => 2 * x)) := by
  classical
  have h0 : ∀ x ∈ D, x ∈ D ∧ (∀ d ∈ (∅ : Finset ℕ), x + d ∈ D) ∧
      (∀ a ∈ (∅ : Finset ℕ), ∀ b ∈ (∅ : Finset ℕ), a ≠ b → x + a + b ∈ D) := by
    simp
  obtain ⟨S1, T1, hs1, ht1, hc1, h1⟩ :=
    u6_extend H u (2 ^ 439) D D (∅) hD
      (by simp only [card_empty]
          have hb : 4 ≤ (2 : ℕ) ^ 446 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 446 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 439 = ((2 : ℕ) ^ 446) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc 2) h0
  simp only [card_empty] at ht1
  obtain ⟨S2, T2, hs2, ht2, hc2, h2⟩ :=
    u6_extend H u (2 ^ 425) D S1 T1 hs1
      (by rw [ht1]
          have hb : 8 ≤ (2 : ℕ) ^ 439 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 439 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 425 = ((2 : ℕ) ^ 439) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc1 2) h1
  obtain ⟨S3, T3, hs3, ht3, hc3, h3⟩ :=
    u6_extend H u (2 ^ 397) D S2 T2 hs2
      (by rw [ht2, ht1]
          have hb : 12 ≤ (2 : ℕ) ^ 425 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 425 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 397 = ((2 : ℕ) ^ 425) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc2 2) h2
  obtain ⟨S4, T4, hs4, ht4, hc4, h4⟩ :=
    u6_extend H u (2 ^ 341) D S3 T3 hs3
      (by rw [ht3, ht2, ht1]
          have hb : 16 ≤ (2 : ℕ) ^ 397 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 397 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 341 = ((2 : ℕ) ^ 397) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc3 2) h3
  obtain ⟨S5, T5, hs5, ht5, hc5, h5⟩ :=
    u6_extend H u (2 ^ 229) D S4 T4 hs4
      (by rw [ht4, ht3, ht2, ht1]
          have hb : 20 ≤ (2 : ℕ) ^ 341 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 341 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 229 = ((2 : ℕ) ^ 341) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc4 2) h4
  obtain ⟨S6, T6, hs6, ht6, hc6, h6⟩ :=
    u6_extend H u (2 ^ 5) D S5 T5 hs5
      (by rw [ht5, ht4, ht3, ht2, ht1]
          have hb : 24 ≤ (2 : ℕ) ^ 229 := by
            have hh : (2 : ℕ) ^ 5 ≤ 2 ^ 229 := Nat.pow_le_pow_right (by omega) (by omega)
            norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl] at hh
            omega
          omega)
      (by positivity)
      (by have hb : 4 * H * 2 ^ 5 = ((2 : ℕ) ^ 229) ^ 2 := by
            rw [hH]
            change 2 ^ 2 * 2 ^ 451 * 2 ^ _ = (2 ^ _) ^ 2
            rw [← pow_add, ← pow_add, ← pow_mul]
          rw [hb]
          exact Nat.pow_le_pow_left hc5 2) h5
  have ht : T6.card = 6 := by omega
  obtain ⟨c, hcS⟩ := card_pos.mp (show 0 < S6.card by
    have : 0 < (2 : ℕ) ^ 5 := by positivity
    omega)
  have hcpos := (mem_Icc.mp (hs6 hcS)).1
  let d := T6.orderEmbOfFin ht
  have hd (i : Fin 6) : d i ∈ T6 := T6.orderEmbOfFin_mem ht i
  refine ⟨fun i => c + 2 * d i, ?_, ?_, ?_⟩
  · intro i j he
    apply d.injective
    dsimp at he
    omega
  · intro i
    dsimp
    omega
  · intro i j hij
    have hne : d i ≠ d j := fun he => (ne_of_lt hij) (d.injective he)
    have hm := (h6 c hcS).2.2 (d i) (hd i) (d j) (hd j) hne
    apply mem_image.mpr
    refine ⟨c + d i + d j, hm, ?_⟩
    dsimp
    ring

lemma u6_sparse (H : ℕ) (hH : H = 2 ^ 451) (E : Finset ℕ)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 (E.image (fun x => 2 * x))) :
    ∀ t u : ℕ, 32 * (E ∩ Icc (u + 1) (u + t)).card ≤ t + 32 * H := by
  classical
  have hHpos : 0 < H := by rw [hH]; positivity
  have hHB : 32 * (2 : ℕ) ^ 446 = H := by
    rw [hH]
    change 2 ^ 5 * 2 ^ 446 = (2 : ℕ) ^ 451
    rw [← pow_add]
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u
    by_cases ht : t < H
    · have hc := card_le_card (inter_subset_right : E ∩ Icc (u + 1) (u + t) ⊆ Icc (u + 1) (u + t))
      have he : (Icc (u + 1) (u + t)).card = t := by rw [Nat.card_Icc]; omega
      rw [he] at hc
      omega
    · have hb : 32 * (E ∩ Icc (u + 1) (u + H)).card ≤ H := by
        have hc : (E ∩ Icc (u + 1) (u + H)).card < 2 ^ 446 := by
          by_contra hh
          apply hn
          apply u6_mono (image_subset_image inter_subset_left)
          exact u6_cube H u hH _ inter_subset_right (by omega)
        omega
      have hi := ih (t - H) (by omega) (u + H)
      have he : E ∩ Icc (u + 1) (u + t) =
          (E ∩ Icc (u + 1) (u + H)) ∪
          (E ∩ Icc (u + H + 1) (u + H + (t - H))) := by
        ext x
        simp only [mem_inter, mem_union, mem_Icc]
        by_cases hx : x ∈ E <;> simp only [hx, true_and, false_and, false_or]
        have hqt : H ≤ t := Nat.le_of_not_gt ht
        have heqt : H + (t - H) = t := Nat.add_sub_of_le hqt
        omega
      rw [he]
      have hc := card_union_le (E ∩ Icc (u + 1) (u + H))
        (E ∩ Icc (u + H + 1) (u + H + (t - H)))
      omega

lemma u6_parity (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 (2 * N)) :
    A.card + (((range N).image (fun i => 2 * i + 1)) \ A).card =
      N + ((Icc 1 N).filter (fun e => 2 * e ∈ A)).card := by
  classical
  let O := (range N).image (fun i => 2 * i + 1)
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have he : A = (O ∩ A) ∪ E.image (fun e => 2 * e) := by
    ext x
    constructor
    · intro hx
      have hb := mem_Icc.mp (hA hx)
      by_cases hodd : x % 2 = 1
      · exact mem_union_left _ (mem_inter.mpr ⟨
          (OMA.R_erdos_866_R1.odd_image N x).mpr ⟨hb.1, hb.2, hodd⟩, hx⟩)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨x / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · convert hx using 1; omega
        · omega
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp he).2
  have hdis : Disjoint (O ∩ A) (E.image (fun e => 2 * e)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have ho := (OMA.R_erdos_866_R1.odd_image N x).mp (mem_inter.mp hx).1
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx'
    omega
  have hec : (E.image (fun e => 2 * e)).card = E.card :=
    card_image_of_injective _ (by intro a b h; dsimp at h; omega)
  have hc : A.card = (O ∩ A).card + E.card := by
    conv_lhs => rw [he]
    rw [card_union_of_disjoint hdis, hec]
  have ho : O.card = N := OMA.R_erdos_866_R1.odd_card N
  have hs := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card = N + E.card
  omega


lemma u6_append (r : ℕ) (A : Finset ℕ) (x : Fin r → ℕ)
    (hi : Function.Injective x) (hp : ∀ i, 0 < x i)
    (hs : ∀ i j, i ≠ j → x i + x j ∈ A)
    (y z : ℕ) (hy : 0 < y) (hz : 0 < z) (hyz : y ≠ z)
    (hcross : ∀ i, x i ≠ y ∧ x i ≠ z ∧ x i + y ∈ A ∧ x i + z ∈ A)
    (hsum : y + z ∈ A) : OMA.S_erdos_866.HasPairwiseSums (r + 2) A := by
  refine ⟨Fin.append x ![y, z], ?_, ?_, ?_⟩
  · intro i j he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at he
        exact congrArg (Fin.castAdd 2) (hi he)
      | right j =>
        fin_cases j <;> simp at he
        · exact ((hcross i).1 he).elim
        · exact ((hcross i).2.1 he).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i <;> simp at he
        · exact ((hcross j).1 he.symm).elim
        · exact ((hcross j).2.1 he.symm).elim
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using hp i
    | right i => fin_cases i <;> simpa
  · intro i j hij
    have hne := ne_of_lt hij
    clear hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact hs i j (fun he => hne (congrArg (Fin.castAdd 2) he))
      | right j =>
        fin_cases j
        · simpa using (hcross i).2.2.1
        · simpa using (hcross i).2.2.2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        fin_cases i
        · simpa [Nat.add_comm] using (hcross j).2.2.1
        · simpa [Nat.add_comm] using (hcross j).2.2.2
      | right j =>
        fin_cases i <;> fin_cases j <;> simp_all [Nat.add_comm]

lemma u6_complete (L m p : ℕ) (A : Finset ℕ)
    (hcenter : 2 * L ∈ A) 
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hmargin : 16 * m + 2 < L) (hpp : p < 2)
    (x : Fin 4 → ℕ) (hi : Function.Injective x)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, x i ≤ L - (16 * m + 2))
    (hpar : ∀ i, x i % 2 = p) (hs : ∀ i j, i ≠ j → x i + x j ∈ A) :
    OMA.S_erdos_866.HasPairwiseSums 6 A := by
  classical
  let M := ((range L).image (fun i => 2 * i + 1)) \ A
  let e := if (L + 1) % 2 = p then 2 else 1
  have he : 1 ≤ e ∧ e ≤ 2 ∧ (L + e) % 2 ≠ p := by
    dsimp [e]
    split_ifs <;> omega
  let P := (range ((8 * m + 1))).image (fun j => 2 * j + e)
  have hPc : P.card = (8 * m + 1) := by
    rw [card_image_of_injective _ (by intro a b heq; dsimp at heq; omega), card_range]
  have hP (d : ℕ) (hd : d ∈ P) : 1 ≤ d ∧ d ≤ (16 * m + 2) ∧ (L + d) % 2 ≠ p := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hj' := mem_range.mp hj
    omega
  let f : (Fin 4 × Fin 2) → ℕ → ℕ := fun v d =>
    if v.2 = 0 then x v.1 + (L - d) else x v.1 + (L + d)
  have hfb (v : Fin 4 × Fin 2) (d : ℕ) (hd : d ∈ P) :
      1 ≤ f v d ∧ f v d ≤ 2 * L ∧ f v d % 2 = 1 := by
    have hd' := hP d hd
    have hxp := hp v.1
    have hxb := hb v.1
    have hxp' := hpar v.1
    dsimp [f]
    split_ifs <;> omega
  have hfi (v : Fin 4 × Fin 2) : Set.InjOn (f v) ↑P := by
    intro d hd d' hd' heq
    have hd1 := hP d hd
    have hd2 := hP d' hd'
    dsimp [f] at heq
    split_ifs at heq <;> omega
  let Bad := (univ : Finset (Fin 4 × Fin 2)).biUnion
    (fun v => P.filter (fun d => f v d ∉ A))
  have hbad : Bad.card ≤ 8 * m := by
    calc
      Bad.card ≤ ∑ v : Fin 4 × Fin 2, (P.filter (fun d => f v d ∉ A)).card := card_biUnion_le
      _ ≤ ∑ _v : Fin 4 × Fin 2, M.card := by
        apply sum_le_sum
        intro v hv
        apply card_le_card_of_injOn (f v)
        · intro d hd
          obtain ⟨hd, hdn⟩ := mem_filter.mp hd
          exact mem_sdiff.mpr ⟨(OMA.R_erdos_866_R1.odd_image L _).mpr (hfb v d hd), hdn⟩
        · exact (hfi v).mono (filter_subset _ _)
      _ = 8 * M.card := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      _ ≤ 8 * m := Nat.mul_le_mul_left _ hm
  obtain ⟨d, hdP, hdB⟩ : ∃ d ∈ P, d ∉ Bad := by
    by_contra hn
    push Not at hn
    have hc := card_le_card hn
    omega
  have hd := hP d hdP
  have hgood (i : Fin 4) : x i + (L - d) ∈ A ∧ x i + (L + d) ∈ A := by
    constructor
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 0), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
    · by_contra hn
      apply hdB
      exact mem_biUnion.mpr ⟨(i, 1), mem_univ _, mem_filter.mpr ⟨hdP, by simpa [f] using hn⟩⟩
  apply u6_append 4 A x hi hp hs (L - d) (L + d) (by omega) (by omega) (by omega)
  · intro i
    have hpi := hpar i
    exact ⟨by omega, by omega, (hgood i).1, (hgood i).2⟩
  · convert hcenter using 1; omega

lemma u6_four (a b M : ℕ) (A : Finset ℕ) (p q r : ℕ × ℕ)
    (hleft : b + 1 ≤ 2 * a) (hright : 2 * b ≤ M + a)
    (hp : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ 2 * p.1 ∈ A ∧ 2 * p.2 ∈ A)
    (hq : a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ 2 * q.1 ∈ A ∧ 2 * q.2 ∈ A)
    (hr : a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b ∧ 2 * r.1 ∈ A ∧ 2 * r.2 ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hsq : p.1 + p.2 = q.1 + q.2) (hsr : p.1 + p.2 = r.1 + r.2) :
    ∃ w : Fin 4 → ℕ, Function.Injective w ∧ (∀ i, 0 < w i ∧ w i ≤ M) ∧
      (∀ i, w i % 2 = w 0 % 2) ∧ ∀ i j, i ≠ j → w i + w j ∈ A := by
  have hxq : p.1 ≠ q.1 := by
    intro he
    exact hpq (Prod.ext he (by omega))
  have hxr : p.1 ≠ r.1 := by
    intro he
    exact hpr (Prod.ext he (by omega))
  have hqr' : q.1 ≠ r.1 := by
    intro he
    exact hqr (Prod.ext he (by omega))
  let v : Fin 4 → ℤ := ![(p.1 : ℤ) + q.1 - r.1,
    (p.1 : ℤ) + r.1 - q.1, (q.1 : ℤ) + r.1 - p.1,
    (p.2 : ℤ) + q.2 - r.1]
  have hv : ∀ i, 0 < v i ∧ v i ≤ M := by
    intro i
    fin_cases i <;> simp [v] <;> omega
  let w : Fin 4 → ℕ := fun i => (v i).toNat
  have hw : ∀ i, (w i : ℤ) = v i := fun i => Int.toNat_of_nonneg (by have := hv i; omega)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i j he
    have hi := hw i
    have hj := hw j
    have he' : v i = v j := by omega
    fin_cases i <;> fin_cases j <;>
      simp [v] at he' ⊢ <;> first | rfl | omega
  · intro i
    have := hv i
    have := hw i
    omega
  · intro i
    have hi := hw i
    have h0 := hw 0
    fin_cases i <;> simp [v] at hi h0 ⊢ <;> omega
  · intro i j hij
    have hi := hw i
    have hj := hw j
    fin_cases i <;> fin_cases j <;>
      simp [v] at hi hj ⊢
    all_goals first
      | exact (hij rfl).elim
      | (convert hp.2.2.2.1 using 1; omega)
      | (convert hp.2.2.2.2 using 1; omega)
      | (convert hq.2.2.2.1 using 1; omega)
      | (convert hq.2.2.2.2 using 1; omega)
      | (convert hr.2.2.2.1 using 1; omega)
      | (convert hr.2.2.2.2 using 1; omega)

lemma u6_block (L m a b h : ℕ) (A F : Finset ℕ)
    (hcenter : 2 * L ∈ A)
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A)
    (hF : F ⊆ Icc a b) (hFA : ∀ x ∈ F, 2 * x ∈ A)
    (hlen : b + 1 = a + h) (hleft : b + 1 ≤ 2 * a)
    (hright : 2 * b ≤ L - (16 * m + 2) + a) :
    (F.card : ℝ) ≤ 3 * Real.sqrt h := by
  classical
  let P := (F ×ˢ F).filter (fun p => p.1 < p.2)
  have hfiber (S : ℕ) : (P.filter (fun p => p.1 + p.2 = S)).card ≤ 2 := by
    by_contra hc
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (by omega :
      2 < (P.filter (fun p => p.1 + p.2 = S)).card)
    simp only [P, mem_filter, mem_product] at hp hq hr
    have hh (v : ℕ × ℕ) (hv : (v.1 ∈ F ∧ v.2 ∈ F) ∧ v.1 < v.2) :
        a ≤ v.1 ∧ v.1 < v.2 ∧ v.2 ≤ b ∧ 2 * v.1 ∈ A ∧ 2 * v.2 ∈ A :=
      ⟨(mem_Icc.mp (hF hv.1.1)).1, hv.2, (mem_Icc.mp (hF hv.1.2)).2,
        hFA _ hv.1.1, hFA _ hv.1.2⟩
    obtain ⟨w, hi, hb, hpar, hs⟩ := u6_four a b (L - (16 * m + 2)) A p q r
      hleft hright (hh p hp.1) (hh q hq.1) (hh r hr.1) hpq hpr hqr
      (by omega) (by omega)
    have hmargin : 16 * m + 2 < L := by have := hb 0; omega
    exact hn (u6_complete L m (w 0 % 2) A hcenter hm hmargin
      (Nat.mod_lt _ (by omega)) w hi (fun i => (hb i).1) (fun i => (hb i).2) hpar hs)
  have hc : P.card ≤ 4 * h := by
    have he := card_le_mul_card_image_of_maps_to
      (f := fun p : ℕ × ℕ => p.1 + p.2) (s := P)
      (t := Icc (2 * a) (2 * b)) (fun p hp => ?_) 2 (fun S _ => hfiber S)
    · have hi : (Icc (2 * a) (2 * b)).card ≤ 2 * h := by
        rw [Nat.card_Icc]
        omega
      exact he.trans (by omega)
    · simp only [P, mem_filter, mem_product] at hp
      have hx := mem_Icc.mp (hF hp.1.1)
      have hy := mem_Icc.mp (hF hp.1.2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have ht : F.card ≤ h := by
    have hh := card_le_card hF
    rw [Nat.card_Icc] at hh
    omega
  have hpairs : F.card * F.card ≤ 2 * P.card + F.card := by
    have he : P.card = F.card * (F.card - 1) / 2 := by
      dsimp [P]
      rw [card_product_filter_lt, Nat.choose_two_right]
    have hp := Nat.mod_lt (F.card * (F.card - 1)) (by omega : 0 < 2)
    by_cases hz : F.card = 0
    · simp [hz]
    · have hs : F.card - 1 + 1 = F.card := by omega
      have hev : 2 ∣ F.card * (F.card - 1) := (Nat.even_mul_pred_self _).two_dvd
      have he2 := Nat.div_mul_cancel hev
      nlinarith
  have hsq : F.card ^ 2 ≤ 9 * h := by nlinarith
  have hsqR : (F.card : ℝ) ^ 2 ≤ 9 * (h : ℝ) := by exact_mod_cast hsq
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ h by positivity)
  have hsqrt0 := Real.sqrt_nonneg (h : ℝ)
  nlinarith
lemma u6_dyadic_cover (M J z : ℕ) (hJ : M < 2 ^ (J + 1))
    (hz : 2 ≤ z ∧ z < M) :
    ∃ j ≤ J, ∃ q ∈ ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ),
      1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M ∧
        z ∈ Icc (q * 2 ^ j + 1) ((q + 1) * 2 ^ j) := by
  classical
  let D := (range (J + 1)).filter (fun j =>
    1 ≤ (z - 1) / 2 ^ j ∧ ((z - 1) / 2 ^ j + 2) * 2 ^ j ≤ M)
  have h0 : 0 ∈ D := by
    simp only [D, mem_filter, mem_range, pow_zero, Nat.div_one, mul_one]
    omega
  let j := D.max' ⟨0, h0⟩
  have hjD : j ∈ D := D.max'_mem ⟨0, h0⟩
  have hj := mem_filter.mp hjD
  have hjJ : j ≤ J := by have := mem_range.mp hj.1; omega
  let q := (z - 1) / 2 ^ j
  have hq : 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M := hj.2
  have hpow : 0 < (2 : ℕ) ^ j := by positivity
  have hparent : ¬ (1 ≤ q / 2 ∧ (q / 2 + 2) * 2 ^ (j + 1) ≤ M) := by
    rintro ⟨hp1, hp2⟩
    have hjlt : j < J := by
      by_contra hn
      have he : j = J := by omega
      have hh : 2 ^ (j + 1) ≤ (q / 2 + 2) * 2 ^ (j + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (j + 1)) (show 1 ≤ q / 2 + 2 by omega)
      rw [he] at hp2 hh
      omega
    have heq : (z - 1) / 2 ^ (j + 1) = q / 2 := by
      dsimp [q]
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hnext : j + 1 ∈ D := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega), by rw [heq]; exact ⟨hp1, hp2⟩⟩
    have hh := D.le_max' (j + 1) hnext
    change j + 1 ≤ j at hh
    omega
  have hqset : q ∈ ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ) := by
    have he : q + 2 ≤ M / 2 ^ j := (Nat.le_div_iff_mul_le hpow).mpr hq.2
    have hfail : ¬ (1 ≤ q / 2 ∧ 2 * (q / 2 + 2) ≤ M / 2 ^ j) := by
      rintro ⟨ha, hb⟩
      apply hparent
      refine ⟨ha, ?_⟩
      have hh := (Nat.le_div_iff_mul_le hpow).mp hb
      rw [pow_succ]
      nlinarith
    simp only [mem_insert, mem_singleton]
    omega
  refine ⟨j, hjJ, q, hqset, hq.1, hq.2, ?_⟩
  have hlo : q * 2 ^ j ≤ z - 1 := Nat.div_mul_le_self _ _
  have hhi : z - 1 < (q + 1) * 2 ^ j :=
    (Nat.div_lt_iff_lt_mul hpow).mp (show (z - 1) / 2 ^ j < q + 1 by omega)
  exact mem_Icc.mpr ⟨by omega, by omega⟩

lemma u6_sqrt_sum (J : ℕ) :
    (∑ j ∈ range (J + 1), Real.sqrt (↑((2 : ℕ) ^ j) : ℝ)) ≤
      4 * Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have he : Real.sqrt (↑((2 : ℕ) ^ (J + 1)) : ℝ) =
        Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) * Real.sqrt 2 := by
      rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      norm_num
    have hr : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hpos := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (↑((2 : ℕ) ^ J) : ℝ))
    rw [he]
    nlinarith

lemma u6_middle (L m M : ℕ) (A E : Finset ℕ)
    (hcenter : 2 * L ∈ A)
    (hm : (((range L).image (fun i => 2 * i + 1)) \ A).card ≤ m)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A)
    (hEA : ∀ e ∈ E, 2 * e ∈ A)
    (hM : 2 ≤ M) (hML : M ≤ L - (16 * m + 2)) :
    ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ 36 * Real.sqrt M := by
  classical
  let J := Nat.log 2 M
  have hJ : M < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega) M
  have hpowJ : 2 ^ J ≤ M := Nat.pow_log_le_self 2 (by omega)
  let B : ℕ → Finset ℕ := fun j =>
    ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ).filter
      (fun q => 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M)
  let F : ℕ → ℕ → Finset ℕ := fun j q => E ∩ Icc (q * 2 ^ j + 1) ((q + 1) * 2 ^ j)
  have hBc (j : ℕ) : (B j).card ≤ 3 := by
    have hh := card_le_card (filter_subset (fun q => 1 ≤ q ∧ (q + 2) * 2 ^ j ≤ M)
      ({1, M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ))
    have hh' := card_insert_le 1 ({M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ)
    have hh'' : ({M / 2 ^ j - 3, M / 2 ^ j - 2} : Finset ℕ).card ≤ 2 := card_le_two
    change (B j).card ≤ _ at hh
    omega
  have hF (j q : ℕ) (hq : q ∈ B j) : ((F j q).card : ℝ) ≤ 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
    have hqe := (mem_filter.mp hq).2
    have hp : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
    apply u6_block L m (q * 2 ^ j + 1) ((q + 1) * 2 ^ j) (2 ^ j)
      A (F j q) hcenter hm hn inter_subset_right
      (fun x hx => hEA x (mem_inter.mp hx).1)
    · ring
    · nlinarith
    · nlinarith
  have hcover : E ∩ Icc 2 (M - 1) ⊆
      (range (J + 1)).biUnion (fun j => (B j).biUnion (F j)) := by
    intro z hz
    obtain ⟨hzE, hzI⟩ := mem_inter.mp hz
    obtain ⟨j, hj, q, hq, hq1, hq2, hzq⟩ := u6_dyadic_cover M J z hJ
      (by have := mem_Icc.mp hzI; omega)
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by omega), mem_biUnion.mpr ⟨q, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨hq, hq1, hq2⟩
    · exact mem_inter.mpr ⟨hzE, hzq⟩
  have hcard : (E ∩ Icc 2 (M - 1)).card ≤ ∑ j ∈ range (J + 1), ∑ q ∈ B j, (F j q).card := by
    calc
      _ ≤ ((range (J + 1)).biUnion (fun j => (B j).biUnion (F j))).card := card_le_card hcover
      _ ≤ ∑ j ∈ range (J + 1), ((B j).biUnion (F j)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum (fun j _ => card_biUnion_le)
  calc
    ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ ∑ j ∈ range (J + 1), ∑ q ∈ B j, ((F j q).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ j ∈ range (J + 1), 9 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _q ∈ B j, 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := sum_le_sum (fun q hq => hF j q hq)
        _ = ((B j).card : ℝ) * (3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ)) := by simp
        _ ≤ 9 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by
          have hc : ((B j).card : ℝ) ≤ 3 := by exact_mod_cast hBc j
          have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3 * Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) by positivity)
          nlinarith
    _ = 9 * ∑ j ∈ range (J + 1), Real.sqrt (↑((2 : ℕ) ^ j) : ℝ) := by rw [mul_sum]
    _ ≤ 36 * Real.sqrt (↑((2 : ℕ) ^ J) : ℝ) := by have := u6_sqrt_sum J; linarith
    _ ≤ 36 * Real.sqrt M := by
      have hh := Real.sqrt_le_sqrt (show (↑((2 : ℕ) ^ J) : ℝ) ≤ M by exact_mod_cast hpowJ)
      linarith
lemma u6_endpoint (H L : ℕ) (hH : H = 2 ^ 451) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (2 * L)) (hcenter : 2 * L ∈ A)
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A) :
    (A.card : ℝ) ≤ L + 36 * Real.sqrt L + H + 2 := by
  classical
  let E := (Icc 1 L).filter (fun e => 2 * e ∈ A)
  let m := (((range L).image (fun i => 2 * i + 1)) \ A).card
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ L ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 6 (E.image (fun e => 2 * e)) := by
    intro hh
    apply hn (u6_mono ?_ hh)
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hE e he).2.2
  have hsparse := u6_sparse H hH E hfree
  have hpar : A.card + m = L + E.card := u6_parity L A hA
  have hparR : (A.card : ℝ) + m = L + E.card := by exact_mod_cast hpar
  have hmR : (0 : ℝ) ≤ m := by positivity
  have hsqrt := Real.sqrt_nonneg (L : ℝ)
  by_cases hsmall : L ≤ 16 * m + 3
  · have he : E ∩ Icc 1 L = E := inter_eq_left.mpr (filter_subset _ _)
    have hs := hsparse L 0
    simp only [zero_add, he] at hs
    have hsR : (32 : ℝ) * E.card ≤ L + 32 * H := by exact_mod_cast hs
    have hhR : (L : ℝ) ≤ 16 * m + 3 := by exact_mod_cast hsmall
    linarith
  · let M := L - (16 * m + 2)
    have hM : 2 ≤ M := by dsimp [M]; omega
    have hML : M ≤ L := Nat.sub_le _ _
    have hmid := u6_middle L m M A E hcenter (le_refl _) hn
      (fun e he => (hE e he).2.2) hM (le_refl _)
    have hmidL : ((E ∩ Icc 2 (M - 1)).card : ℝ) ≤ 36 * Real.sqrt L := by
      have hh := Real.sqrt_le_sqrt (show (M : ℝ) ≤ L by exact_mod_cast hML)
      linarith
    have htail : 32 * (E ∩ Icc M L).card ≤ 16 * m + 3 + 32 * H := by
      have hh := hsparse (16 * m + 3) (M - 1)
      have h1 : M - 1 + 1 = M := by omega
      have h2 : M - 1 + (16 * m + 3) = L := by dsimp [M]; omega
      rwa [h1, h2] at hh
    have hcover : E ⊆ ({1} ∪ (E ∩ Icc 2 (M - 1))) ∪ (E ∩ Icc M L) := by
      intro e he
      have hb := hE e he
      simp only [mem_union, mem_singleton, mem_inter, mem_Icc]
      by_cases h1 : e = 1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : e < M
        · exact Or.inl (Or.inr ⟨he, by omega, by omega⟩)
        · exact Or.inr ⟨he, by omega, hb.2.1⟩
    have hc : E.card ≤ 1 + (E ∩ Icc 2 (M - 1)).card + (E ∩ Icc M L).card := by
      have h0 := card_le_card hcover
      have h1 := card_union_le ({1} ∪ (E ∩ Icc 2 (M - 1))) (E ∩ Icc M L)
      have h2 := card_union_le ({1} : Finset ℕ) (E ∩ Icc 2 (M - 1))
      simp only [card_singleton] at h2
      omega
    have hcR : (E.card : ℝ) ≤ 1 + (E ∩ Icc 2 (M - 1)).card + (E ∩ Icc M L).card := by
      exact_mod_cast hc
    have htR : (32 : ℝ) * (E ∩ Icc M L).card ≤ 16 * m + 3 + 32 * H := by
      exact_mod_cast htail
    linarith

lemma u6_all_sets (H N : ℕ) (hH : H = 2 ^ 451) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 (2 * N))
    (hn : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A) :
    (A.card : ℝ) ≤ N + 36 * Real.sqrt N + H + 2 := by
  classical
  let E := (Icc 1 N).filter (fun e => 2 * e ∈ A)
  have hE (e : ℕ) (he : e ∈ E) : 1 ≤ e ∧ e ≤ N ∧ 2 * e ∈ A := by
    obtain ⟨he, heA⟩ := mem_filter.mp he
    exact ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2, heA⟩
  by_cases hne : E.Nonempty
  · let L := E.max' hne
    have hLE : L ∈ E := E.max'_mem hne
    have hL := hE L hLE
    let A0 := A ∩ Icc 1 (2 * L)
    have hA0 : A0 ⊆ Icc 1 (2 * L) := inter_subset_right
    have hcenter : 2 * L ∈ A0 := mem_inter.mpr ⟨hL.2.2, mem_Icc.mpr ⟨by omega, le_refl _⟩⟩
    have hfree : ¬ OMA.S_erdos_866.HasPairwiseSums 6 A0 :=
      fun hh => hn (u6_mono inter_subset_left hh)
    have he := u6_endpoint H L hH A0 hA0 hcenter hfree
    have htail (x : ℕ) (hx : x ∈ A \ A0) : 2 * L < x ∧ x ≤ 2 * N ∧ x % 2 = 1 := by
      obtain ⟨hxA, hx0⟩ := mem_sdiff.mp hx
      have hxB := mem_Icc.mp (hA hxA)
      have hxL : 2 * L < x := by
        by_contra hh
        exact hx0 (mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨hxB.1, by omega⟩⟩)
      refine ⟨hxL, hxB.2, ?_⟩
      by_contra hh
      have hev : 2 * (x / 2) = x := by omega
      have hxE : x / 2 ∈ E := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [hev]⟩
      have hmax : x / 2 ≤ L := E.le_max' _ hxE
      omega
    have htc : (A \ A0).card ≤ N - L := by
      have hh := card_le_card_of_injOn (s := A \ A0) (t := Ico L N) (fun x : ℕ => x / 2) ?_ ?_
      · simpa only [Nat.card_Ico] using hh
      · intro x hx
        have hb := htail x hx
        change x / 2 ∈ Ico L N
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro x hx y hy heq
        have hb := htail x hx
        have hb' := htail y hy
        dsimp at heq
        omega
    have hsplit : (A \ A0).card + A0.card = A.card := card_sdiff_add_card_eq_card inter_subset_left
    have hc : A.card + L ≤ A0.card + N := by omega
    have hcR : (A.card : ℝ) + L ≤ A0.card + N := by exact_mod_cast hc
    have hsqrt := Real.sqrt_le_sqrt (show (L : ℝ) ≤ N by exact_mod_cast hL.2.1)
    linarith
  · have he : E = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hp := u6_parity N A hA
    change A.card + _ = N + E.card at hp
    rw [he, card_empty, add_zero] at hp
    have hc : (A.card : ℝ) ≤ N := by exact_mod_cast (show A.card ≤ N by omega)
    have hsqrt := Real.sqrt_nonneg (N : ℝ)
    have hHr : (0 : ℝ) ≤ H := by positivity
    linarith

lemma u6_bound (H N : ℕ) (hH : H = 2 ^ 451) (hN : 1 ≤ N) :
    (OMA.S_erdos_866.g 6 N : ℝ) ≤ (H + 39 : ℝ) * Real.sqrt N := by
  let G := ⌊36 * Real.sqrt (N : ℝ)⌋₊ + H + 3
  have hthreshold : OMA.S_erdos_866.IsThreshold 6 N G := by
    intro A hA hc
    by_contra hn
    have hb := u6_all_sets H N hH A hA hn
    have hcR : (N : ℝ) + G ≤ A.card := by exact_mod_cast hc
    have hf := Nat.lt_floor_add_one (36 * Real.sqrt (N : ℝ))
    have hG : (G : ℝ) = (⌊36 * Real.sqrt (N : ℝ)⌋₊ : ℝ) + H + 3 := by
      dsimp [G]
      push_cast
      rfl
    rw [hG] at hcR
    linarith
  have hg : OMA.S_erdos_866.g 6 N ≤ G := Nat.sInf_le hthreshold
  have hgR : (OMA.S_erdos_866.g 6 N : ℝ) ≤ G := by exact_mod_cast hg
  have hf := Nat.floor_le (show 0 ≤ 36 * Real.sqrt (N : ℝ) by positivity)
  have hG : (G : ℝ) = (⌊36 * Real.sqrt (N : ℝ)⌋₊ : ℝ) + H + 3 := by
    dsimp [G]
    push_cast
    rfl
  rw [hG] at hgR
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by
    have hh := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    simpa using hh
  have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ H + 3 by positivity)
  nlinarith

theorem OMA.solution : OMA.R_erdos_866_R1.H3 := by
  apply Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ 451 + 39)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hh := u6_bound (2 ^ 451) N rfl hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ OMA.S_erdos_866.g 6 N by positivity),
    Nat.cast_pow, Nat.cast_ofNat] using hh
