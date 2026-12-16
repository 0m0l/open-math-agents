import OMAReductions.R_Erdos887_erdos_887_parts_ii_R2

/-!
步骤 Erdos887.erdos_887.parts.ii.R2.H1 的形式化证明：
对大于 √n 的因子 d 与 e = n / d，利用 (d + e - 2√n) * d = (d - √n)^2 < C^2 * √n < C^2 * d
得到 d + e 与 ⌊2√n⌋₊ 的差值落在有界范围 [0, ⌈C^2⌉₊ + 1] 内，且不同 d 给出不同的和；
再对有界范围内的所有 7 元子集应用抽屉原理即可得到固定偏移序列 z。
-/

open Filter Finset Real

private lemma eventually_ball_finset {α β : Type*} {f : Filter α} (s : Finset β)
    {p : β → α → Prop} (h : ∀ b ∈ s, ∀ᶠ x in f, p b x) :
    ∀ᶠ x in f, ∀ b ∈ s, p b x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ => by simp
  | insert a s _ ih =>
    have ha' : ∀ᶠ x in f, p a x := h a (Finset.mem_insert_self a s)
    have hs' : ∀ᶠ x in f, ∀ b ∈ s, p b x :=
      ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    filter_upwards [ha', hs'] with x hxa hxs b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hxa
    · exact hxs b hb'

private lemma exists_frequently_of_frequently_exists_mem {α β : Type*}
    {f : Filter α} {s : Finset β} {p : β → α → Prop}
    (h : ∃ᶠ x in f, ∃ b ∈ s, p b x) :
    ∃ b ∈ s, ∃ᶠ x in f, p b x := by
  by_contra hnot
  push Not at hnot
  have hev : ∀ᶠ x in f, ∀ b ∈ s, ¬ p b x :=
    eventually_ball_finset s hnot
  exact h (hev.mono fun x hx ⟨b, hb, hpb⟩ => hx b hb hpb)

private lemma upper_divisor_sum_lt {n d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : √(n : ℝ) < (d₁ : ℝ)) (hd₂ : √(n : ℝ) < (d₂ : ℝ))
    (he₁ : d₁ * e₁ = n) (he₂ : d₂ * e₂ = n) (hlt : d₁ < d₂) :
    d₁ + e₁ < d₂ + e₂ := by
  have hsq_nonneg : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hd₁_pos : 0 < (d₁ : ℝ) := lt_of_le_of_lt hsq_nonneg hd₁
  have hd₂_pos : 0 < (d₂ : ℝ) := lt_of_le_of_lt hsq_nonneg hd₂
  have hn_lt : (n : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by
    have hmul : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    nlinarith
  have he₁_r : (d₁ : ℝ) * (e₁ : ℝ) = (n : ℝ) := by exact_mod_cast he₁
  have he₂_r : (d₂ : ℝ) * (e₂ : ℝ) = (n : ℝ) := by exact_mod_cast he₂
  have hlt_r : (d₁ : ℝ) < (d₂ : ℝ) := by exact_mod_cast hlt
  have hprod :
      ((d₂ : ℝ) + (e₂ : ℝ) - ((d₁ : ℝ) + (e₁ : ℝ))) * ((d₁ : ℝ) * (d₂ : ℝ)) =
        ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) := by
    calc ((d₂ : ℝ) + (e₂ : ℝ) - ((d₁ : ℝ) + (e₁ : ℝ))) * ((d₁ : ℝ) * (d₂ : ℝ))
        = (d₁ : ℝ) * (d₂ : ℝ) ^ 2 + (d₁ : ℝ) * ((d₂ : ℝ) * (e₂ : ℝ)) -
            (d₁ : ℝ) ^ 2 * (d₂ : ℝ) - (d₂ : ℝ) * ((d₁ : ℝ) * (e₁ : ℝ)) := by ring
      _ = (d₁ : ℝ) * (d₂ : ℝ) ^ 2 + (d₁ : ℝ) * (n : ℝ) -
            (d₁ : ℝ) ^ 2 * (d₂ : ℝ) - (d₂ : ℝ) * (n : ℝ) := by rw [he₁_r, he₂_r]
      _ = ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) := by ring
  have hpos_rhs : 0 < ((d₂ : ℝ) - (d₁ : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) - (n : ℝ)) :=
    mul_pos (sub_pos.mpr hlt_r) (sub_pos.mpr hn_lt)
  have hsum_lt_r : (d₁ : ℝ) + (e₁ : ℝ) < (d₂ : ℝ) + (e₂ : ℝ) := by
    nlinarith [mul_pos hd₁_pos hd₂_pos]
  exact_mod_cast hsum_lt_r

theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R2.H1 := by
  intro C hC hmany
  let M : ℕ := ⌈C ^ 2⌉₊ + 1
  let F : Finset (Finset ℕ) := (Finset.range (M + 1)).powersetCard 7
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ Z ∈ F,
      ∃ h : ℕ, ∀ m ∈ Z, ∃ d e : ℕ, n = d * e ∧ d + e = h + m := by
    refine hmany.mono fun n hn => ?_
    let S : Finset ℕ := (Ioo ⌊√(n : ℝ)⌋₊ ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊).filter (· ∣ n)
    have hS7 : 7 ≤ S.card := Nat.succ_le_of_lt hn
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS7
    let h : ℕ := ⌊2 * √(n : ℝ)⌋₊
    let g : ℕ → ℕ := fun d => d + n / d - h
    have hprop : ∀ d ∈ S, √(n : ℝ) < (d : ℝ) ∧ d * (n / d) = n ∧
        h ≤ d + n / d ∧ g d < M + 1 := by
      intro d hdS
      have hd_Ioo := (Finset.mem_filter.mp hdS).1
      have hd_dvd := (Finset.mem_filter.mp hdS).2
      have hlo : ⌊√(n : ℝ)⌋₊ < d := (Finset.mem_Ioo.mp hd_Ioo).1
      have hhi : d < ⌈√(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ := (Finset.mem_Ioo.mp hd_Ioo).2
      have hsq_lt : √(n : ℝ) < (d : ℝ) := Nat.lt_of_floor_lt hlo
      have hd_lt : (d : ℝ) < √(n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4) := Nat.lt_ceil.mp hhi
      have hde : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hde_r : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hde
      have hsq_sq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hq_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = √(n : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
        norm_num
      have halg : (d : ℝ) * ((d : ℝ) + ((n / d : ℕ) : ℝ) - 2 * √(n : ℝ)) =
          ((d : ℝ) - √(n : ℝ)) ^ 2 := by
        calc (d : ℝ) * ((d : ℝ) + ((n / d : ℕ) : ℝ) - 2 * √(n : ℝ))
            = (d : ℝ) ^ 2 + (d : ℝ) * ((n / d : ℕ) : ℝ) - 2 * (d : ℝ) * √(n : ℝ) := by ring
          _ = (d : ℝ) ^ 2 + (√(n : ℝ)) ^ 2 - 2 * (d : ℝ) * √(n : ℝ) := by rw [hde_r, hsq_sq]
          _ = ((d : ℝ) - √(n : ℝ)) ^ 2 := by ring
      have hd_pos : 0 < (d : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hsq_lt
      have hdiff_pos : 0 < (d : ℝ) - √(n : ℝ) := sub_pos.mpr hsq_lt
      have hdiff_lt : (d : ℝ) - √(n : ℝ) < C * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have hsq_pos : 0 < ((d : ℝ) - √(n : ℝ)) ^ 2 := sq_pos_of_pos hdiff_pos
      have hgt_two : 2 * √(n : ℝ) < (d : ℝ) + ((n / d : ℕ) : ℝ) := by nlinarith
      have hsq_bound : ((d : ℝ) - √(n : ℝ)) ^ 2 < C ^ 2 * √(n : ℝ) := by
        calc ((d : ℝ) - √(n : ℝ)) ^ 2
            < (C * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
          _ = C ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
          _ = C ^ 2 * √(n : ℝ) := by rw [hq_sq]
      have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
      have hprod_lt : (d : ℝ) * ((d : ℝ) + ((n / d : ℕ) : ℝ) - 2 * √(n : ℝ)) < (d : ℝ) * C ^ 2 := by
        have h1 : C ^ 2 * √(n : ℝ) < C ^ 2 * (d : ℝ) := mul_lt_mul_of_pos_left hsq_lt hC2_pos
        linarith
      have hlt_upper : (d : ℝ) + ((n / d : ℕ) : ℝ) < 2 * √(n : ℝ) + C ^ 2 := by nlinarith
      have hh_le : (h : ℝ) ≤ 2 * √(n : ℝ) := Nat.floor_le (by positivity)
      have hh_lt : 2 * √(n : ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle_sum : h ≤ d + n / d := by
        have hlt_cast : (h : ℝ) < ((d + n / d : ℕ) : ℝ) := by
          push_cast
          linarith
        exact le_of_lt (Nat.cast_lt.mp hlt_cast)
      have hsum_lt : d + n / d < h + M := by
        have hceil : C ^ 2 ≤ (⌈C ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hlt_cast : ((d + n / d : ℕ) : ℝ) < ((h + M : ℕ) : ℝ) := by
          dsimp only [M]
          push_cast
          linarith
        exact Nat.cast_lt.mp hlt_cast
      refine ⟨hsq_lt, hde, hle_sum, ?_⟩
      dsimp only [g]
      omega
    have hinj : Set.InjOn g (T : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      obtain ⟨hsq₁, hde₁, hle₁, _⟩ := hprop d₁ (hTS hd₁)
      obtain ⟨hsq₂, hde₂, hle₂, _⟩ := hprop d₂ (hTS hd₂)
      have hsum_eq : d₁ + n / d₁ = d₂ + n / d₂ := by
        dsimp only [g] at hEq
        omega
      rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
      · exfalso
        exact (ne_of_lt (upper_divisor_sum_lt hsq₁ hsq₂ hde₁ hde₂ hlt)) hsum_eq
      · rfl
      · exfalso
        exact (ne_of_lt (upper_divisor_sum_lt hsq₂ hsq₁ hde₂ hde₁ hgt)) hsum_eq.symm
    let Z : Finset ℕ := T.image g
    have hZ_sub : Z ⊆ Finset.range (M + 1) := by
      intro m hm
      obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (hprop d (hTS hdT)).2.2.2
    have hZ_card : Z.card = 7 := by
      rw [Finset.card_image_of_injOn hinj, hTcard]
    refine ⟨Z, Finset.mem_powersetCard.mpr ⟨hZ_sub, hZ_card⟩, h, ?_⟩
    intro m hm
    obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, hde, hle, _⟩ := hprop d (hTS hdT)
    refine ⟨d, n / d, hde.symm, ?_⟩
    dsimp only [g]
    omega
  obtain ⟨Z, hZF, hZfreq⟩ := exists_frequently_of_frequently_exists_mem hfreq
  have hZcard : Z.card = 7 := (Finset.mem_powersetCard.mp hZF).2
  refine ⟨Z.orderEmbOfFin hZcard, (Z.orderEmbOfFin hZcard).strictMono, ?_⟩
  refine hZfreq.mono fun n ⟨h, hh⟩ => ⟨h, fun i => ?_⟩
  exact hh (Z.orderEmbOfFin hZcard i) (Z.orderEmbOfFin_mem hZcard i)
