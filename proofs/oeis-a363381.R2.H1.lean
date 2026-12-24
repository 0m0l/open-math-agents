import OMAReductions.R_oeis_a363381_R2

-- Proof of oeis-a363381.R2.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a363381_R2_H1

open OMA.S_oeis_a363381

private def l1dist (c1 c2 : Cell) : ℤ := |c1.1 - c2.1| + |c1.2 - c2.2|

private lemma l1dist_move (m : Motion) (v c1 c2 : Cell) :
    l1dist (m.move c1 + v) (m.move c2 + v) = l1dist c1 c2 := by
  have hneg : ∀ a b : ℤ, |-a - -b| = |a - b| := fun a b => by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  cases m with
  | mk sw nx ny =>
    cases sw <;> cases nx <;> cases ny <;>
      simp only [l1dist, Motion.move, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub,
        Bool.false_eq_true, ↓reduceIte, hneg] <;> ring

private lemma mem_board_iff {n : ℕ} {c : Cell} :
    c ∈ board n ↔ 0 ≤ c.1 ∧ c.1 < (n : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (n : ℤ) := by
  unfold board
  rw [Finset.product_eq_sprod]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨Nat.cast_nonneg x, by dsimp; exact_mod_cast hx, Nat.cast_nonneg y, by dsimp; exact_mod_cast hy⟩
  · rintro ⟨hx0, hxn, hy0, hyn⟩
    refine ⟨⟨c.1.toNat, c.2.toNat⟩, ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · ext <;> dsimp <;> omega

private def bar (n : ℕ) : Finset Cell :=
  (Finset.range n).image (fun x : ℕ => ((x : ℤ), (0 : ℤ)))

private lemma bar_isPattern {n : ℕ} (hn : 1 ≤ n) : IsPattern n (bar n) := by
  have hinj : Function.Injective (fun x : ℕ => ((x : ℤ), (0 : ℤ))) := fun x y h => by
    have := congrArg Prod.fst h
    exact Nat.cast_injective this
  refine ⟨?_, ?_, fun _ => ⟨false, false, false⟩, fun j => ((0 : ℤ), (j.val : ℤ)), ?_, ?_, ?_⟩
  · rw [bar, Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro c hc
    rw [bar, Finset.mem_image] at hc
    rcases hc with ⟨x, hx, rfl⟩
    rw [Finset.mem_range] at hx
    rw [mem_board_iff]
    exact ⟨Nat.cast_nonneg x, by omega, le_rfl, by omega⟩
  · intro j c hc
    rw [copy, Finset.mem_image] at hc
    rcases hc with ⟨p, hp, rfl⟩
    rw [bar, Finset.mem_image] at hp
    rcases hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_range] at hx
    rw [mem_board_iff]
    simp only [Motion.move, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    exact ⟨Nat.cast_nonneg x, by omega, Nat.cast_nonneg j.val, by exact_mod_cast j.isLt⟩
  · intro j j' hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_inter, copy, copy, Finset.mem_image, Finset.mem_image] at hc
    rcases hc with ⟨⟨p, hp, hpeq⟩, ⟨q, hq, hqeq⟩⟩
    rw [bar, Finset.mem_image] at hp hq
    rcases hp with ⟨x, _, rfl⟩
    rcases hq with ⟨y, _, rfl⟩
    have h2 := congrArg Prod.snd (hpeq.trans hqeq.symm)
    simp only [Motion.move, Bool.false_eq_true, ↓reduceIte, Prod.snd_add, zero_add] at h2
    exact hne (Fin.ext (Nat.cast_injective h2))
  · intro c hc
    rw [mem_board_iff] at hc
    refine ⟨⟨c.2.toNat, by omega⟩, ?_⟩
    rw [copy, Finset.mem_image]
    refine ⟨((c.1.toNat : ℤ), (0 : ℤ)), ?_, ?_⟩
    · rw [bar, Finset.mem_image]
      exact ⟨c.1.toNat, Finset.mem_range.mpr (by omega), rfl⟩
    · simp only [Motion.move, Bool.false_eq_true, ↓reduceIte]
      ext <;> dsimp <;> omega

private def rect (a b : ℕ) : Finset Cell :=
  ((Finset.range a) ×ˢ (Finset.range b)).image (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))

private lemma rect_isPattern {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hnab : a * b = n) :
    IsPattern n (rect a b) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := fun p q h => by
    exact Prod.ext (Nat.cast_injective (congrArg Prod.fst h)) (Nat.cast_injective (congrArg Prod.snd h))
  refine ⟨?_, ?_, fun _ => ⟨false, false, false⟩,
      fun j => ((((j.val / a) * a : ℕ) : ℤ), (((j.val % a) * b : ℕ) : ℤ)), ?_, ?_, ?_⟩
  · rw [rect, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range,
      Finset.card_range, hnab]
  · intro c hc
    rw [rect, Finset.mem_image] at hc
    rcases hc with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    rw [mem_board_iff]
    refine ⟨Nat.cast_nonneg x, ?_, Nat.cast_nonneg y, ?_⟩
    · have : x < a * b := lt_of_lt_of_le hxy.1 (Nat.le_mul_of_pos_right a hb)
      omega
    · have : y < a * b := lt_of_lt_of_le hxy.2 (Nat.le_mul_of_pos_left b ha)
      omega
  · intro j c hc
    rw [copy, Finset.mem_image] at hc
    rcases hc with ⟨p, hp, rfl⟩
    rw [rect, Finset.mem_image] at hp
    rcases hp with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    rw [mem_board_iff]
    simp only [Motion.move, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add]
    have hq : j.val / a < b := by
      have hj : j.val < a * b := hnab.symm ▸ j.isLt
      exact Nat.div_lt_of_lt_mul hj
    have hr : j.val % a < a := Nat.mod_lt j.val ha
    have hx_lt : x + (j.val / a) * a < a * b := by
      have h1 : (j.val / a + 1) * a ≤ b * a := Nat.mul_le_mul_right a hq
      nlinarith
    have hy_lt : y + (j.val % a) * b < a * b := by
      have h1 : (j.val % a + 1) * b ≤ a * b := Nat.mul_le_mul_right b hr
      nlinarith
    exact ⟨by positivity, by exact_mod_cast (hnab ▸ hx_lt), by positivity, by exact_mod_cast (hnab ▸ hy_lt)⟩
  · intro j j' hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_inter, copy, copy, Finset.mem_image, Finset.mem_image] at hc
    rcases hc with ⟨⟨p, hp, hpeq⟩, ⟨q, hq, hqeq⟩⟩
    rw [rect, Finset.mem_image] at hp hq
    rcases hp with ⟨⟨x1, y1⟩, hxy1, rfl⟩
    rcases hq with ⟨⟨x2, y2⟩, hxy2, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy1 hxy2
    have h1 := congrArg Prod.fst (hpeq.trans hqeq.symm)
    have h2 := congrArg Prod.snd (hpeq.trans hqeq.symm)
    simp only [Motion.move, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add] at h1 h2
    have h1N : x1 + (j.val / a) * a = x2 + (j'.val / a) * a := by exact_mod_cast h1
    have h2N : y1 + (j.val % a) * b = y2 + (j'.val % a) * b := by exact_mod_cast h2
    have hdiv : j.val / a = j'.val / a := by
      have d1 := congrArg (· / a) h1N
      rw [Nat.add_mul_div_right _ _ ha, Nat.add_mul_div_right _ _ ha,
        Nat.div_eq_of_lt hxy1.1, Nat.div_eq_of_lt hxy2.1, zero_add, zero_add] at d1
      exact d1
    have hmod : j.val % a = j'.val % a := by
      have d2 := congrArg (· / b) h2N
      rw [Nat.add_mul_div_right _ _ hb, Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt hxy1.2, Nat.div_eq_of_lt hxy2.2, zero_add, zero_add] at d2
      exact d2
    have hjeq : j.val = j'.val := by
      rw [← Nat.div_add_mod j.val a, ← Nat.div_add_mod j'.val a, hdiv, hmod]
    exact hne (Fin.ext hjeq)
  · intro c hc
    rw [mem_board_iff] at hc
    let x := c.1.toNat
    let y := c.2.toNat
    have hx : x < a * b := by omega
    have hy : y < a * b := by omega
    have hq : x / a < b := Nat.div_lt_of_lt_mul hx
    have hr : y / b < a := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy)
    have hj_lt : (x / a) * a + (y / b) < n := by
      rw [← hnab]
      have h1 : (x / a + 1) * a ≤ b * a := Nat.mul_le_mul_right a hq
      nlinarith
    let j : Fin n := ⟨(x / a) * a + (y / b), hj_lt⟩
    have hj_div : j.val / a = x / a := by
      dsimp [j]
      rw [mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
    have hj_mod : j.val % a = y / b := by
      dsimp [j]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    refine ⟨j, ?_⟩
    rw [copy, Finset.mem_image]
    refine ⟨(((x % a : ℕ) : ℤ), ((y % b : ℕ) : ℤ)), ?_, ?_⟩
    · rw [rect, Finset.mem_image]
      exact ⟨(x % a, y % b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha),
        Finset.mem_range.mpr (Nat.mod_lt y hb)⟩, rfl⟩
    · simp only [Motion.move, Bool.false_eq_true, ↓reduceIte, hj_div, hj_mod]
      ext <;> dsimp
      · have h1 : (x : ℤ) % (a : ℤ) + (x : ℤ) / (a : ℤ) * (a : ℤ) = (x : ℤ) := by
          rw [mul_comm, Int.emod_add_mul_ediv]
        have h2 : ((x % a : ℕ) : ℤ) + (((x / a) * a : ℕ) : ℤ) = (x : ℤ) := by
          push_cast; exact h1
        rw [← Int.natCast_emod, ← Int.natCast_ediv, ← Int.natCast_mul]
        rw [h2]; omega
      · have h1 : (y : ℤ) % (b : ℤ) + (y : ℤ) / (b : ℤ) * (b : ℤ) = (y : ℤ) := by
          rw [mul_comm, Int.emod_add_mul_ediv]
        have h2 : ((y % b : ℕ) : ℤ) + (((y / b) * b : ℕ) : ℤ) = (y : ℤ) := by
          push_cast; exact h1
        rw [← Int.natCast_emod, ← Int.natCast_ediv, ← Int.natCast_mul]
        rw [h2]; omega

private lemma not_both_congruent {n a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hnab : a * b = n)
    (P : Finset Cell) (hbar : Congruent P (bar n)) (hrect : Congruent P (rect a b)) : False := by
  rcases hbar with ⟨m1, v1, hbar_eq⟩
  rcases hrect with ⟨m2, v2, hrect_eq⟩
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ bar n := by
    rw [bar, Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr (by nlinarith), rfl⟩
  have h1 : (((n - 1 : ℕ) : ℤ), (0 : ℤ)) ∈ bar n := by
    rw [bar, Finset.mem_image]
    have hn1 : 1 ≤ n := by nlinarith
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), rfl⟩
  rw [hbar_eq, copy, Finset.mem_image] at h0 h1
  rcases h0 with ⟨c1, hc1, hc1_eq⟩
  rcases h1 with ⟨c2, hc2, hc2_eq⟩
  have hdP : l1dist c1 c2 = ((n - 1 : ℕ) : ℤ) := by
    rw [← l1dist_move m1 v1 c1 c2, hc1_eq, hc2_eq]
    unfold l1dist
    simp only [zero_sub, abs_neg, abs_zero, add_zero]
    exact abs_of_nonneg (Nat.cast_nonneg _)
  have hx : m2.move c1 + v2 ∈ rect a b := by
    rw [hrect_eq, copy, Finset.mem_image]
    exact ⟨c1, hc1, rfl⟩
  have hy : m2.move c2 + v2 ∈ rect a b := by
    rw [hrect_eq, copy, Finset.mem_image]
    exact ⟨c2, hc2, rfl⟩
  have hdR : l1dist (m2.move c1 + v2) (m2.move c2 + v2) = ((n - 1 : ℕ) : ℤ) := by
    rw [l1dist_move, hdP]
  rw [rect, Finset.mem_image] at hx hy
  rcases hx with ⟨⟨x1, y1⟩, hxy1, hxeq⟩
  rcases hy with ⟨⟨x2, y2⟩, hxy2, hyeq⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy1 hxy2
  rw [← hxeq, ← hyeq] at hdR
  unfold l1dist at hdR
  dsimp only at hdR
  have hdx : |(x1 : ℤ) - (x2 : ℤ)| ≤ (a : ℤ) - 1 := by
    rw [abs_le]; constructor <;> omega
  have hdy : |(y1 : ℤ) - (y2 : ℤ)| ≤ (b : ℤ) - 1 := by
    rw [abs_le]; constructor <;> omega
  have hnabZ : (a : ℤ) * (b : ℤ) = (n : ℤ) := by exact_mod_cast hnab
  have hlt_ab : (a : ℤ) + (b : ℤ) - 2 < (n : ℤ) - 1 := by nlinarith
  have hn1 : 1 ≤ n := by nlinarith
  omega

end OMA.P_oeis_a363381_R2_H1

theorem OMA.solution : OMA.R_oeis_a363381_R2.H1 := by
  intro n hodd h3 hnp
  rintro ⟨P, _, hall⟩
  generalize ha_eq : n.minFac = a
  generalize hb_eq : n / a = b
  have ha_prime : a.Prime := ha_eq ▸ Nat.minFac_prime (by omega)
  have ha_dvd : a ∣ n := ha_eq ▸ Nat.minFac_dvd n
  have hnab : a * b = n := hb_eq ▸ Nat.mul_div_cancel' ha_dvd
  have ha_odd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
    · have : 2 ∣ n := hnab ▸ ⟨k * b, by rw [hk]; ring⟩
      rcases hodd with ⟨m, hm⟩
      omega
    · exact ho
  have ha3 : 3 ≤ a := by
    have := ha_prime.two_le
    rcases ha_odd with ⟨k, hk⟩
    omega
  have hb_ge2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 0 ∨ b = 1 := by omega
    rcases hb1 with hb0 | hb1
    · rw [hb0, mul_zero] at hnab; exact absurd hnab.symm (by omega)
    · rw [hb1, mul_one] at hnab; exact hnp (hnab ▸ ha_prime)
  have hb_odd : Odd b := by
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | ho
    · have : 2 ∣ n := hnab ▸ ⟨a * k, by rw [hk]; ring⟩
      rcases hodd with ⟨m, hm⟩
      omega
    · exact ho
  have hb3 : 3 ≤ b := by
    rcases hb_odd with ⟨k, hk⟩
    omega
  exact OMA.P_oeis_a363381_R2_H1.not_both_congruent ha3 hb3 hnab P
    (hall _ (OMA.P_oeis_a363381_R2_H1.bar_isPattern (by omega)))
    (hall _ (OMA.P_oeis_a363381_R2_H1.rect_isPattern (by omega) (by omega) hnab))
