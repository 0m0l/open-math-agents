import FormalConjectures.ErdosProblems.«785»

section
open Filter Topology Erdos785 Set Pointwise

private lemma E (A : Set ℕ) (x k) : counting A (x + k) = counting A x + (A ∩ Ioc x (x + k)).ncard := by
  rw [counting, counting, ← ncard_union_eq]
  · congr 1; ext; simp; grind
  · exact disjoint_left.2 fun n h l => by simp at h l; omega

private lemma T {A : Set ℕ} (h : A.Infinite) (h0 : 0 ∉ A) : Tendsto (fun x => (counting A x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_atTop.2 fun M => by
    obtain ⟨s, hs, rfl⟩ := h.exists_subset_card_eq M
    exact ⟨s.sup id, fun x hx => (ncard_coe_finset s).symm.trans_le (ncard_le_ncard fun a h =>
      ⟨hs h, Nat.pos_of_ne_zero (ne_of_mem_of_not_mem (hs h) h0), (Finset.le_sup (f := id) h).trans hx⟩)⟩

private lemma K {u v : ℕ → ℝ} (hu : ∀ᶠ x in atTop, 1 ≤ u x) (hv : ∀ᶠ x in atTop, 4 / 3 ≤ v x)
    (hp : Tendsto (fun x => u x * v x) atTop (𝓝 2)) (hq : Tendsto (fun x => (u x - 1) * (v x - 1)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 1) ∧ Tendsto v atTop (𝓝 2) := by
  have h : Tendsto u atTop (𝓝 1) := by
    simpa using (squeeze_zero' (hu.mono fun x h => sub_nonneg.2 h) ((hu.and hv).mono fun x h =>
      (by nlinarith : u x - 1 ≤ 3 * ((u x - 1) * (v x - 1)))) (by simpa using hq.const_mul 3)).add_const 1
  exact ⟨h, by simpa using (hp.div h one_ne_zero).congr' (hu.mono fun x k => mul_div_cancel_left₀ _ (one_pos.trans_le k).ne')⟩

theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.narkiewicz := fun A B hA hB hA₀ hB₀ ⟨hN, hf⟩ => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  let a (x : ℕ) : ℝ := counting A x; let b (x : ℕ) : ℝ := counting B x
  let u x := a (2 * x) / a x; let v x := b (2 * x) / b x
  have L (C : Set ℕ) x : (counting C x : ℝ) ≤ counting C (x + 1) ∧ (counting C (x + 1) : ℝ) ≤ counting C x + 1 := by
    have := E C x 1; have := (ncard_le_ncard (inter_subset_right (s := C) (t := Ioc x (x + 1)))).trans_eq (ncard_Ioc_nat _ _)
    constructor <;> norm_cast <;> omega
  have h1 := L A; have h2 := L B; have ha := T hA hA₀; have hb := T hB hB₀
  have hS (x : ℕ) : 2 * (x : ℝ) ≤ N + a x * b (2 * x) + (a (2 * x) - a x) * b x := by
    have C : x + x ≤ N + counting A x * counting B (x + x) + (A ∩ Ioc x (x + x)).ncard * counting B x := by
      have := ncard_le_ncard (show Iio (x + x) ⊆ Iio N ∪ ((A ∩ Icc 1 x + B ∩ Icc 1 (x + x)) ∪ (A ∩ Ioc x (x + x) + B ∩ Icc 1 x))
        from fun n (h : n < x + x) => ?_) ((finite_Iio N).union (((toFinite _).add (toFinite _)).union ((toFinite _).add (toFinite _))))
      · grw [ncard_union_le, ncard_union_le] at this
        simpa [counting, add_assoc] using this.trans (Nat.add_le_add_left (add_le_add natCard_add_le natCard_add_le) _)
      · by_cases l : n < N
        · exact .inl l
        obtain ⟨p, hp, q, hq, rfl⟩ := hN n (by omega); simp at h
        have := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hp hA₀); have := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hq hB₀)
        by_cases k : p ≤ x
        · exact .inr (.inl ⟨p, ⟨hp, by omega, k⟩, q, ⟨hq, by omega, by omega⟩, rfl⟩)
        · exact .inr (.inr ⟨p, ⟨hp, by omega, by omega⟩, q, ⟨hq, by omega, by omega⟩, rfl⟩)
    dsimp only [a, b]; rw [two_mul, two_mul, E A x x]; have := (Nat.cast_le (α := ℝ)).2 C; push_cast at this ⊢; linarith
  have Ma := monotone_nat_of_le_succ fun x => (h1 x).1; have Mb := monotone_nat_of_le_succ fun x => (h2 x).1
  have P := (ha.eventually_gt_atTop 0).and ((hb.eventually_gt_atTop 0).and (eventually_gt_atTop 0))
  have U : ∀ᶠ x in atTop, 1 ≤ u x ∧ 1 ≤ v x :=
    P.mono fun x ⟨h, k, _⟩ => ⟨(one_le_div h).2 (Ma (by omega)), (one_le_div k).2 (Mb (by omega))⟩
  have hp : Tendsto (fun x => u x * v x) atTop (𝓝 2) := by
    simpa using (((hf.comp (tendsto_atTop_mono (fun x => le_mul_of_one_le_left x.zero_le one_le_two) tendsto_id)).const_mul 2).div
      hf one_ne_zero).congr' (P.mono fun x ⟨h, k, l⟩ => by
        have : (x : ℝ) ≠ 0 := by positivity
        simp [u, v, a, b]; field_simp)
  have hg : Tendsto (fun x : ℕ => (2 * x - N) / (a x * b x)) atTop (𝓝 2) := by
    simpa using ((tendsto_const_nhds.sub ((tendsto_const_nhds (x := (N : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).div
      hf one_ne_zero).congr' (P.mono fun x ⟨h, k, l⟩ => by
        have : (x : ℝ) ≠ 0 := by positivity
        simp [a, b]; field_simp)
  have hq : Tendsto (fun x => (u x - 1) * (v x - 1)) atTop (𝓝 0) :=
    squeeze_zero' (U.mono fun x h => mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)) (P.mono fun x ⟨h, k, l⟩ => by
      rw [← sub_nonneg]
      have e : u x * v x - (2 * x - N) / (a x * b x) - (u x - 1) * (v x - 1) =
          (N + a x * b (2 * x) + (a (2 * x) - a x) * b x - 2 * x) / (a x * b x) := by
        have : 0 < a x := h; have : 0 < b x := k; dsimp [u, v]; field_simp; ring
      rw [e]; exact div_nonneg (by linarith [hS x]) (mul_pos h k).le) (by simpa using hp.sub hg)
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((U.and (ha.eventually_gt_atTop 12)).and ((hp.eventually
    (Ioo_mem_nhds (by norm_num : (19 / 10 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))).and
    (hq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30)))))
  have G : ∀ x ≥ X, u x < 4 / 3 ∨ 5 / 3 < u x := fun x hx => by
    obtain ⟨⟨⟨-, k⟩, -⟩, ⟨l, -⟩, m⟩ := hX x hx; exact or_iff_not_imp_left.2 fun h => by nlinarith
  have S : ∀ x ≥ X, |u (x + 1) - u x| < 1 / 4 := fun x hx => by
    obtain ⟨⟨⟨j, k⟩, h⟩, ⟨-, l⟩, -⟩ := hX x hx
    have := Ma (by omega : x ≤ 2 * x); have := h1 x; have := h1 (2 * x); have := h1 (2 * x + 1)
    have : u x ≤ 3 := by nlinarith
    rw [div_le_iff₀ (by linarith)] at this; have h0 : 0 < a (x + 1) := by linarith
    dsimp only [u]; rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, abs_lt, div_sub_div _ _ h0.ne' (by linarith : 0 < a x).ne',
      lt_div_iff₀ (mul_pos h0 (by linarith)), div_lt_iff₀ (mul_pos h0 (by linarith))]
    constructor <;> nlinarith
  have I : ∀ x ≥ X, (u x < 4 / 3 ↔ u X < 4 / 3) := fun x hx => by
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]; have := abs_lt.1 (S n hn)
      rcases G n hn with h | h <;> rcases G (n + 1) (by omega) with k | k <;> constructor <;> intro <;> linarith
  by_cases h : u X < 4 / 3
  · exact .inl (K (U.mono fun x h => h.1) (eventually_atTop.2 ⟨X, fun x hx => by
      have := (I x hx).2 h; have := hX x hx; nlinarith [this.2.1.1, this.1.1.2]⟩) hp hq)
  · exact .inr (K (U.mono fun x h => h.2) (eventually_atTop.2 ⟨X, fun x hx => le_of_not_gt ((I x hx).not.2 h)⟩)
      (hp.congr fun _ => mul_comm ..) (hq.congr fun _ => mul_comm ..))

end
