import OMAStatements.S_mo_267289

open OMA.S_mo_267289
open FirstOrder Language Filter

lemma mo267289_wrap_injective {L : Language} {V : Type*} :
    Function.Injective (wrap : L.Formula V → L.Formula V) := by
  intro p q h
  change ((BoundedFormula.falsum.imp p).imp .falsum) =
    ((BoundedFormula.falsum.imp q).imp .falsum) at h
  have hi : BoundedFormula.falsum.imp p = BoundedFormula.falsum.imp q := by
    injection h <;> assumption
  injection hi <;> assumption

theorem OMA.solution : type_of% @OMA.S_mo_267289.main := by
  classical
  intro L V M N hM _ _ len s hs b d hb bound overhead hlim
  obtain ⟨m⟩ := hM
  let a : ℕ → ℕ := fun n => (s n).card
  let c : ℕ → ℕ := fun n => (common M N (s n)).card
  have hsub (n : ℕ) : common M N (s n) ⊆ s n :=
    Finset.filter_subset _ _
  have hcount (n : ℕ) : a n ≤ a (n + d) - c (n + d) := by
    have himage : (s n).image wrap ⊆ s (n + d) \ common M N (s (n + d)) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_sdiff.mpr ⟨(hs _ _).mpr ?_, ?_⟩
      · exact (overhead p).trans (Nat.add_le_add_right ((hs _ _).mp hp) d)
      · intro hc
        have hreal := ((Finset.mem_filter.mp hc).2.1 (fun _ : V => m))
        simp [wrap, Formula.Realize, BoundedFormula.Realize] at hreal
    have hcard := Finset.card_le_card himage
    rw [Finset.card_image_of_injective _ mo267289_wrap_injective,
      Finset.card_sdiff_of_subset (hsub (n + d))] at hcard
    exact hcard
  let K : ℕ := b ^ (d + 1)
  have hK : 0 < K := pow_pos hb _
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hcut : (1 : ℝ) - 1 / K < 1 := sub_lt_self _ (div_pos zero_lt_one hKR)
  change Tendsto (fun n => (c n : ℝ) / (a n : ℝ)) atTop (nhds 1) at hlim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 _ hcut)
  let A := max n₀ (len BoundedFormula.falsum)
  have hpos (n : ℕ) (hn : A ≤ n) : 0 < a n := by
    apply Finset.card_pos.mpr
    exact ⟨BoundedFormula.falsum, (hs _ _).mpr ((le_max_right _ _).trans hn)⟩
  have hgrow (n : ℕ) (hn : A ≤ n) : K * a n < a (n + d) := by
    have hnd : A ≤ n + d := hn.trans (Nat.le_add_right n d)
    have hratio := hn₀ (n + d) ((le_max_left _ _).trans hnd)
    have haR : (0 : ℝ) < a (n + d) := by exact_mod_cast hpos (n + d) hnd
    have hcross := (lt_div_iff₀ haR).mp hratio
    have hscale := mul_lt_mul_of_pos_right hcross hKR
    have heq : (1 - 1 / (K : ℝ)) * (K : ℝ) = (K : ℝ) - 1 := by
      field_simp
    rw [mul_right_comm _ _ (K : ℝ), heq] at hscale
    have hcountR : (a n : ℝ) ≤ (a (n + d) : ℝ) - (c (n + d) : ℝ) := by
      have hc_le : c (n + d) ≤ a (n + d) := Finset.card_le_card (hsub (n + d))
      have hh : a n + c (n + d) ≤ a (n + d) := by
        have hncount := hcount n
        omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hh)
    have hcountK := mul_le_mul_of_nonneg_left hcountR hKR.le
    have hr : (K : ℝ) * (a n : ℝ) < (a (n + d) : ℝ) := by
      nlinarith only [hscale, hcountK]
    exact_mod_cast hr
  have hiter (k : ℕ) : K ^ k ≤ a (A + k * d) := by
    induction k with
    | zero => simpa using Nat.succ_le_of_lt (hpos A le_rfl)
    | succ k ih =>
      rw [pow_succ', Nat.succ_mul, ← Nat.add_assoc]
      exact (Nat.mul_le_mul_left K ih).trans
        (hgrow _ (Nat.le_add_right _ _)).le
  have hlast : K ^ (A + 1) < a (A + (A + 1) * d) := by
    rw [pow_succ', Nat.add_mul, one_mul, ← Nat.add_assoc]
    exact (Nat.mul_le_mul_left K (hiter A)).trans_lt
      (hgrow _ (Nat.le_add_right _ _))
  apply (not_lt_of_ge (bound (A + (A + 1) * d)))
  change (b ^ (d + 1)) ^ (A + 1) < a (A + (A + 1) * d) at hlast
  rw [← pow_mul] at hlast
  have hexp : (d + 1) * (A + 1) = A + (A + 1) * d + 1 := by ring
  rwa [hexp] at hlast
