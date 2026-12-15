import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3
  (apFree_iff exists_maximizer int_quasi_of_cyclic)

noncomputable section

private lemma card_le_interval {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hround (x : ZMod p) : (x.val : ZMod p) = x :=
    ZMod.natCast_zmod_val x
  have hinj : Function.Injective (fun x : ZMod p => x.val + 1) := by
    intro x y hxy
    have hval : x.val = y.val := Nat.add_right_cancel hxy
    simpa only [hround] using congrArg (fun n : ℕ => (n : ZMod p)) hval
  have hcard : S.card = E.card := Finset.card_image_of_injective _ hinj
  have hS : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    have hx : x.val < p := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hprog⟩
    have ha : a ∈ S := by simpa using hprog 0 (by omega)
    have had : a + d ∈ S := by simpa using hprog 1 hk
    have ha' := (Finset.mem_Icc.mp (hS ha)).1
    have had' := (Finset.mem_Icc.mp (hS had)).2
    have hdp : d < p := by omega
    have hd' : (d : ZMod p) ≠ 0 := by
      intro hz
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hdp] at hval
      exact (ne_of_gt hd) (by simpa using hval)
    apply hfree
    refine ⟨(a : ZMod p) - 1, (d : ZMod p), hd', ?_⟩
    intro i hi
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hprog i hi)
    have hcast : x + 1 = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hround] using
        congrArg (fun n : ℕ => (n : ZMod p)) heq
    have he : (a : ZMod p) - 1 + (i : ZMod p) * (d : ZMod p) = x := by
      calc
        _ = ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) - 1 := by ring
        _ = x := by rw [← hcast, add_sub_cancel_right]
    rwa [he]
  have hSr : S.card ≤ r k p := by
    change S.card ≤ sSup {n : ℕ | ∃ W : Finset ℕ, ∃ _ : W ⊆ Finset.Icc 1 p,
      ∃ _ : (W : Set ℕ).IsAPOfLengthFree k, W.card = n}
    apply le_csSup
    · refine ⟨p, ?_⟩
      rintro _ ⟨W, hW, _, rfl⟩
      simpa using Finset.card_le_card hW
    · exact ⟨S, hS, (apFree_iff hk).mpr hSfree, rfl⟩
  simpa only [hcard] using hSr

private theorem target_iff_intervals :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3.H3 ↔
      ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3.H3
  constructor
  · intro h k hk
    exact int_quasi_of_cyclic (by omega : 1 < k) (h.2 k (Or.inr (Or.inr hk)))
  · intro hinterval
    constructor
    · obtain ⟨A, c, hA, hc, hp⟩ := hinterval 7 le_rfl
      refine ⟨A, c, hA, hc, ?_⟩
      filter_upwards [hp] with p hp
      intro hprime E
      try dsimp only
      intro hdense _
      by_contra hfree
      have hfree₇ : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
          ∀ i : ℕ, i < 7 → a + (i : ZMod p) * d ∈ E := by
        rintro ⟨a, d, hd, hprog⟩
        exact hfree ⟨a, d, hd, fun i hi => hprog i (by omega)⟩
      have hcard := card_le_interval (by decide : 1 < 7) hprime.out E hfree₇
      have hcard' : (E.card : ℝ) ≤ (r 7 p : ℝ) := by exact_mod_cast hcard
      exact (not_lt_of_ge (hcard'.trans hp)) hdense
    · intro k _
      obtain ⟨A, c, hA, hc, hp⟩ := hinterval (max 7 k) (le_max_left _ _)
      refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
      filter_upwards [hp] with p hp hprime E hfree
      have hfree' : ¬ ∃ a d : ZMod p, d ≠ 0 ∧
          ∀ i : ℕ, i < max 7 k → a + (i : ZMod p) * d ∈ E := by
        rintro ⟨a, d, hd, hprog⟩
        exact hfree ⟨a, d, hd, fun i hi => hprog i (hi.trans_le (le_max_right _ _))⟩
      have hk' : 1 < max 7 k := lt_of_lt_of_le (by decide : 1 < 7) (le_max_left _ _)
      have hcard := card_le_interval hk' hprime E hfree'
      have hcard' : (E.card : ℝ) ≤ (r (max 7 k) p : ℝ) := by exact_mod_cast hcard
      have hA' : 1 + (A - 1) = A := by ring
      simpa only [one_mul, hA'] using hcard'.trans hp

/-- A density increment inside a cell defined by polynomial phases. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ L : ℕ, ∀ B : ℝ, 0 < B →
    ∃ T A c : ℝ, 1 < A ∧ 0 < c ∧
      ∀ (m N : ℕ) (S : Finset ℕ), 4 ≤ N →
        T + B * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ A) < (S.card : ℝ) →
        ∃ (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
          (∀ j, (P j).natDegree ≤ L) ∧
          (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
            ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) ∧
          (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) ∧
          2 * (D.card : ℝ) * Real.exp (-c * (m : ℝ) ^ A) < ((S ∩ D).card : ℝ)

/-- Transfer of relative cell density to an interval along an affine progression. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ T B : ℝ, 0 ≤ T ∧ 0 < B ∧
    ∀ (N : ℕ) (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
      4 ≤ N → T ≤ Real.log (Real.log (N : ℝ)) →
      (∀ j, (P j).natDegree ≤ L) →
      (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
        ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) →
      (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) →
      ∀ U : Finset ℕ, U ⊆ D →
        ∃ (a d M : ℕ) (R : Finset ℕ), 0 < d ∧ 4 ≤ M ∧
          Real.log (Real.log (N : ℝ)) - B ≤ Real.log (Real.log (M : ℝ)) ∧
          R ⊆ Finset.Icc 1 M ∧ (∀ i ∈ R, a + i * d ∈ U) ∧
          (U.card : ℝ) * (M : ℝ) ≤ 2 * (D.card : ℝ) * (R.card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3.H3 := by
  intro hconc hloc
  unfold H1 at hconc
  unfold H2 at hloc
  apply target_iff_intervals.mpr
  intro k hk
  obtain ⟨L, hconc⟩ := hconc k hk
  obtain ⟨T₀, B, hT₀, hB, hloc⟩ := hloc L
  obtain ⟨T₁, A, c, hA, hc, hconc⟩ := hconc B hB
  let T : ℝ := max T₀ T₁
  have h₀ : T₀ ≤ T := le_max_left _ _
  have h₁ : T₁ ≤ T := le_max_right _ _
  have hT : 0 ≤ T := hT₀.trans h₀
  have hrank : ∀ (m N : ℕ) (S : Finset ℕ), 4 ≤ N →
      T + B * (m : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-c * (m : ℝ) ^ A) := by
    intro m
    induction m with
    | zero =>
      intro N S _ _ hS _
      have hcard : S.card ≤ N := by simpa using Finset.card_le_card hS
      have hcard' : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
      have hA₀ : A ≠ 0 := ne_of_gt (zero_lt_one.trans hA)
      simpa [Real.zero_rpow hA₀] using hcard'
    | succ m ih =>
      intro N S hN hscale hS hfree
      apply le_of_not_gt
      intro hlarge
      have hscale' : T + B * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
        hscale
      have hscale₁ : T₁ + B * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
        (add_le_add h₁ le_rfl).trans hscale'
      obtain ⟨P, u, v, D, hdegree, hcell, hmass, hgain⟩ :=
        hconc m N S hN hscale₁ hS hfree hlarge
      have hmB : 0 ≤ B * ((m + 1 : ℕ) : ℝ) := by positivity
      have hscale₀ : T₀ ≤ Real.log (Real.log (N : ℝ)) := by
        linarith only [h₀, hmB, hscale']
      have hU : S ∩ D ⊆ D := fun _ hx => (Finset.mem_inter.mp hx).2
      obtain ⟨a, d, M, R, hd, hM, hshort, hR, hmap, hcount⟩ :=
        hloc N P u v D hN hscale₀ hdegree hcell hmass (S ∩ D) hU
      have hRfree : ¬ ∃ x e : ℕ, 0 < e ∧ ∀ i < k, x + i * e ∈ R := by
        rintro ⟨x, e, he, hprog⟩
        apply hfree
        refine ⟨a + x * d, e * d, Nat.mul_pos he hd, ?_⟩
        intro i hi
        have hz := (Finset.mem_inter.mp (hmap (x + i * e) (hprog i hi))).1
        have heq : a + x * d + i * (e * d) = a + (x + i * e) * d := by ring
        simpa only [heq] using hz
      have hnext : T + B * ((m : ℝ) + 1) ≤ Real.log (Real.log (N : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hscale'
      have hMscale : T + B * (m : ℝ) ≤ Real.log (Real.log (M : ℝ)) := by
        nlinarith only [hnext, hshort]
      have hMpos : (0 : ℝ) < (M : ℝ) := by
        exact_mod_cast (show 0 < M by omega)
      have hlower := (mul_lt_mul_of_pos_right hgain hMpos).trans_le hcount
      have hupper := mul_le_mul_of_nonneg_left (ih M R hM hMscale hR hRfree)
        (show 0 ≤ 2 * (D.card : ℝ) by positivity)
      nlinarith only [hlower, hupper]
  let b : ℝ := 1 / (2 * B)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨A, c * b ^ A, hA, mul_pos hc (Real.rpow_pos_of_pos hb A), ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hloglog.eventually_ge_atTop (2 * (T + B)), eventually_ge_atTop 4]
    with N ht hN
  let t : ℝ := Real.log (Real.log (N : ℝ))
  change 2 * (T + B) ≤ t at ht
  have ht₀ : 0 ≤ t := by linarith
  let y : ℝ := (t - T) / B
  let m : ℕ := ⌊y⌋₊
  have hy : 0 ≤ y := div_nonneg (by linarith) hB.le
  have hm : (m : ℝ) ≤ (t - T) / B := Nat.floor_le hy
  have hm' : (t - T) / B < (m : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one y)
  have hscale : T + B * (m : ℝ) ≤ t := by
    have h := (le_div_iff₀ hB).mp hm
    nlinarith only [h]
  have hhalf : t * b ≤ (m : ℝ) := by
    have h := (div_lt_iff₀ hB).mp hm'
    have h' : t / (2 * B) ≤ (m : ℝ) := by
      apply (div_le_iff₀ (show 0 < 2 * B by positivity)).mpr
      nlinarith only [ht, h]
    simpa [b, div_eq_mul_inv] using h'
  have hpow := Real.rpow_le_rpow (mul_nonneg ht₀ hb.le) hhalf
    (show 0 ≤ A by linarith)
  rw [Real.mul_rpow ht₀ hb.le] at hpow
  have hexp : Real.exp (-c * (m : ℝ) ^ A) ≤ Real.exp (-(c * b ^ A) * t ^ A) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hpow hc.le
    nlinarith only [h]
  have hk' : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk' N
  have hbound := hrank m N S hN hscale hS ((apFree_iff hk').mp hfree)
  rw [← hcard] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N))

end

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1
