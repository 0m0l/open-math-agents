import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1

open Filter

private theorem interval_to_cyclic {k : ℕ} (hk : 2 ≤ k) {A c : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (E.card : ℝ) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod q) * d ∈ E := by
  classical
  filter_upwards [h] with q hq
  intro hp E hdense
  letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let S : Finset ℕ := E.image (fun x => x.val + 1)
  have hcast (x : ZMod q) : ((x.val + 1 : ℕ) : ZMod q) = x + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hinj : Set.InjOn (fun x : ZMod q => x.val + 1) (E : Set (ZMod q)) := by
    intro x _ y _ hxy
    have hz := congrArg (fun n : ℕ => (n : ZMod q)) hxy
    change ((x.val + 1 : ℕ) : ZMod q) = ((y.val + 1 : ℕ) : ZMod q) at hz
    rw [hcast x, hcast y] at hz
    exact add_right_cancel hz
  have hcard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hS : S ⊆ Finset.Icc 1 q := by
    intro j hj
    change j ∈ E.image (fun x : ZMod q => x.val + 1) at hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    have hxq := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdenseS :
      (q : ℝ) * Real.exp (-c * Real.log (Real.log (q : ℝ)) ^ A) < (S.card : ℝ) := by
    simpa only [hcard] using hdense
  obtain ⟨a, d, hd, hprog⟩ := hq S hS hdenseS
  have ha := Finset.mem_Icc.mp (hS (hprog 0 (by omega)))
  have had := Finset.mem_Icc.mp (hS (hprog 1 (by omega)))
  simp only [zero_mul, add_zero] at ha
  simp only [one_mul] at had
  have hdq : d < q := by omega
  have hdne : (d : ZMod q) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hdq] at hv
    have hzero : (0 : ZMod q).val = 0 := by simp
    exact (ne_of_gt hd) (hv.trans hzero)
  refine ⟨(a : ZMod q) - 1, (d : ZMod q), hdne, ?_⟩
  intro i hi
  have hmem := hprog i hi
  change a + i * d ∈ E.image (fun x : ZMod q => x.val + 1) at hmem
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
  have hz := congrArg (fun n : ℕ => (n : ZMod q)) hxeq
  change ((x.val + 1 : ℕ) : ZMod q) = ((a + i * d : ℕ) : ZMod q) at hz
  rw [hcast x, Nat.cast_add, Nat.cast_mul] at hz
  have heq : (a : ZMod q) - 1 + (i : ZMod q) * (d : ZMod q) = x := by
    calc
      _ = ((a : ZMod q) + (i : ZMod q) * (d : ZMod q)) - 1 := by ring
      _ = x := by rw [← hz] <;> ring
  exact heq ▸ hx

private theorem target_iff_interval :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1.H4 ↔
      (∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
          (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
          ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1.H4
  constructor
  · exact fun h => h.2.2
  · intro h
    obtain ⟨A, c, hA, hc, h7⟩ := h 7 le_rfl
    have hcyclic := interval_to_cyclic (k := 7) (by norm_num) h7
    refine ⟨⟨A, c, hA, hc, ?_⟩, ⟨A, c, hA, hc, ?_⟩, h⟩
    · filter_upwards [hcyclic] with q hq
      intro hp E
      dsimp only
      intro hdense _
      obtain ⟨a, d, hd, hprog⟩ := @hq hp E hdense
      exact ⟨a, d, hd, fun i hi => hprog i (by omega)⟩
    · filter_upwards [hcyclic] with q hq
      intro hp E
      dsimp only
      intro hdense _
      obtain ⟨a, d, hd, hprog⟩ := @hq hp E hdense
      exact ⟨a, d, hd, fun i hi => hprog i (by omega)⟩

/-- The interval progression bound at density `1 / log N`. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ L : ℕ, ∀ N ≥ L,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- An affine restriction raises density above `1 / log M` in the intermediate band. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧
    ∃ B : ℕ, ∀ N ≥ B, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (S.card : ℝ) →
      (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      ∃ b s M : ℕ, 0 < s ∧ N < M * M ∧
        (M : ℝ) * Real.exp (-Real.log (Real.log (M : ℝ))) <
          (((Finset.Icc 1 M).filter (fun j => b + j * s ∈ S)).card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1.H4 := by
  classical
  intro h₁ h₂
  apply target_iff_interval.mpr
  intro k hk
  obtain ⟨L, hL⟩ := h₁ k hk
  obtain ⟨A, c, hA, hc, B, hB⟩ := h₂ k hk
  refine ⟨A, c, hA, hc, eventually_atTop.mpr ⟨max (max L B) (L * L), ?_⟩⟩
  intro N hN S hS hdense
  have hLB : max L B ≤ N := (le_max_left _ _).trans hN
  have hLN : L ≤ N := (le_max_left _ _).trans hLB
  have hBN : B ≤ N := (le_max_right _ _).trans hLB
  have hsq : L * L ≤ N := (le_max_right _ _).trans hN
  by_cases hlarge :
      (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) < (S.card : ℝ)
  · exact hL N hLN S hS hlarge
  · by_contra hfree
    obtain ⟨b, s, M, hs, hNM, hdenseT⟩ :=
      hB N hBN S hS hdense (le_of_not_gt hlarge) hfree
    have hLM : L ≤ M := by
      apply le_of_not_gt
      intro hML
      exact (not_lt_of_ge hsq) (hNM.trans_le (Nat.mul_le_mul hML.le hML.le))
    let T := (Finset.Icc 1 M).filter (fun j => b + j * s ∈ S)
    have hT : T ⊆ Finset.Icc 1 M := by
      intro j hj
      exact (Finset.mem_filter.mp hj).1
    obtain ⟨a, d, hd, hprog⟩ := hL M hLM T hT hdenseT
    apply hfree
    refine ⟨b + a * s, d * s, Nat.mul_pos hd hs, ?_⟩
    intro i hi
    have hj := hprog i hi
    change a + i * d ∈ (Finset.Icc 1 M).filter (fun j => b + j * s ∈ S) at hj
    rw [show b + a * s + i * (d * s) = b + (a + i * d) * s by ring]
    exact (Finset.mem_filter.mp hj).2

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1
