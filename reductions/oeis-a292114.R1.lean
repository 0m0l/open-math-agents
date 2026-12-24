import OMAStatements.S_oeis_a292114
import Mathlib

-- Credit: @Zihanbubu
-- M. F. Hasler's record parity conjecture (OEIS A292114).
namespace OMA.R_oeis_a292114_R1
open OMA.S_oeis_a292114 Filter Finset
open scoped Topology Classical
noncomputable section

/-- On a positive proportion of dyadic scales a hit improves on the
entire preceding envelope. No parity condition occurs here. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ C * ((Ico 1 m).filter fun j =>
    ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n).card

/-- Odd local leaders are sparse on the log scale. Compare only with
the preceding half-window, not with the entire history. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    (((Icc 2 x).filter fun n => ¬ Even n ∧ 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico (max 2 (n/2)) n, hittingTime k < hittingTime n).card : ℝ) /
      Nat.log 2 x) atTop (𝓝 0)

lemma filt {s : Finset ℕ} {p : ℕ → Prop} {d : DecidablePred p} {x : ℕ} :
    x ∈ @Finset.filter ℕ p d s ↔ x ∈ s ∧ p x := by
  let _ := d
  exact mem_filter

lemma firstImprovement {j : ℕ} (hj : 1 ≤ j)
    (h : ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n) :
    ∃ n ∈ Ico (2^j) (2^(j+1)), IsRecord n := by
  obtain ⟨hn,hp,ha⟩ := Nat.find_spec h
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have pow : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  refine ⟨_,hn,pow.trans lo,hp,?_⟩
  intro k hk hkn
  rcases lt_or_ge k (2^j) with hkl|hkl
  · exact ha _ (mem_Ico.mpr ⟨hk,hkl⟩)
  by_contra! hg
  exact Nat.find_min h hkn ⟨mem_Ico.mpr ⟨hkl,hkn.trans hi⟩,hp.trans hg,
    fun a h' => (ha a h').trans_le hg⟩

lemma envelope (x : ℕ) (hx : 2 ≤ x) :
    ((Ico 1 (Nat.log 2 x)).filter fun j =>
      ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
        ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n).card ≤
    ((Icc 2 x).filter IsRecord).card := by
  let S := (Ico 1 (Nat.log 2 x)).filter fun j =>
      ∃ n ∈ Ico (2^j) (2^(j+1)), 0 ≤ hittingTime n ∧
        ∀ k ∈ Ico 2 (2^j), hittingTime k < hittingTime n
  have pick (j : ↥S) : ∃ n ∈ Ico (2^j.val) (2^(j.val+1)), IsRecord n :=
    firstImprovement (mem_Ico.mp (filt.mp j.property).1).1 (filt.mp j.property).2
  choose f hf hr using pick
  have inR (j : ↥S) : f j ∈ (Icc 2 x).filter IsRecord := by
    have hj := (mem_Ico.mp (filt.mp j.property).1).2
    have up : 2^(j.val+1) ≤ x :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (Nat.pow_log_le_self _ (by omega))
    exact filt.mpr ⟨mem_Icc.mpr ⟨(hr j).1, (mem_Ico.mp (hf j)).2.le.trans up⟩,hr j⟩
  have strict (i j : ↥S) (h : i.val < j.val) : f i < f j :=
    lt_of_lt_of_le (mem_Ico.mp (hf i)).2
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (mem_Ico.mp (hf j)).1)
  refine card_le_card_of_injective (f := fun i : ↥S => ⟨f i,inR i⟩) ?_
  intro i j he
  have he' : f i = f j := congrArg Subtype.val he
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact ((strict i j h).ne he').elim
  · exact Subtype.ext h
  · exact ((strict j i h).ne he'.symm).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292114.main := by
  rintro ⟨C,h⟩ hlocal
  let R := fun x : ℕ => (Icc 2 x).filter IsRecord
  let A := fun x : ℕ => (Icc 2 x).filter fun n => ¬ Even n ∧ 0 ≤ hittingTime n ∧
      ∀ k ∈ Ico (max 2 (n/2)) n, hittingTime k < hittingTime n
  have logs : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b)] with x hx
    exact Nat.le_log_of_pow_le (by decide) hx
  have large : ∀ᶠ x : ℕ in atTop, Nat.log 2 x ≤ C * (R x).card := by
    filter_upwards [logs.eventually h,eventually_ge_atTop 2] with x he hx
    exact he.trans (Nat.mul_le_mul_left C (envelope x hx))
  have thin : Tendsto (fun x : ℕ =>
      (((R x).filter fun n => ¬ Even n).card : ℝ) / (R x).card) atTop (𝓝 0) := by
    have hi : Tendsto (fun x => (C : ℝ) * ((A x).card / (Nat.log 2 x : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlocal.const_mul (C : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [large,eventually_ge_atTop 2] with x he hx
    have hl := Nat.log_pos (by decide : 1 < 2) hx
    have hr := Nat.pos_of_ne_zero (show (R x).card ≠ 0 from fun h0 => by rw [h0,mul_zero] at he; omega)
    have hs : ((R x).filter fun n => ¬ Even n) ⊆ A x := by
      intro n hn
      obtain ⟨hn,ho⟩ := filt.mp hn
      obtain ⟨hb,hrc⟩ := filt.mp hn
      exact filt.mpr ⟨hb,ho,hrc.2.1,fun k hk =>
        hrc.2.2 k (le_trans (le_max_left _ _) (mem_Ico.mp hk).1) (mem_Ico.mp hk).2⟩
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcard := Nat.mul_le_mul (card_le_card hs) he
    rw [show (A x).card * (C * (R x).card) = C * (A x).card * (R x).card by ring] at hcard
    exact_mod_cast hcard
  have hh := tendsto_const_nhds (x := (1:ℝ)) |>.sub thin
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [large,eventually_ge_atTop 2] with x he hx
  have hl := Nat.log_pos (by decide : 1 < 2) hx
  have hr := Nat.pos_of_ne_zero (show (R x).card ≠ 0 from fun h0 => by rw [h0,mul_zero] at he; omega)
  change 1 - _ = (((R x).filter Even).card : ℝ) / (R x).card
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, card_filter_add_card_filter_not,
    div_self (by positivity)]

end
end OMA.R_oeis_a292114_R1
