-- Credit: @zhibuzhibu
import OMAStatements.S_mo_477117

namespace OMA.Work

open Set MeasureTheory

private theorem liouville_uncountable :
    ¬ ({x : ℝ | Liouville x} : Set ℝ).Countable := by
  intro hcount
  have hcomp : Dense ({x : ℝ | Liouville x}ᶜ) := by
    refine Rat.isDenseEmbedding_coe_real.dense.mono ?_
    rintro _ ⟨q, rfl⟩ hq
    exact hq.irrational ⟨q, rfl⟩
  obtain ⟨x, hx, hxc⟩ :=
    (dense_liouville.inter_of_Gδ
      IsGδ.setOfPred_liouville hcount.isGδ_compl hcomp).nonempty
  exact hxc hx

private theorem zero_mem_image_of_dense
    {a b : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hinner : Ioo a b ⊆ D)
    (houter : D ⊆ Icc a b)
    (hf : MonotoneOn f D)
    (hd : Dense (f '' D)) :
    (0 : ℝ) ∈ f '' D := by
  obtain ⟨u, hu, _, hu0⟩ :=
    hd.exists_between (show (-1 : ℝ) < 0 by norm_num)
  rcases hu with ⟨l, hlD, rfl⟩
  obtain ⟨v, hv, hv0, _⟩ :=
    hd.exists_between (show (0 : ℝ) < 1 by norm_num)
  rcases hv with ⟨r, hrD, rfl⟩
  let A : Set ℝ := {x | x ∈ D ∧ f x < 0}
  have hAne : A.Nonempty := ⟨l, hlD, hu0⟩
  have hupper : ∀ x ∈ A, x ≤ r := by
    intro x hx
    by_contra hxr
    have hle := hf hrD hx.1 (le_of_lt (lt_of_not_ge hxr))
    linarith [hx.2]
  have hAb : BddAbove A := ⟨r, hupper⟩
  let c : ℝ := sSup A
  have hlc : l ≤ c :=
    le_csSup hAb (show l ∈ A from ⟨hlD, hu0⟩)
  have hcr : c ≤ r := csSup_le hAne hupper
  have hcD : c ∈ D := by
    rcases lt_or_eq_of_le hlc with hlc' | hlc'
    · rcases lt_or_eq_of_le hcr with hcr' | hcr'
      · exact hinner
          ⟨lt_of_le_of_lt (houter hlD).1 hlc',
            lt_of_lt_of_le hcr' (houter hrD).2⟩
      · exact hcr'.symm ▸ hrD
    · exact hlc' ▸ hlD
  have hfc : f c = 0 := by
    rcases lt_trichotomy (f c) 0 with hcneg | hcz | hcpos
    · obtain ⟨z, hz, hcz, hz0⟩ := hd.exists_between hcneg
      rcases hz with ⟨y, hyD, hyz⟩
      have hyA : y ∈ A := by
        refine ⟨hyD, ?_⟩
        rw [hyz]
        exact hz0
      have hyc : y ≤ c := le_csSup hAb hyA
      have hle := hf hyD hcD hyc
      linarith
    · exact hcz
    · obtain ⟨z, hz, hz0, hzc⟩ := hd.exists_between hcpos
      rcases hz with ⟨y, hyD, hyz⟩
      have hcy : c ≤ y := by
        apply csSup_le hAne
        intro x hx
        by_contra hxy
        have hle := hf hyD hx.1 (le_of_lt (lt_of_not_ge hxy))
        linarith [hx.2]
      have hle := hf hcD hyD hcy
      linarith
  exact ⟨c, hcD, hfc⟩

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477117.main) := by
  intro h
  obtain ⟨a, b, _, D, hinner, houter, f, hf, _, _, _, himage⟩ :=
    h {x : ℝ | Liouville x}
      volume_setOfPred_liouville OMA.Work.liouville_uncountable
  have hd : Dense (f '' D) := by
    rw [himage]
    exact dense_liouville
  have hz : (0 : ℝ) ∈ f '' D :=
    OMA.Work.zero_mem_image_of_dense hinner houter hf hd
  have hzero : Liouville (0 : ℝ) := by
    rw [himage] at hz
    exact hz
  exact hzero.irrational ⟨0, by norm_num⟩
