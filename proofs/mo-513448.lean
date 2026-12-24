import OMAStatements.S_mo_513448
import Mathlib

open Cardinal Ordinal
open scoped Cardinal

private abbrev W1 := {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}

private lemma aleph1_eq_succ : Cardinal.aleph.{0} 1 = Order.succ (ℵ₀ : Cardinal.{0}) := by
  have h := (Cardinal.succ_aleph (0 : Ordinal.{0})).symm
  rw [Cardinal.aleph_zero, zero_add] at h
  exact h

private lemma card_W1 : #W1 = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
  have e : W1 ≃ Set.Iio (Cardinal.aleph.{0} 1).ord :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Cardinal.mk_congr e, Cardinal.mk_Iio_ordinal, Cardinal.card_ord]

private lemma lt_aleph1_iff_countable (α : W1) :
    #{β : W1 // β < α} ≤ (ℵ₀ : Cardinal.{1}) := by
  let e : {β : W1 // β < α} ≃ Set.Iio α.1 :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun x => ⟨⟨x.1, lt_trans x.2 α.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Cardinal.mk_congr e, Cardinal.mk_Iio_ordinal]
  have hlt : α.1.card < Cardinal.aleph.{0} 1 := (Cardinal.lt_ord).mp α.2
  have hlt' : α.1.card < Order.succ (ℵ₀ : Cardinal.{0}) := by rwa [← aleph1_eq_succ]
  have hle : α.1.card ≤ (ℵ₀ : Cardinal.{0}) := Order.lt_succ_iff.mp hlt'
  simpa using (Cardinal.lift_le.{1, 0}).mpr hle

private lemma ord_aleph1_isSuccLimit : Order.IsSuccLimit (Cardinal.aleph.{0} 1).ord :=
  Cardinal.isSuccLimit_ord (by rw [aleph1_eq_succ]; exact Order.le_succ _)

private lemma card_lt_aleph1 (x : W1) : x.1.card ≤ (ℵ₀ : Cardinal.{0}) := by
  have h : x.1.card < Cardinal.aleph.{0} 1 := (Cardinal.lt_ord).mp x.2
  have h' : x.1.card < Order.succ (ℵ₀ : Cardinal.{0}) := by rwa [← aleph1_eq_succ]
  exact Order.lt_succ_iff.mp h'

private lemma isSuccLimit_of_strictMono_iSup (seq : ℕ → W1) (hseq : ∀ n, seq n < seq (n + 1)) :
    let βo : Ordinal.{0} := ⨆ n : ℕ, (seq n).1
    ∃ _hβ : βo < (Cardinal.aleph.{0} 1).ord, Order.IsSuccLimit βo := by
  intro βo
  have hbdd : BddAbove (Set.range fun n : ℕ => (seq n).1) :=
    ⟨(Cardinal.aleph.{0} 1).ord, by rintro _ ⟨n, rfl⟩; exact (seq n).2.le⟩
  have hβ_lt : βo < (Cardinal.aleph.{0} 1).ord := by
    refine Cardinal.lt_ord.mpr ?_
    have hcard : βo.card ≤ (ℵ₀ : Cardinal.{0}) := by
      refine Ordinal.card_iSup_le ?_ (fun n => card_lt_aleph1 (seq n))
      simp
    rw [aleph1_eq_succ]
    exact lt_of_le_of_lt hcard (Order.lt_succ _)
  refine ⟨hβ_lt, ?_⟩
  refine Order.IsSuccLimit.mk (fun hmin => ?_) (fun γ hγ => ?_)
  · have h1 : (seq 0).1 < (seq 1).1 := hseq 0
    have h2 : (seq 1).1 ≤ βo := le_ciSup hbdd 1
    exact not_lt_of_ge (hmin (le_ciSup hbdd 0)) (lt_of_lt_of_le h1 h2)
  · have hex : ∃ n : ℕ, γ < (seq n).1 := by
      by_contra hall; push Not at hall; exact not_lt_of_ge (ciSup_le hall) hγ.lt
    obtain ⟨n, hn⟩ := hex
    have hs : Order.succ γ < βo :=
      lt_of_le_of_lt (Order.succ_le_of_lt hn)
        (lt_of_lt_of_le (hseq n) (le_ciSup hbdd (n + 1)))
    exact hγ.2 (Order.lt_succ_of_not_isMax (fun hm => not_lt_of_ge (hm hγ.lt.le) hγ.lt)) hs

private lemma exists_lt_of_countable_bound (f : W1 → W1) (α : W1) :
    ∃ δ : W1, ∀ β < α, f β < δ := by
  let S : Set Ordinal.{0} := (fun b : {β : W1 // β < α} => (f b.1).1) '' Set.univ
  have hbdd : BddAbove S := ⟨(Cardinal.aleph.{0} 1).ord, by rintro _ ⟨b, _, rfl⟩; exact (f b.1).2.le⟩
  have hsSup_lt : sSup S < (Cardinal.aleph.{0} 1).ord := by
    refine Cardinal.lt_ord.mpr ?_
    have hcard : (sSup S).card ≤ (ℵ₀ : Cardinal.{0}) := by
      refine Ordinal.card_sSup_le ?_ (by rintro _ ⟨b, _, rfl⟩; exact card_lt_aleph1 (f b.1))
      calc #S ≤ #{b : W1 // b < α} := by
            have := Cardinal.mk_image_le (f := fun b : {β : W1 // β < α} => (f b.1).1) (s := Set.univ)
            simpa [S] using this
        _ ≤ (ℵ₀ : Cardinal.{1}) := lt_aleph1_iff_countable α
        _ = Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) := by simp
    rw [aleph1_eq_succ]
    exact lt_of_le_of_lt hcard (Order.lt_succ _)
  have hlt_ord : Order.succ (sSup S) < (Cardinal.aleph.{0} 1).ord :=
    ord_aleph1_isSuccLimit.succ_lt hsSup_lt
  refine ⟨⟨Order.succ (sSup S), hlt_ord⟩, fun β hβ => ?_⟩
  change (f β).1 < Order.succ (sSup S)
  exact lt_of_le_of_lt (le_csSup hbdd ⟨⟨β, hβ⟩, Set.mem_univ _, rfl⟩) (Order.lt_succ _)

private lemma club_inter_closure (f : W1 → W1) :
    let C : Set W1 := {α | Order.IsSuccLimit α.1 ∧ ∀ β < α, f β < α}
    (∀ α : W1, Order.IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C) ∧
    (∀ α : W1, ∃ β ∈ C, α ≤ β) := by
  intro C
  constructor
  · intro α hlim h
    refine ⟨hlim, fun β hβ => ?_⟩
    obtain ⟨γ, ⟨_, hγ⟩, hβγ, hγα⟩ := h β hβ
    by_cases hlt : β < γ
    · exact lt_trans (hγ β hlt) hγα
    · have hβ_eq : β = γ := le_antisymm hβγ (not_lt.mp hlt)
      subst hβ_eq
      have hsucc_lt : Order.succ β.1 < α.1 := hlim.succ_lt hγα
      obtain ⟨δ, ⟨_, hδ⟩, hsd, hdα⟩ := h ⟨Order.succ β.1, lt_trans hsucc_lt α.2⟩ hsucc_lt
      exact lt_trans (hδ β (lt_of_lt_of_le (Order.lt_succ β.1) hsd)) hdα
  · intro α
    let step : W1 → W1 := fun x =>
      let y := Classical.choose (exists_lt_of_countable_bound f x)
      ⟨max (Order.succ x.1) y.1, max_lt (ord_aleph1_isSuccLimit.succ_lt x.2) y.2⟩
    have hstep_gt : ∀ x : W1, x < step x := fun x =>
      show x.1 < max (Order.succ x.1) _ from lt_of_lt_of_le (Order.lt_succ x.1) (le_max_left _ _)
    have hstep_f : ∀ x : W1, ∀ β < x, f β < step x := fun x β hβ =>
      show (f β).1 < max (Order.succ x.1) _ from
        lt_of_lt_of_le (Classical.choose_spec (exists_lt_of_countable_bound f x) β hβ) (le_max_right _ _)
    let seq : ℕ → W1 := fun n => step^[n] ⟨Order.succ α.1, ord_aleph1_isSuccLimit.succ_lt α.2⟩
    have hseq_mono : ∀ n, seq n < seq (n + 1) := fun n => by
      simpa [seq, Function.iterate_succ_apply'] using hstep_gt (seq n)
    obtain ⟨hβ_lt, hβ_lim⟩ := isSuccLimit_of_strictMono_iSup seq hseq_mono
    have hbdd : BddAbove (Set.range fun n : ℕ => (seq n).1) :=
      ⟨(Cardinal.aleph.{0} 1).ord, by rintro _ ⟨n, rfl⟩; exact (seq n).2.le⟩
    refine ⟨⟨⨆ n : ℕ, (seq n).1, hβ_lt⟩, ⟨hβ_lim, ?_⟩, ?_⟩
    · intro x hx
      have hex : ∃ n : ℕ, x < seq n := by
        by_contra hall; push Not at hall
        exact not_lt_of_ge (ciSup_le hall) (show x.1 < ⨆ n : ℕ, (seq n).1 from hx)
      obtain ⟨n, hn⟩ := hex
      have hfx : f x < seq (n + 1) := by
        simpa [seq, Function.iterate_succ_apply'] using hstep_f (seq n) x hn
      exact lt_of_lt_of_le hfx (le_ciSup hbdd (n + 1))
    · exact le_trans (Order.lt_succ α.1).le (le_ciSup hbdd 0)

private lemma club_inter (C : Set W1) (f : W1 → W1)
    (hC_cl : ∀ α : W1, Order.IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ C, β ≤ γ ∧ γ < α) → α ∈ C)
    (hC_unb : ∀ α : W1, ∃ β ∈ C, α ≤ β) :
    let D : Set W1 := C ∩ {α | Order.IsSuccLimit α.1 ∧ ∀ β < α, f β < α}
    (∀ α : W1, Order.IsSuccLimit α.1 → (∀ β < α, ∃ γ ∈ D, β ≤ γ ∧ γ < α) → α ∈ D) ∧
    (∀ α : W1, ∃ β ∈ D, α ≤ β) := by
  intro D
  obtain ⟨hE_cl, hE_unb⟩ := club_inter_closure f
  let E : Set W1 := {α | Order.IsSuccLimit α.1 ∧ ∀ β < α, f β < α}
  constructor
  · intro α hlim h
    exact ⟨hC_cl α hlim (fun β hβ => let ⟨γ, hγ, h1, h2⟩ := h β hβ; ⟨γ, hγ.1, h1, h2⟩),
           hE_cl α hlim (fun β hβ => let ⟨γ, hγ, h1, h2⟩ := h β hβ; ⟨γ, hγ.2, h1, h2⟩)⟩
  · intro α
    let step : W1 → W1 := fun x =>
      let c1 := Classical.choose (hC_unb ⟨Order.succ x.1, ord_aleph1_isSuccLimit.succ_lt x.2⟩)
      Classical.choose (hE_unb c1)
    let seq : ℕ → W1 := fun n => step^[n] α
    have hseq_step : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n α
    have hc_seq : ∀ n, ∃ x ∈ C, seq n < x ∧ x ≤ seq (n + 1) := by
      intro n
      have hc1 := Classical.choose_spec (hC_unb ⟨Order.succ (seq n).1,
        ord_aleph1_isSuccLimit.succ_lt (seq n).2⟩)
      have he1 := Classical.choose_spec (hE_unb (Classical.choose (hC_unb ⟨Order.succ (seq n).1,
        ord_aleph1_isSuccLimit.succ_lt (seq n).2⟩)))
      refine ⟨_, hc1.1, lt_of_lt_of_le (Order.lt_succ (seq n).1) hc1.2, ?_⟩
      rw [hseq_step n]
      exact he1.2
    have he_seq : ∀ n, seq (n + 1) ∈ E := by
      intro n
      rw [hseq_step n]
      exact (Classical.choose_spec (hE_unb _)).1
    have hseq_lt : ∀ n, seq n < seq (n + 1) := fun n =>
      let ⟨_, _, h1, h2⟩ := hc_seq n; lt_of_lt_of_le h1 h2
    obtain ⟨hβ_lt, hβ_lim⟩ := isSuccLimit_of_strictMono_iSup seq hseq_lt
    have hbdd : BddAbove (Set.range fun n : ℕ => (seq n).1) :=
      ⟨(Cardinal.aleph.{0} 1).ord, by rintro _ ⟨n, rfl⟩; exact (seq n).2.le⟩
    let β : W1 := ⟨⨆ n : ℕ, (seq n).1, hβ_lt⟩
    have hhex : ∀ x : W1, x < β → ∃ n : ℕ, x < seq n := by
      intro x hx
      by_contra hall; push Not at hall
      exact not_lt_of_ge (ciSup_le hall) (show x.1 < ⨆ n : ℕ, (seq n).1 from hx)
    have hβC : β ∈ C := hC_cl β hβ_lim fun x hx => by
      obtain ⟨n, hn⟩ := hhex x hx
      obtain ⟨y, hyC, h1, h2⟩ := hc_seq n
      exact ⟨y, hyC, le_trans hn.le h1.le,
        lt_of_le_of_lt h2 (lt_of_lt_of_le (hseq_lt (n + 1)) (le_ciSup hbdd (n + 2)))⟩
    have hβE : β ∈ E := hE_cl β hβ_lim fun x hx => by
      obtain ⟨n, hn⟩ := hhex x hx
      exact ⟨seq (n + 1), he_seq n, le_trans hn.le (hseq_lt n).le,
        lt_of_lt_of_le (hseq_lt (n + 1)) (le_ciSup hbdd (n + 2))⟩
    exact ⟨β, ⟨hβC, hβE⟩, le_ciSup hbdd 0⟩

theorem OMA.solution : type_of% @OMA.S_mo_513448.main := by
  classical
  dsimp only
  have hω_lt : Ordinal.omega0 < (Cardinal.aleph.{0} 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0, aleph1_eq_succ]
    exact Order.lt_succ ℵ₀
  let ωW : W1 := ⟨Ordinal.omega0, hω_lt⟩
  constructor
  · rintro ⟨A, hA⟩
    have hCω_cl : ∀ α : W1, Order.IsSuccLimit α.1 →
        (∀ β < α, ∃ γ ∈ ({x : W1 | ωW ≤ x} : Set W1), β ≤ γ ∧ γ < α) →
        α ∈ ({x : W1 | ωW ≤ x} : Set W1) := by
      intro α hlim h
      have hpos : (⟨0, lt_trans hlim.pos α.2⟩ : W1) < α := hlim.pos
      obtain ⟨γ, hγ, _, hγα⟩ := h ⟨0, lt_trans hlim.pos α.2⟩ hpos
      exact le_trans hγ hγα.le
    have hCω_unb : ∀ α : W1, ∃ β ∈ ({x : W1 | ωW ≤ x} : Set W1), α ≤ β := fun α =>
      ⟨⟨max ωW.1 α.1, max_lt ωW.2 α.2⟩,
        show ωW.1 ≤ max ωW.1 α.1 from le_max_left _ _,
        show α.1 ≤ max ωW.1 α.1 from le_max_right _ _⟩
    have hCH : #(Set ℕ) ≤ Cardinal.aleph.{0} 1 := by
      let enc : Set ℕ → Set W1 := fun s => {β : W1 | ∃ n ∈ s, β.1 = (n : Ordinal.{0})}
      have hhit : ∀ s : Set ℕ, ∃ α : W1, ({β : W1 | β < α ∧ β ∈ enc s} = A α) ∧ ωW ≤ α :=
        fun s => hA (enc s) {x : W1 | ωW ≤ x} ⟨hCω_cl, hCω_unb⟩
      let f : Set ℕ → W1 := fun s => Classical.choose (hhit s)
      have hfinj : Function.Injective f := by
        intro s t hst
        obtain ⟨hs, hsω⟩ := Classical.choose_spec (hhit s)
        obtain ⟨ht, htω⟩ := Classical.choose_spec (hhit t)
        have heq : {β : W1 | β < f s ∧ β ∈ enc s} = {β : W1 | β < f t ∧ β ∈ enc t} := by
          change {β : W1 | β < Classical.choose (hhit s) ∧ β ∈ enc s} =
            {β : W1 | β < Classical.choose (hhit t) ∧ β ∈ enc t}
          rw [hs, ht]
          exact congrArg A hst
        ext n
        have hn_lt : (n : Ordinal.{0}) < Ordinal.omega0 := Ordinal.natCast_lt_omega0 n
        let nW : W1 := ⟨(n : Ordinal.{0}), lt_trans hn_lt hω_lt⟩
        have hn_fs : nW < f s := lt_of_lt_of_le hn_lt hsω
        have hn_ft : nW < f t := lt_of_lt_of_le hn_lt htω
        have hmem := Set.ext_iff.mp heq nW
        simp only [Set.mem_ofPred_eq, enc, nW, hn_fs, hn_ft, true_and] at hmem
        constructor
        · intro hn
          obtain ⟨m, hm, hmn⟩ := hmem.mp ⟨n, hn, rfl⟩
          have : m = n := by exact_mod_cast hmn.symm
          rwa [← this]
        · intro hn
          obtain ⟨m, hm, hmn⟩ := hmem.mpr ⟨n, hn, rfl⟩
          have : m = n := by exact_mod_cast hmn.symm
          rwa [← this]
      have hle : Cardinal.lift.{1, 0} #(Set ℕ) ≤ #W1 := by
        have := Cardinal.mk_le_of_injective (f := fun s : ULift.{1} (Set ℕ) => f s.down)
          (fun _ _ h => ULift.ext _ _ (hfinj h))
        simpa [Cardinal.mk_uLift] using this
      rw [card_W1] at hle
      exact (Cardinal.lift_le.{1, 0}).mp hle
    let T : W1 → Set W1 := fun α =>
      if ∀ β < α, ∃ γ ∈ A α, γ < α ∧ β ≤ γ then A α ∩ {γ : W1 | γ < α} else {γ : W1 | γ < α}
    refine ⟨hCH, T, ?_, ?_⟩
    · intro α _
      dsimp only [T]
      split_ifs with h
      · exact ⟨fun _ hγ => hγ.2, fun β hβ => let ⟨γ, hγA, hγα, hβγ⟩ := h β hβ; ⟨γ, ⟨hγA, hγα⟩, hβγ⟩⟩
      · exact ⟨fun _ hγ => hγ, fun β hβ => ⟨β, hβ, le_rfl⟩⟩
    · intro X hX C ⟨hC_cl, hC_unb⟩
      let g : W1 → W1 := fun β => Classical.choose (hX β)
      obtain ⟨hD_cl, hD_unb⟩ := club_inter C g hC_cl hC_unb
      obtain ⟨α, hαA, hαC, hαlim, hαE⟩ := hA X _ ⟨hD_cl, hD_unb⟩
      have hcof : ∀ β < α, ∃ γ ∈ A α, γ < α ∧ β ≤ γ := by
        intro β hβ
        have hg := Classical.choose_spec (hX β)
        refine ⟨g β, ?_, hαE β hβ, hg.2⟩
        rw [← hαA]
        exact ⟨hαE β hβ, hg.1⟩
      refine ⟨α, ⟨hαlim, ?_⟩, hαC⟩
      dsimp only [T]
      rw [if_pos hcof]
      intro γ ⟨hγA, _⟩
      rw [← hαA] at hγA
      exact hγA.2
  · rintro ⟨hCH, T, hT_cof, hT_stat⟩
    have hcard_sigma : #(Σ β : W1, Set {γ : W1 // γ < β}) =
        Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
      refine le_antisymm ?_ ?_
      · calc #(Σ β : W1, Set {γ : W1 // γ < β})
            = Cardinal.sum fun β : W1 => #(Set {γ : W1 // γ < β}) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum fun _ : W1 => Cardinal.lift.{1, 0} #(Set ℕ) := by
              refine Cardinal.sum_le_sum _ _ fun β => ?_
              have hcnt : #{γ : W1 // γ < β} ≤ (ℵ₀ : Cardinal.{1}) := lt_aleph1_iff_countable β
              rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.lift_power]
              have hle2 : #{γ : W1 // γ < β} ≤ Cardinal.lift.{1, 0} #ℕ := by
                simpa [Cardinal.mk_nat] using hcnt
              simpa [Cardinal.lift_ofNat] using
                Cardinal.power_le_power_left (by norm_num : (2 : Cardinal.{1}) ≠ 0) hle2
          _ = #W1 * Cardinal.lift.{1, 0} #(Set ℕ) := by
              rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
          _ ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) *
                Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
              rw [card_W1]
              exact mul_le_mul' le_rfl ((Cardinal.lift_le.{1, 0}).mpr hCH)
          _ = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
              rw [← Cardinal.lift_mul, Cardinal.mul_eq_self (by
                rw [aleph1_eq_succ]; exact Order.le_succ _)]
      · have hinj : Function.Injective (fun β : W1 => (⟨β, ∅⟩ : Σ β : W1, Set {γ : W1 // γ < β})) :=
          fun _ _ h => congrArg Sigma.fst h
        rw [← card_W1]
        exact Cardinal.mk_le_of_injective hinj
    obtain ⟨π⟩ := Cardinal.eq.mp (card_W1.trans hcard_sigma.symm)
    let A : W1 → Set W1 := fun α =>
      {x : W1 | ∃ γ ∈ T α, ∃ hx : x < (π γ).1, ⟨x, hx⟩ ∈ (π γ).2}
    refine ⟨A, fun X C ⟨hC_cl, hC_unb⟩ => ?_⟩
    let c : W1 → W1 := fun β => π.symm ⟨β, {x : {γ : W1 // γ < β} | x.1 ∈ X}⟩
    have hc_inj : Function.Injective c := by
      intro β₁ β₂ h
      have := congrArg (fun γ => (π γ).1) h
      simpa [c] using this
    let Y : Set W1 := Set.range c
    have hY_unb : ∀ α : W1, ∃ β ∈ Y, α ≤ β := by
      intro α
      have hcnt : #{β : W1 // c β < α} ≤ (ℵ₀ : Cardinal.{1}) := by
        calc #{β : W1 // c β < α} ≤ #{γ : W1 // γ < α} :=
              Cardinal.mk_le_of_injective (f := fun b => ⟨c b.1, b.2⟩)
                (fun _ _ h => Subtype.ext (hc_inj (congrArg Subtype.val h)))
          _ ≤ ℵ₀ := lt_aleph1_iff_countable α
      have hlt : ¬ ∀ β : W1, c β < α := by
        intro hall
        have hle : #W1 ≤ (ℵ₀ : Cardinal.{1}) := by
          calc #W1 = #{β : W1 // c β < α} :=
                Cardinal.mk_congr (Equiv.subtypeUnivEquiv hall).symm
            _ ≤ ℵ₀ := hcnt
        rw [card_W1] at hle
        have hle0 : Cardinal.aleph.{0} 1 ≤ (ℵ₀ : Cardinal.{0}) := by
          simp at hle
        rw [aleph1_eq_succ] at hle0
        exact not_lt_of_ge hle0 (Order.lt_succ ℵ₀)
      push Not at hlt
      obtain ⟨β, hβ⟩ := hlt
      exact ⟨c β, ⟨β, rfl⟩, hβ⟩
    let g : W1 → W1 := fun x =>
      Classical.choose (exists_lt_of_countable_bound c ⟨Order.succ x.1, ord_aleph1_isSuccLimit.succ_lt x.2⟩)
    have hg_gt : ∀ x β : W1, β ≤ x → c β < g x := fun x β hβ =>
      Classical.choose_spec (exists_lt_of_countable_bound c
        ⟨Order.succ x.1, ord_aleph1_isSuccLimit.succ_lt x.2⟩) β (lt_of_le_of_lt hβ (Order.lt_succ x.1))
    let f : W1 → W1 := fun β => max (g β) (π β).1
    obtain ⟨hD_cl, hD_unb⟩ := club_inter C f hC_cl hC_unb
    obtain ⟨α, ⟨hα_lim, hTsub⟩, hαC, ⟨_, hαE⟩⟩ := hT_stat Y hY_unb _ ⟨hD_cl, hD_unb⟩
    have hmem_pair : ∀ (p : Σ β : W1, Set {w : W1 // w < β}) (β : W1) (x : W1) (hx : x < p.1),
        p = ⟨β, {z : {w : W1 // w < β} | z.1 ∈ X}⟩ → (⟨x, hx⟩ ∈ p.2 ↔ x ∈ X) := by
      rintro _ β x hx rfl; rfl
    refine ⟨α, ?_, hαC⟩
    ext x
    simp only [Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨hxα, hxX⟩
      have hgx_lt : g x < α := lt_of_le_of_lt (le_max_left _ _) (hαE x hxα)
      obtain ⟨γ, hγT, hgx_le⟩ := (hT_cof α hα_lim).2 (g x) hgx_lt
      obtain ⟨β, hβ⟩ := hTsub hγT
      have hxb : x < β := by
        by_contra hle; push Not at hle
        have := hg_gt x β hle
        rw [hβ] at this
        exact not_lt_of_ge hgx_le this
      have hπγ : π γ = ⟨β, {z : {w : W1 // w < β} | z.1 ∈ X}⟩ := by rw [← hβ]; simp [c]
      have hxγ : x < (π γ).1 := by rwa [hπγ]
      exact ⟨γ, hγT, hxγ, (hmem_pair (π γ) β x hxγ hπγ).mpr hxX⟩
    · rintro ⟨γ, hγT, hxγ, hxmem⟩
      obtain ⟨β, hβ⟩ := hTsub hγT
      have hπγ : π γ = ⟨β, {z : {w : W1 // w < β} | z.1 ∈ X}⟩ := by rw [← hβ]; simp [c]
      have hβ_lt : β < α := by
        have h1 : γ < α := (hT_cof α hα_lim).1 γ hγT
        have h2 : (π γ).1 < α := lt_of_le_of_lt (le_max_right _ _) (hαE γ h1)
        simpa [hπγ] using h2
      have hxb : x < β := by simpa [hπγ] using hxγ
      exact ⟨lt_trans hxb hβ_lt, (hmem_pair (π γ) β x hxγ hπγ).mp hxmem⟩
