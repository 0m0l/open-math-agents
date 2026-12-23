import OMAReductions.R_Erdos1173_erdos_1173_R1

/-
# Proof of `Erdos1173.erdos_1173.R1.H1`

Proves the regular small-image case of Hajnal's set mapping theorem on `ω_{ω+1}`:
if `f : (ω_{ω+1}).ToType → Set (ω_{ω+1}).ToType` has `#{α | #(f α) < ℵ_ω} = ℵ_{ω+1}`,
then there exists an `f`-free set `Y` of cardinality `ℵ_{ω+1}`.

Proof outline:
1. Every cardinal `< ℵ_ω` is `≤ ℵ_n` for some `n : ℕ`. Since `ℵ_{ω+1} = Order.succ ℵ_ω` and
   `ℵ₀ * ℵ_ω = ℵ_ω < ℵ_{ω+1}`, some `S_n = {α | #(f α) ≤ ℵ_n}` has cardinality `ℵ_{ω+1}`.
2. For any subset `A ⊆ S_n` with `#A ≤ ℵ_ω`, its closure `cl A` under `x ↦ f x ∩ S_n` satisfies
   `#(cl A) ≤ ℵ_ω < ℵ_{ω+1} = #S_n`, so `S_n \ cl A` is nonempty.
3. By transfinite recursion (`WellFounded.fix`) on `ξ : (ω_{ω+1}).ToType` (whose initial segments
   `Iio ξ` all have cardinality `≤ ℵ_ω`), pick `y ξ ∈ S_n \ cl {y η | η < ξ}`. Then `y` is
   injective and `y ξ ∉ f (y η)` for all `η < ξ`.
4. By a second transfinite recursion on `ξ`, greedily color `y ξ` using `(ℵ_{n+1}).out` so that
   `c ξ ≠ c η` whenever `η < ξ` and `y η ∈ f (y ξ)` (at most `ℵ_n < ℵ_{n+1}` forbidden colors).
5. Every color class `Y_γ = {y ξ | c ξ = γ}` is `f`-free, and since `ℵ_{n+1} * ℵ_ω = ℵ_ω < ℵ_{ω+1}`,
   some color class `Y_γ` has cardinality `ℵ_{ω+1}`.
-/

namespace OMA.P_Erdos1173_erdos_1173_R1_H1

open Cardinal Ordinal Set
open scoped Cardinal Ordinal

private abbrev T := (ω_ (ω + 1 : Ordinal.{0})).ToType

private lemma mk_T : #T = ℵ_ (ω + 1 : Ordinal.{0}) := by
  rw [mk_toType, Ordinal.card_omega]

private lemma lt_aleph_omega_succ_iff {c : Cardinal.{0}} :
    c < ℵ_ (ω + 1 : Ordinal.{0}) ↔ c ≤ ℵ_ (ω : Ordinal.{0}) := by
  rw [← Cardinal.succ_aleph, Order.lt_succ_iff]

private lemma aleph_omega_mul_self :
    ℵ_ (ω : Ordinal.{0}) * ℵ_ (ω : Ordinal.{0}) = ℵ_ (ω : Ordinal.{0}) :=
  Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)

private lemma exists_nat_le_of_lt_aleph_omega {c : Cardinal.{0}}
    (hc : c < ℵ_ (ω : Ordinal.{0})) : ∃ n : ℕ, c ≤ ℵ_ (n : Ordinal.{0}) := by
  by_cases h0 : c < ℵ₀
  · exact ⟨0, by simpa [Cardinal.aleph_zero] using h0.le⟩
  · push Not at h0
    have hω_le : (ω : Ordinal.{0}) ≤ c.ord := by
      rw [← Cardinal.ord_aleph0]
      exact Cardinal.ord_le_ord.mpr h0
    have hmem : c.ord ∈ Set.range Ordinal.omega :=
      Ordinal.mem_range_omega_iff.mpr ⟨hω_le, Ordinal.isInitial_ord c⟩
    obtain ⟨β, hβ⟩ := hmem
    have hc_eq : ℵ_ β = c := by
      have := congrArg Ordinal.card hβ
      simpa [Ordinal.card_omega, Cardinal.card_ord] using this
    have hβ_lt : β < (ω : Ordinal.{0}) :=
      Cardinal.aleph_lt_aleph.mp (hc_eq.symm ▸ hc)
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ_lt
    exact ⟨n, hc_eq.symm.le⟩

private lemma mk_Iio_T_le (ξ : T) : #(Set.Iio ξ) ≤ ℵ_ (ω : Ordinal.{0}) := by
  rw [← lt_aleph_omega_succ_iff, ← mk_T]
  apply mk_Iio_lt ξ
  rw [mk_T, Cardinal.ord_aleph]
  exact (Ordinal.type_toType (ω_ (ω + 1 : Ordinal.{0}))).symm

theorem main : OMA.R_Erdos1173_erdos_1173_R1.H1 := by
  classical
  intro f hS_card
  let S : Set T := {α : T | #(f α) < ℵ_ (ω : Ordinal.{0})}
  let Sn : ℕ → Set T := fun n => {α : T | #(f α) ≤ ℵ_ (n : Ordinal.{0})}
  -- Step 1: Pigeonhole over `n : ℕ` to find a uniform bound `ℵ_n`
  have hSn_exists : ∃ n : ℕ, #(Sn n) = ℵ_ (ω + 1 : Ordinal.{0}) := by
    by_contra hall
    push Not at hall
    have hle : ∀ n : ℕ, #(Sn n) ≤ ℵ_ (ω : Ordinal.{0}) := fun n =>
      lt_aleph_omega_succ_iff.mp (lt_of_le_of_ne (mk_T ▸ Cardinal.mk_set_le _) (hall n))
    have hsub : S ⊆ ⋃ n : ℕ, Sn n := by
      intro α hα
      obtain ⟨n, hn⟩ := exists_nat_le_of_lt_aleph_omega hα
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    have hS_le : #S ≤ ℵ_ (ω : Ordinal.{0}) := by
      calc #S ≤ #(⋃ n : ℕ, Sn n : Set T) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #ℕ * ⨆ n : ℕ, #(Sn n) := Cardinal.mk_iUnion_le Sn
        _ ≤ ℵ_ (ω : Ordinal.{0}) * ℵ_ (ω : Ordinal.{0}) :=
            mul_le_mul' (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_le_aleph _) (ciSup_le hle)
        _ = ℵ_ (ω : Ordinal.{0}) := aleph_omega_mul_self
    have hlt : ℵ_ (ω : Ordinal.{0}) < ℵ_ (ω + 1 : Ordinal.{0}) :=
      Cardinal.aleph_lt_aleph.mpr (Order.lt_succ ω)
    exact not_lt_of_ge hS_le (hS_card ▸ hlt)
  obtain ⟨n, hSn_card⟩ := hSn_exists
  -- Step 2: `f`-closure operator inside `Sn n`
  let step : Set T → Set T := fun B => B ∪ ⋃ x ∈ B, (f x ∩ Sn n)
  let iter : ℕ → Set T → Set T := fun k A => step^[k] A
  let cl : Set T → Set T := fun A => ⋃ k : ℕ, iter k A
  have h_sub_cl : ∀ A : Set T, A ⊆ cl A := fun A x hx =>
    Set.mem_iUnion.mpr ⟨0, hx⟩
  have h_cl_closed : ∀ (A : Set T) {x z : T}, x ∈ cl A → z ∈ f x → z ∈ Sn n → z ∈ cl A := by
    intro A x z hx hzx hzSn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    rw [show iter (k + 1) A = step (iter k A) from Function.iterate_succ_apply' step k A]
    exact Or.inr (Set.mem_biUnion hk ⟨hzx, hzSn⟩)
  have h_step_le : ∀ B : Set T, B ⊆ Sn n → #B ≤ ℵ_ (ω : Ordinal.{0}) →
      step B ⊆ Sn n ∧ #(step B) ≤ ℵ_ (ω : Ordinal.{0}) := by
    intro B hBsub hBcard
    refine ⟨?_, ?_⟩
    · rintro z (hz | hz)
      · exact hBsub hz
      · obtain ⟨x, _, _, hzSn⟩ := Set.mem_iUnion₂.mp hz
        exact hzSn
    · have hunion_le : #(⋃ x ∈ B, (f x ∩ Sn n) : Set T) ≤ ℵ_ (ω : Ordinal.{0}) := by
        by_cases hBne : B.Nonempty
        · have : Nonempty B := hBne.to_subtype
          have hfx : ∀ x : B, #(f x.1 ∩ Sn n : Set T) ≤ ℵ_ (ω : Ordinal.{0}) := fun x =>
            (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans
              ((hBsub x.2).trans (Cardinal.aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 n).le))
          calc #(⋃ x ∈ B, (f x ∩ Sn n) : Set T)
              ≤ #B * ⨆ x : B, #(f x.1 ∩ Sn n : Set T) :=
                Cardinal.mk_biUnion_le (fun x => f x ∩ Sn n) B
            _ ≤ ℵ_ (ω : Ordinal.{0}) * ℵ_ (ω : Ordinal.{0}) :=
                mul_le_mul' hBcard (ciSup_le hfx)
            _ = ℵ_ (ω : Ordinal.{0}) := aleph_omega_mul_self
        · rw [Set.not_nonempty_iff_eq_empty.mp hBne]
          simp
      calc #(step B) ≤ #B + #(⋃ x ∈ B, (f x ∩ Sn n) : Set T) := Cardinal.mk_union_le _ _
        _ ≤ ℵ_ (ω : Ordinal.{0}) + ℵ_ (ω : Ordinal.{0}) := add_le_add hBcard hunion_le
        _ = ℵ_ (ω : Ordinal.{0}) := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph _)
  have h_cl_le : ∀ A : Set T, A ⊆ Sn n → #A ≤ ℵ_ (ω : Ordinal.{0}) →
      #(cl A) ≤ ℵ_ (ω : Ordinal.{0}) := by
    intro A hAsub hAcard
    have hiter : ∀ k : ℕ, iter k A ⊆ Sn n ∧ #(iter k A) ≤ ℵ_ (ω : Ordinal.{0}) := by
      intro k
      induction k with
      | zero => exact ⟨hAsub, hAcard⟩
      | succ k ih =>
        rw [show iter (k + 1) A = step (iter k A) from Function.iterate_succ_apply' step k A]
        exact h_step_le _ ih.1 ih.2
    calc #(cl A) ≤ #ℕ * ⨆ k : ℕ, #(iter k A) := Cardinal.mk_iUnion_le (fun k => iter k A)
      _ ≤ ℵ_ (ω : Ordinal.{0}) * ℵ_ (ω : Ordinal.{0}) :=
          mul_le_mul' (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_le_aleph _)
            (ciSup_le fun k => (hiter k).2)
      _ = ℵ_ (ω : Ordinal.{0}) := aleph_omega_mul_self
  have h_exists_outside : ∀ A : Set T, A ⊆ Sn n → #A ≤ ℵ_ (ω : Ordinal.{0}) →
      ∃ z : Sn n, z.1 ∉ cl A := by
    intro A hAsub hAcard
    by_contra hnone
    push Not at hnone
    have hsub : Sn n ⊆ cl A := fun z hz => hnone ⟨z, hz⟩
    have hle : #(Sn n) ≤ ℵ_ (ω : Ordinal.{0}) :=
      (Cardinal.mk_le_mk_of_subset hsub).trans (h_cl_le A hAsub hAcard)
    have hlt : ℵ_ (ω : Ordinal.{0}) < ℵ_ (ω + 1 : Ordinal.{0}) :=
      Cardinal.aleph_lt_aleph.mpr (Order.lt_succ ω)
    exact not_lt_of_ge hle (hSn_card ▸ hlt)
  -- Step 3: Transfinite recursion to pick `y : T → Sn n` with no forward edges
  let prevSet : ∀ ξ : T, (∀ η : T, η < ξ → Sn n) → Set T :=
    fun ξ rec => {z : T | ∃ (η : T) (h : η < ξ), (rec η h).1 = z}
  have hprev_sub : ∀ ξ rec, prevSet ξ rec ⊆ Sn n := by
    rintro ξ rec z ⟨η, h, rfl⟩
    exact (rec η h).2
  have hprev_card : ∀ ξ rec, #(prevSet ξ rec) ≤ ℵ_ (ω : Ordinal.{0}) := by
    intro ξ rec
    let g : Set.Iio ξ → prevSet ξ rec := fun η => ⟨(rec η.1 η.2).1, ⟨η.1, η.2, rfl⟩⟩
    have hgsurj : Function.Surjective g := by
      rintro ⟨z, ⟨η, h, rfl⟩⟩
      exact ⟨⟨η, h⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective hgsurj).trans (mk_Iio_T_le ξ)
  let stepY : ∀ ξ : T, (∀ η : T, η < ξ → Sn n) → Sn n :=
    fun ξ rec => Classical.choose (h_exists_outside (prevSet ξ rec) (hprev_sub ξ rec) (hprev_card ξ rec))
  let y : T → Sn n := WellFounded.fix (wellFounded_lt (α := T)) stepY
  have hy_spec : ∀ ξ : T, (y ξ).1 ∉ cl (prevSet ξ (fun η _ => y η)) := by
    intro ξ
    have hfix : y ξ = stepY ξ (fun η _ => y η) :=
      WellFounded.fix_eq (wellFounded_lt (α := T)) stepY ξ
    rw [hfix]
    exact Classical.choose_spec
      (h_exists_outside (prevSet ξ (fun η _ => y η))
        (hprev_sub ξ (fun η _ => y η)) (hprev_card ξ (fun η _ => y η)))
  have hy_inj : Function.Injective (fun ξ : T => (y ξ).1) := by
    intro η ξ heq
    dsimp only at heq
    rcases lt_trichotomy η ξ with hlt | rfl | hgt
    · exfalso
      have hmem : (y η).1 ∈ cl (prevSet ξ (fun η' _ => y η')) :=
        h_sub_cl _ ⟨η, hlt, rfl⟩
      rw [heq] at hmem
      exact hy_spec ξ hmem
    · rfl
    · exfalso
      have hmem : (y ξ).1 ∈ cl (prevSet η (fun η' _ => y η')) :=
        h_sub_cl _ ⟨ξ, hgt, rfl⟩
      rw [← heq] at hmem
      exact hy_spec η hmem
  have hy_no_forward : ∀ {η ξ : T}, η < ξ → (y ξ).1 ∉ f (y η).1 := by
    intro η ξ hlt hmem
    have hη_cl : (y η).1 ∈ cl (prevSet ξ (fun η' _ => y η')) :=
      h_sub_cl _ ⟨η, hlt, rfl⟩
    exact hy_spec ξ (h_cl_closed _ hη_cl hmem (y ξ).2)
  -- Step 4: Greedy coloring of `y` with `ℵ_{n+1}` colors to eliminate backward edges
  let Color : Type := (ℵ_ ((n + 1 : ℕ) : Ordinal.{0})).out
  have hColor_card : #Color = ℵ_ ((n + 1 : ℕ) : Ordinal.{0}) := Cardinal.mk_out _
  have hColor_ne : Nonempty Color := by
    rw [← Cardinal.mk_ne_zero_iff, hColor_card]
    exact (lt_of_lt_of_le Cardinal.aleph0_pos (Cardinal.aleph0_le_aleph _)).ne'
  have h_exists_color : ∀ (ξ : T) (rec : ∀ η : T, η < ξ → Color),
      ∃ γ : Color, ∀ (η : T) (h : η < ξ), (y η).1 ∈ f (y ξ).1 → rec η h ≠ γ := by
    intro ξ rec
    let Forb : Set Color :=
      {γ : Color | ∃ (η : T) (h : η < ξ), (y η).1 ∈ f (y ξ).1 ∧ rec η h = γ}
    let Back : Set T := {η : T | η < ξ ∧ (y η).1 ∈ f (y ξ).1}
    have hBack_le : #Back ≤ #(f (y ξ).1) := by
      let emb : Back → f (y ξ).1 := fun η => ⟨(y η.1).1, η.2.2⟩
      have hemb_inj : Function.Injective emb := fun a b hab =>
        Subtype.ext (hy_inj (congrArg (Subtype.val : f (y ξ).1 → T) hab))
      exact Cardinal.mk_le_of_injective hemb_inj
    have hForb_le : #Forb ≤ #Back := by
      let surj : Back → Forb := fun η => ⟨rec η.1 η.2.1, ⟨η.1, η.2.1, η.2.2, rfl⟩⟩
      have hsurj : Function.Surjective surj := by
        rintro ⟨γ, ⟨η, hlt, hmem, rfl⟩⟩
        exact ⟨⟨η, hlt, hmem⟩, rfl⟩
      exact Cardinal.mk_le_of_surjective hsurj
    have hForb_lt : #Forb < #Color := by
      calc #Forb ≤ #Back := hForb_le
        _ ≤ #(f (y ξ).1) := hBack_le
        _ ≤ ℵ_ (n : Ordinal.{0}) := (y ξ).2
        _ < ℵ_ ((n + 1 : ℕ) : Ordinal.{0}) :=
            Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.lt_succ_self n)
        _ = #Color := hColor_card.symm
    by_contra hnone
    push Not at hnone
    have huniv : (Set.univ : Set Color) ⊆ Forb := by
      intro γ _
      obtain ⟨η, hlt, hmem, heq⟩ := hnone γ
      exact ⟨η, hlt, hmem, heq⟩
    have hle : #Color ≤ #Forb := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.mk_le_mk_of_subset huniv
    exact not_lt_of_ge hle hForb_lt
  let stepC : ∀ ξ : T, (∀ η : T, η < ξ → Color) → Color :=
    fun ξ rec => Classical.choose (h_exists_color ξ rec)
  let c : T → Color := WellFounded.fix (wellFounded_lt (α := T)) stepC
  have hc_spec : ∀ {η ξ : T}, η < ξ → (y η).1 ∈ f (y ξ).1 → c η ≠ c ξ := by
    intro η ξ hlt hmem
    have hfix : c ξ = stepC ξ (fun η' _ => c η') :=
      WellFounded.fix_eq (wellFounded_lt (α := T)) stepC ξ
    rw [hfix]
    exact Classical.choose_spec (h_exists_color ξ (fun η' _ => c η')) η hlt hmem
  -- Step 5: Pick a color class of cardinality `ℵ_{ω+1}`
  let Y : Color → Set T := fun γ => {z : T | ∃ ξ : T, (y ξ).1 = z ∧ c ξ = γ}
  have hY_free : ∀ γ : Color, Erdos1173.IsFreeSet f (Y γ) := by
    rintro γ u ⟨ξ, rfl, hξ⟩ v ⟨η, rfl, hη⟩ hne
    have hξne : ξ ≠ η := fun h => hne (congrArg (fun t => (y t).1) h)
    rcases lt_or_gt_of_ne hξne with hlt | hgt
    · exact hy_no_forward hlt
    · intro hmem
      exact hc_spec hgt hmem (hη.trans hξ.symm)
  have hY_exists : ∃ γ : Color, #(Y γ) = ℵ_ (ω + 1 : Ordinal.{0}) := by
    by_contra hall
    push Not at hall
    have hle : ∀ γ : Color, #(Y γ) ≤ ℵ_ (ω : Ordinal.{0}) := fun γ =>
      lt_aleph_omega_succ_iff.mp (lt_of_le_of_ne (mk_T ▸ Cardinal.mk_set_le _) (hall γ))
    have hrange_eq : Set.range (fun ξ : T => (y ξ).1) = ⋃ γ : Color, Y γ := by
      ext z
      simp only [Set.mem_range, Set.mem_iUnion, Y]
      constructor
      · rintro ⟨ξ, rfl⟩; exact ⟨c ξ, ξ, rfl, rfl⟩
      · rintro ⟨_, ξ, rfl, _⟩; exact ⟨ξ, rfl⟩
    have hrange_card : #(Set.range (fun ξ : T => (y ξ).1)) = ℵ_ (ω + 1 : Ordinal.{0}) := by
      rw [Cardinal.mk_range_eq _ hy_inj, mk_T]
    have hle_ω : #(Set.range (fun ξ : T => (y ξ).1)) ≤ ℵ_ (ω : Ordinal.{0}) := by
      rw [hrange_eq]
      calc #(⋃ γ : Color, Y γ : Set T)
          ≤ #Color * ⨆ γ : Color, #(Y γ) := Cardinal.mk_iUnion_le Y
        _ ≤ ℵ_ (ω : Ordinal.{0}) * ℵ_ (ω : Ordinal.{0}) :=
            mul_le_mul' (hColor_card ▸ Cardinal.aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 (n + 1)).le)
              (ciSup_le hle)
        _ = ℵ_ (ω : Ordinal.{0}) := aleph_omega_mul_self
    have hlt : ℵ_ (ω : Ordinal.{0}) < ℵ_ (ω + 1 : Ordinal.{0}) :=
      Cardinal.aleph_lt_aleph.mpr (Order.lt_succ ω)
    exact not_lt_of_ge hle_ω (hrange_card ▸ hlt)
  obtain ⟨γ, hγ⟩ := hY_exists
  exact ⟨Y γ, hY_free γ, hγ⟩

end OMA.P_Erdos1173_erdos_1173_R1_H1

theorem OMA.solution : OMA.R_Erdos1173_erdos_1173_R1.H1 :=
  OMA.P_Erdos1173_erdos_1173_R1_H1.main
