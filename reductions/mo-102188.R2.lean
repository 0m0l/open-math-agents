import OMAStatements.S_mo_102188

-- Reduction mo-102188.R2 of Limiting distribution of the cardinal of a Markovian set
-- Credit: @treybeathard-jpg
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_102188_R2


open OMA.S_mo_102188 MeasureTheory ProbabilityTheory Filter
open scoped unitInterval Topology NNReal

open OMA.S_mo_102188
open MeasureTheory
open scoped unitInterval

namespace QueueMeasurability

private lemma update_mem {α : Type*} [LinearOrder α] (s : Finset α) (u v x : α) :
    x ∈ update s u v ↔ x ∈ insert u s ∧
      ¬ (v < x ∧ ∀ y ∈ insert u s, v < y → x ≤ y) := by
  let t := insert u s
  let r := t.filter fun y => v < y
  change x ∈ (if h : r.Nonempty then t.erase (r.min' h) else t) ↔ _
  by_cases h : r.Nonempty
  · rw [dif_pos h, Finset.mem_erase]
    have hm := Finset.mem_filter.mp (Finset.min'_mem r h)
    constructor
    · rintro ⟨hne, hxt⟩
      refine ⟨hxt, ?_⟩
      rintro ⟨hvx, hmin⟩
      apply hne
      exact le_antisymm (hmin _ hm.1 hm.2)
        (r.min'_le _ (Finset.mem_filter.mpr ⟨hxt, hvx⟩))
    · rintro ⟨hxt, hnot⟩
      refine ⟨?_, hxt⟩
      intro he
      apply hnot
      rw [he]
      exact ⟨hm.2, fun y hyt hvy => r.min'_le y (Finset.mem_filter.mpr ⟨hyt, hvy⟩)⟩
  · rw [dif_neg h]
    refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
    rintro ⟨hvx, _⟩
    exact h ⟨x, Finset.mem_filter.mpr ⟨hx, hvx⟩⟩

private lemma configuration_support {α : Type*} [LinearOrder α] (w : ℕ → α) :
    ∀ n x, x ∈ configuration w n → ∃ i ≤ 2 * n, w i = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact ⟨0, by omega, (Finset.mem_singleton.mp hx).symm⟩
  | succ n ih =>
    intro x hx
    rw [configuration, update_mem] at hx
    rcases Finset.mem_insert.mp hx.1 with he | hprev
    · exact ⟨2 * n + 1, by omega, he.symm⟩
    · obtain ⟨i, hi, hval⟩ := ih x hprev
      exact ⟨i, by omega, hval⟩

private lemma agrees_le {α : Type*} [LinearOrder α] {M : ℕ} {w z : ℕ → α}
    (h : ∀ i j, i ≤ M → j ≤ M → (w i < w j ↔ z i < z j)) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    w i ≤ w j ↔ z i ≤ z j := by
  simpa only [not_lt] using not_congr (h j i hj hi)

private lemma agrees_eq {α : Type*} [LinearOrder α] {M : ℕ} {w z : ℕ → α}
    (h : ∀ i j, i ≤ M → j ≤ M → (w i < w j ↔ z i < z j)) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    w i = w j ↔ z i = z j := by
  rw [le_antisymm_iff, le_antisymm_iff, agrees_le h hi hj, agrees_le h hj hi]

private lemma configuration_mem_agrees {α : Type*} [LinearOrder α] {M : ℕ}
    {w z : ℕ → α} (h : ∀ i j, i ≤ M → j ≤ M → (w i < w j ↔ z i < z j)) :
    ∀ n, 2 * n ≤ M → ∀ i, i ≤ M →
      (w i ∈ configuration w n ↔ z i ∈ configuration z n) := by
  intro n
  induction n with
  | zero =>
    intro hn i hi
    simpa only [configuration, Finset.mem_singleton] using agrees_eq h hi hn
  | succ n ih =>
    intro hn i hi
    let u := 2 * n + 1
    let v := 2 * n + 2
    have hu : u ≤ M := by dsimp [u]; omega
    have hv : v ≤ M := by dsimp [v]; omega
    let tw := insert (w u) (configuration w n)
    let tz := insert (z u) (configuration z n)
    have ht (j : ℕ) (hj : j ≤ M) : w j ∈ tw ↔ z j ∈ tz := by
      simp only [tw, tz, Finset.mem_insert]
      rw [agrees_eq h hj hu, ih (by omega) j hj]
    have support (a : ℕ → α) (x : α) (hx : x ∈ insert (a u) (configuration a n)) :
        ∃ j ≤ M, a j = x := by
      rcases Finset.mem_insert.mp hx with he | hprev
      · exact ⟨u, hu, he.symm⟩
      · obtain ⟨j, hj, hval⟩ := configuration_support a n x hprev
        exact ⟨j, by omega, hval⟩
    have hminimal :
        (∀ y ∈ tw, w v < y → w i ≤ y) ↔ (∀ y ∈ tz, z v < y → z i ≤ y) := by
      constructor
      · intro hw y hy hlt
        obtain ⟨j, hj, rfl⟩ := support z y hy
        exact (agrees_le h hi hj).mp (hw _ ((ht j hj).mpr hy) ((h v j hv hj).mpr hlt))
      · intro hz y hy hlt
        obtain ⟨j, hj, rfl⟩ := support w y hy
        exact (agrees_le h hi hj).mpr (hz _ ((ht j hj).mp hy) ((h v j hv hj).mp hlt))
    rw [configuration, configuration, update_mem, update_mem]
    change (w i ∈ tw ∧ ¬ (w v < w i ∧ ∀ y ∈ tw, w v < y → w i ≤ y)) ↔
      (z i ∈ tz ∧ ¬ (z v < z i ∧ ∀ y ∈ tz, z v < y → z i ≤ y))
    rw [ht i hi, h v i hv hi, hminimal]

private lemma configuration_card_agrees {α : Type*} [LinearOrder α] {M n : ℕ}
    {w z : ℕ → α} (h : ∀ i j, i ≤ M → j ≤ M → (w i < w j ↔ z i < z j)) (hn : 2 * n ≤ M) :
    (configuration w n).card = (configuration z n).card := by
  classical
  let pick : ∀ x ∈ configuration w n, ℕ := fun x hx =>
    Classical.choose (configuration_support w n x hx)
  have pick_bound (x : α) (hx : x ∈ configuration w n) : pick x hx ≤ M :=
    le_trans (Classical.choose_spec (configuration_support w n x hx)).1 hn
  have pick_value (x : α) (hx : x ∈ configuration w n) : w (pick x hx) = x :=
    (Classical.choose_spec (configuration_support w n x hx)).2
  refine Finset.card_bij (fun x hx => z (pick x hx)) ?_ ?_ ?_
  · intro x hx
    exact (configuration_mem_agrees h n hn _ (pick_bound x hx)).mp (by rwa [pick_value x hx])
  · intro x hx y hy he
    change z (pick x hx) = z (pick y hy) at he
    have he' := (agrees_eq h (pick_bound x hx) (pick_bound y hy)).mpr he
    simpa only [pick_value] using he'
  · intro y hy
    obtain ⟨i, hi, hval⟩ := configuration_support z n y hy
    have hi' := le_trans hi hn
    have hx : w i ∈ configuration w n :=
      (configuration_mem_agrees h n hn i hi').mpr (by rwa [hval])
    refine ⟨w i, hx, ?_⟩
    rw [← hval]
    exact (agrees_eq h (pick_bound (w i) hx) hi').mp (pick_value (w i) hx)

theorem card_measurable (n : ℕ) : Measurable (fun w : ℕ → I => (configuration w n).card) := by
  classical
  let table : (ℕ → I) → (Fin (2*n+1) → Fin (2*n+1) → Prop) :=
    fun w i j => w i < w j
  have ht : Measurable table := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply (i : ℕ)).lt (measurable_pi_apply (j : ℕ))
  let read : (Fin (2*n+1) → Fin (2*n+1) → Prop) → ℕ := fun t =>
    if h : ∃ w, table w = t then (configuration (Classical.choose h) n).card else 0
  convert (measurable_of_finite read).comp ht using 1
  funext w
  change (configuration w n).card = read (table w)
  dsimp only [read]
  rw [dif_pos ⟨w, rfl⟩]
  apply configuration_card_agrees _ (le_refl (2*n))
  intro i j hi hj
  have he := Classical.choose_spec (show ∃ z, table z = table w from ⟨w, rfl⟩)
  exact (congrFun (congrFun he ⟨i, by omega⟩) ⟨j, by omega⟩).symm.to_iff

end QueueMeasurability

variable {α : Type} [LinearOrder α]

section Erasure

variable (eraseRight : Finset α → α → Finset α)
variable (hEraseRight : ∀ s v, eraseRight s v =
  if h : (s.filter (fun x => v < x)).Nonempty then
    s.erase ((s.filter (fun x => v < x)).min' h)
  else s)

include hEraseRight

private theorem eraseRight_subset (s : Finset α) (v : α) : eraseRight s v ⊆ s := by
  rw [hEraseRight]
  split
  · exact Finset.erase_subset _ _
  · exact fun _ h => h

private theorem eraseRight_card_drop (s : Finset α) (v : α) :
    s.card ≤ (eraseRight s v).card + 1 := by
  rw [hEraseRight]
  split
  · rename_i h
    exact (Finset.card_erase_add_one
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).symm.le
  · omega

private theorem eraseRight_mono {s t : Finset α} (h : s ⊆ t) (v : α) :
    eraseRight s v ⊆ eraseRight t v := by
  have hf : s.filter (fun x => v < x) ⊆ t.filter (fun x => v < x) :=
    Finset.filter_subset_filter _ h
  rw [hEraseRight, hEraseRight]
  by_cases ht : (t.filter (fun x => v < x)).Nonempty
  · rw [dif_pos ht]
    have htm := Finset.min'_mem _ ht
    by_cases hs : (s.filter (fun x => v < x)).Nonempty
    · rw [dif_pos hs]
      intro x hx
      obtain ⟨hxs_ne, hxs⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨?_, h hxs⟩
      intro hxt
      have htms : (t.filter (fun z => v < z)).min' ht ∈
          s.filter (fun z => v < z) :=
        Finset.mem_filter.mpr ⟨hxt ▸ hxs, (Finset.mem_filter.mp htm).2⟩
      have hsle := Finset.min'_le _ _ htms
      have htle := Finset.min'_le _ _ (hf (Finset.min'_mem _ hs))
      exact hxs_ne (hxt.trans (le_antisymm htle hsle))
    · rw [dif_neg hs]
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, h hx⟩
      intro hxt
      exact hs ⟨_, Finset.mem_filter.mpr ⟨hxt ▸ hx, (Finset.mem_filter.mp htm).2⟩⟩
  · have hs : ¬ (s.filter (fun x => v < x)).Nonempty :=
      fun hs => ht (hs.mono hf)
    rw [dif_neg ht, dif_neg hs]
    exact h

private theorem eraseRight_card_gap {s t : Finset α} (h : s ⊆ t) (v : α) :
    (eraseRight t v).card + s.card ≤ t.card + (eraseRight s v).card := by
  by_cases hs : (s.filter (fun x => v < x)).Nonempty
  · have ht : (t.filter (fun x => v < x)).Nonempty :=
      hs.mono (Finset.filter_subset_filter _ h)
    have hcs := Finset.card_erase_add_one (Finset.mem_filter.mp (Finset.min'_mem _ hs)).1
    have hct := Finset.card_erase_add_one (Finset.mem_filter.mp (Finset.min'_mem _ ht)).1
    rw [hEraseRight, hEraseRight, dif_pos hs, dif_pos ht]
    omega
  · have hc := Finset.card_le_card (eraseRight_subset eraseRight hEraseRight t v)
    rw [hEraseRight s v, dif_neg hs]
    omega

end Erasure

private theorem insert_card_gap {s t : Finset α} (h : s ⊆ t) (u : α) :
    (insert u t).card + s.card ≤ t.card + (insert u s).card := by
  by_cases hs : u ∈ s
  · rw [Finset.card_insert_of_mem hs, Finset.card_insert_of_mem (h hs)]
  · rw [Finset.card_insert_of_notMem hs]
    have hc := Finset.card_insert_le u t
    omega

private theorem update_mono {s t : Finset α} (h : s ⊆ t) (u v : α) :
    update s u v ⊆ update t u v := by
  exact eraseRight_mono
    (fun s v => if h : (s.filter (fun x => v < x)).Nonempty then
      s.erase ((s.filter (fun x => v < x)).min' h) else s)
    (fun _ _ => rfl) (Finset.insert_subset_insert u h) v

private theorem update_card_gap {s t : Finset α} (h : s ⊆ t) (u v : α) :
    (update t u v).card + s.card ≤ t.card + (update s u v).card := by
  let eraseRight := fun (s : Finset α) v =>
    if h : (s.filter (fun x => v < x)).Nonempty then
      s.erase ((s.filter (fun x => v < x)).min' h) else s
  change (eraseRight (insert u t) v).card + s.card ≤
    t.card + (eraseRight (insert u s) v).card
  have h₁ := insert_card_gap h u
  have h₂ := eraseRight_card_gap eraseRight (fun _ _ => rfl) (Finset.insert_subset_insert u h) v
  omega

private theorem near_update {s t : Finset α}
    (h : ∃ T : Finset α, s ⊆ T ∧ t ⊆ T ∧ T.card ≤ s.card + 1 ∧ T.card ≤ t.card + 1)
    (u v : α) : ∃ T : Finset α, update s u v ⊆ T ∧ update t u v ⊆ T ∧
      T.card ≤ (update s u v).card + 1 ∧ T.card ≤ (update t u v).card + 1 := by
  obtain ⟨T, hs, ht, hcs, hct⟩ := h
  have hs' := update_card_gap hs u v
  have ht' := update_card_gap ht u v
  exact ⟨update T u v, update_mono hs u v, update_mono ht u v, by omega, by omega⟩

private theorem near_insertions (s : Finset α) (a b v : α) :
    ∃ T : Finset α, update s a v ⊆ T ∧ update s b v ⊆ T ∧
      T.card ≤ (update s a v).card + 1 ∧ T.card ≤ (update s b v).card + 1 := by
  let eraseRight := fun (s : Finset α) v =>
    if h : (s.filter (fun x => v < x)).Nonempty then
      s.erase ((s.filter (fun x => v < x)).min' h) else s
  let T := insert a (insert b s)
  have ha : insert a s ⊆ T := Finset.insert_subset_insert a (Finset.subset_insert b s)
  have hb : insert b s ⊆ T := Finset.subset_insert a (insert b s)
  have hca : T.card ≤ (insert a s).card + 1 := by
    dsimp [T]
    rw [Finset.insert_comm]
    exact Finset.card_insert_le b (insert a s)
  have hcb : T.card ≤ (insert b s).card + 1 := Finset.card_insert_le a (insert b s)
  have ha' := eraseRight_card_gap eraseRight (fun _ _ => rfl) ha v
  have hb' := eraseRight_card_gap eraseRight (fun _ _ => rfl) hb v
  refine ⟨eraseRight T v, eraseRight_mono eraseRight (fun _ _ => rfl) ha v,
    eraseRight_mono eraseRight (fun _ _ => rfl) hb v, ?_, ?_⟩
  · change _ ≤ (eraseRight (insert a s) v).card + 1
    omega
  · change _ ≤ (eraseRight (insert b s) v).card + 1
    omega

private theorem near_deletions (s : Finset α) (u a b : α) :
    ∃ T : Finset α, update s u a ⊆ T ∧ update s u b ⊆ T ∧
      T.card ≤ (update s u a).card + 1 ∧ T.card ≤ (update s u b).card + 1 := by
  let eraseRight := fun (s : Finset α) v =>
    if h : (s.filter (fun x => v < x)).Nonempty then
      s.erase ((s.filter (fun x => v < x)).min' h) else s
  exact ⟨insert u s, eraseRight_subset eraseRight (fun _ _ => rfl) _ _,
    eraseRight_subset eraseRight (fun _ _ => rfl) _ _,
    eraseRight_card_drop eraseRight (fun _ _ => rfl) _ _,
    eraseRight_card_drop eraseRight (fun _ _ => rfl) _ _⟩

/-- The configuration at step n depends only on draws indexed at most 2*n. -/
theorem configuration_eq_of_eqOn (f g : ℕ → α) (n : ℕ)
    (h : ∀ i ≤ 2 * n, f i = g i) : configuration f n = configuration g n := by
  induction n with
  | zero => simp [configuration, h 0 (by omega)]
  | succ n ih =>
    simp only [configuration]
    rw [ih (fun i hi => h i (by omega)), h (2 * n + 1) (by omega),
      h (2 * n + 2) (by omega)]

private theorem configuration_near_of_eq_except (f g : ℕ → α) (i n : ℕ)
    (h : ∀ j, j ≠ i → f j = g j) :
    ∃ T : Finset α, configuration f n ⊆ T ∧ configuration g n ⊆ T ∧
      T.card ≤ (configuration f n).card + 1 ∧ T.card ≤ (configuration g n).card + 1 := by
  induction n with
  | zero =>
    simp only [configuration]
    refine ⟨insert (f 0) {g 0}, ?_, Finset.subset_insert _ _, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · simpa using Finset.card_insert_le (f 0) {g 0}
    · simpa using Finset.card_insert_le (f 0) {g 0}
  | succ n ih =>
    simp only [configuration]
    by_cases hU : i = 2 * n + 1
    · have hp : configuration f n = configuration g n :=
        configuration_eq_of_eqOn f g n (fun j hj => h j (by omega))
      rw [hp, h (2 * n + 2) (by omega)]
      exact near_insertions _ _ _ _
    · by_cases hV : i = 2 * n + 2
      · have hp : configuration f n = configuration g n :=
          configuration_eq_of_eqOn f g n (fun j hj => h j (by omega))
        rw [hp, h (2 * n + 1) (by omega)]
        exact near_deletions _ _ _ _
      · rw [h (2 * n + 1) (by omega), h (2 * n + 2) (by omega)]
        exact near_update ih _ _

/-- Changing one draw changes the configuration cardinality by at most one. -/
theorem configuration_card_change_le_one (f : ℕ → α) (n i : ℕ) (z : α) :
    |((configuration f n).card : ℝ) -
      ((configuration (Function.update f i z) n).card : ℝ)| ≤ 1 := by
  obtain ⟨T, hf, hg, hcf, hcg⟩ :=
    configuration_near_of_eq_except f (Function.update f i z) i n
      (fun j hj => (by simp [Function.update, hj]))
  have hbf := Finset.card_le_card hf
  have hbg := Finset.card_le_card hg
  have hl : (configuration f n).card ≤ (configuration (Function.update f i z) n).card + 1 := by
    omega
  have hr : (configuration (Function.update f i z) n).card ≤ (configuration f n).card + 1 := by
    omega
  have hl' : ((configuration f n).card : ℝ) ≤
      ((configuration (Function.update f i z) n).card : ℝ) + 1 := by exact_mod_cast hl
  have hr' : ((configuration (Function.update f i z) n).card : ℝ) ≤
      ((configuration f n).card : ℝ) + 1 := by exact_mod_cast hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem swap_draw_preserving (i : ℕ) :
    MeasurePreserving
      (fun xy : (ℕ → I) × (ℕ → I) =>
        (Function.update xy.1 i (xy.2 i), Function.update xy.2 i (xy.1 i)))
      (drawLaw.prod drawLaw) (drawLaw.prod drawLaw) := by
  let μ : Measure (Fin 2 × ℕ → I) :=
    Measure.infinitePi (fun _ : Fin 2 × ℕ => (volume : Measure I))
  let e : (Fin 2 × ℕ → I) ≃ᵐ (ℕ → I) × (ℕ → I) :=
    (MeasurableEquiv.curry (Fin 2) ℕ I).trans MeasurableEquiv.finTwoArrow
  let p : (Fin 2 × ℕ) ≃ (Fin 2 × ℕ) := Equiv.swap (0, i) (1, i)
  let ep : (Fin 2 × ℕ → I) ≃ᵐ (Fin 2 × ℕ → I) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × ℕ => I) p
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℕ I) μ
      (Measure.pi (fun _ : Fin 2 => drawLaw)) := by
    refine ⟨(MeasurableEquiv.curry (Fin 2) ℕ I).measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ℕ) => (volume : Measure I))
  have he : MeasurePreserving e μ (drawLaw.prod drawLaw) :=
    (measurePreserving_finTwoArrow drawLaw).comp hc
  have hp : MeasurePreserving ep μ μ :=
    ⟨ep.measurable, Measure.infinitePi_map_piCongrLeft
      (fun _ : Fin 2 × ℕ => (volume : Measure I)) p⟩
  have hcomm (x : Fin 2 × ℕ → I) :
      e (ep x) = (Function.update (e x).1 i ((e x).2 i),
        Function.update (e x).2 i ((e x).1 i)) := by
    apply Prod.ext
    · funext j
      simp only [e, ep, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply,
        MeasurableEquiv.coe_curry, Function.curry, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, cast_eq, p]
      rw [Equiv.symm_swap]
      by_cases hj : j = i
      · subst j
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => hj (congrArg Prod.snd h)) (fun h => hj (congrArg Prod.snd h)),
          Function.update_of_ne hj]
        rfl
    · funext j
      simp only [e, ep, MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply,
        MeasurableEquiv.coe_curry, Function.curry, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, cast_eq, p]
      rw [Equiv.symm_swap]
      by_cases hj : j = i
      · subst j
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne
          (fun h => hj (congrArg Prod.snd h)) (fun h => hj (congrArg Prod.snd h)),
          Function.update_of_ne hj]
        rfl
  have hconj := he.comp (hp.comp (MeasurePreserving.symm e he))
  convert hconj using 1
  funext x
  simpa only [Function.comp_apply, e.apply_symm_apply] using (hcomm (e.symm x)).symm

/-- Symmetrizing each increment of a chain of hybrid samples gives a
finite-coordinate Efron–Stein bound in terms of the probability of change. -/
theorem influence_bound (m : ℕ) (g : (ℕ → I) → ℝ)
    (hg : Measurable g) (hb : ∃ C : ℝ, ∀ w, |g w| ≤ C)
    (hz : (∫ x, g x ∂drawLaw) = 0)
    (hd : ∀ x y, (∀ i < m, x i = y i) → g x = g y)
    (hl : ∀ x i, i < m → ∀ z, |g x - g (Function.update x i z)| ≤ 2)
    (hs : ∀ i : ℕ, MeasurePreserving (fun p : (ℕ → I) × (ℕ → I) =>
        (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)))
      (drawLaw.prod drawLaw) (drawLaw.prod drawLaw)) :
    (∫ x, (g x)^2 ∂drawLaw) ≤
      2 * ∑ i ∈ Finset.range m, (drawLaw.prod drawLaw).real
        {p | g p.1 ≠ g (Function.update p.1 i (p.2 i))} := by
  classical
  obtain ⟨C, hC⟩ := hb
  let μ := drawLaw.prod drawLaw
  let z (i : ℕ) (p : (ℕ → I) × (ℕ → I)) (j : ℕ) := if j < i then p.2 j else p.1 j
  have mz (i : ℕ) : Measurable (z i) := by
    apply measurable_pi_lambda
    intro j
    by_cases h : j < i
    · simpa only [z, if_pos h, Function.comp_def] using (measurable_pi_apply j).comp
        (show Measurable (Prod.snd : (ℕ → I) × (ℕ → I) → ℕ → I) from measurable_snd)
    · simpa only [z, if_neg h, Function.comp_def] using (measurable_pi_apply j).comp
        (show Measurable (Prod.fst : (ℕ → I) × (ℕ → I) → ℕ → I) from measurable_fst)
  let b (i : ℕ) (p : (ℕ → I) × (ℕ → I)) := g p.1 * g (z i p)
  have mb (i : ℕ) : Measurable (b i) :=
    (hg.comp measurable_fst).mul (hg.comp (mz i))
  have ib (i : ℕ) : Integrable (b i) μ := by
    apply Integrable.of_bound (mb i).aestronglyMeasurable (C*C)
    filter_upwards with p
    rw [Real.norm_eq_abs, show b i p = g p.1 * g (z i p) from rfl, abs_mul]
    exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))
  have step (i : ℕ) (hi : i < m) :
      (∫ p, b i p ∂μ) - (∫ p, b (i+1) p ∂μ) ≤
        2 * μ.real {p | g p.1 ≠ g (Function.update p.1 i (p.2 i))} := by
    let s (p : (ℕ → I) × (ℕ → I)) :=
      (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i))
    have h : MeasurePreserving s μ μ := hs i
    let A := {p : (ℕ → I) × (ℕ → I) | g p.1 ≠ g (s p).1}
    have ma : MeasurableSet A :=
      (measurableSet_eq_fun (hg.comp measurable_fst)
        (hg.comp (measurable_fst.comp h.measurable))).compl
    let d := fun p => b i p - b (i+1) p
    have md : Measurable d := (mb i).sub (mb (i+1))
    have hid : Integrable d μ := (ib i).sub (ib (i+1))
    have he : (∫ p, d (s p) ∂μ) = ∫ p, d p ∂μ := by
      rw [← integral_map h.measurable.aemeasurable md.aestronglyMeasurable, h.map_eq]
    have hpt (p) : d p + d (s p) ≤ 4 * A.indicator (1 : (ℕ → I) × (ℕ → I) → ℝ) p := by
      have e₁ : z i (s p) = z (i+1) p := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z, s]
        · have hiff : j < i+1 ↔ j < i := by omega
          simp [z, s, Function.update_of_ne hj, hiff]
      have e₂ : z (i+1) (s p) = z i p := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z, s]
        · have hiff : j < i+1 ↔ j < i := by omega
          simp [z, s, Function.update_of_ne hj, hiff]
      have e₃ : z (i+1) p = Function.update (z i p) i (p.2 i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [z]
        · have hiff : j < i+1 ↔ j < i := by omega
          simp [z, Function.update_of_ne hj, hiff]
      have e : d p + d (s p) =
          (g p.1 - g (s p).1) * (g (z i p) - g (z (i+1) p)) := by
        dsimp only [d, b]
        rw [e₁, e₂]
        ring
      rw [e]
      by_cases ha : p ∈ A
      · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, e₃]
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (hl p.1 i hi (p.2 i)) (hl (z i p) i hi (p.2 i))
            (abs_nonneg _) (by norm_num)).trans (by norm_num))
      · have eq : g p.1 = g (s p).1 := by simpa [A] using ha
        rw [Set.indicator_of_notMem ha, eq, sub_self, zero_mul, mul_zero]
    have hh := integral_mono (hid.add ((h.integrable_comp md.aestronglyMeasurable).mpr hid))
      (((integrable_const (1 : ℝ)).indicator ma).const_mul 4) hpt
    change (∫ p, d p + d (s p) ∂μ) ≤ ∫ p, 4 * A.indicator (1 : (ℕ → I) × (ℕ → I) → ℝ) p ∂μ at hh
    rw [integral_add hid (show Integrable (fun p => d (s p)) μ from
      (h.integrable_comp md.aestronglyMeasurable).mpr hid), he,
      integral_const_mul, integral_indicator_one ma] at hh
    have hd' : (∫ p, d p ∂μ) = (∫ p, b i p ∂μ) - ∫ p, b (i+1) p ∂μ :=
      integral_sub (ib i) (ib (i+1))
    change _ ≤ 2 * μ.real A
    linarith
  have h0 : (∫ p, b 0 p ∂μ) = ∫ x, (g x)^2 ∂drawLaw := by
    have he : b 0 = fun p => (g p.1)^2 := by
      funext p
      simp [b, z, sq]
    rw [he, integral_fun_fst (fun x => (g x)^2)]
    simp
  have hm : (∫ p, b m p ∂μ) = 0 := by
    have he : b m = fun p => g p.1 * g p.2 := by
      funext p
      have he' : g (z m p) = g p.2 := hd _ _ (fun j hj => if_pos hj)
      simp only [b, he']
    rw [he, integral_prod_mul g g, hz, mul_zero]
  have hs' := Finset.sum_le_sum (s := Finset.range m)
    (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub' (fun i => ∫ p, b i p ∂μ), h0, hm, sub_zero,
    ← Finset.mul_sum] at hs'
  exact hs'

theorem influence_tail (m : ℕ) (f : (ℕ → I) → ℝ) (hf : Measurable f)
    (hd : ∀ x y, (∀ i < m, x i = y i) → f x = f y)
    (hl : ∀ x i, i < m → ∀ z, |f x - f (Function.update x i z)| ≤ 2)
    (hs : ∀ i : ℕ, MeasurePreserving (fun p : (ℕ → I) × (ℕ → I) =>
        (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)))
      (drawLaw.prod drawLaw) (drawLaw.prod drawLaw))
    (t : ℝ) (ht : 0 < t) :
    t^2 * drawLaw.real {x | t ≤ |f x - ∫ y, f y ∂drawLaw|} ≤
      2 * ∑ i ∈ Finset.range m, (drawLaw.prod drawLaw).real
        {p | f p.1 ≠ f (Function.update p.1 i (p.2 i))} := by
  let r := fun x => f x - ∫ y, f y ∂drawLaw
  have b (x : ℕ → I) : |f x| ≤ |f 0| + 2 * m := by
    let w (k j : ℕ) : I := if j < k then x j else 0
    have aux (k : ℕ) (hk : k ≤ m) : |f (w k)| ≤ |f 0| + 2 * k := by
      induction k with
      | zero =>
        have he : w 0 = 0 := by funext j; simp [w]
        simp [he]
      | succ k ih =>
        have he : w (k+1) = Function.update (w k) k (x k) := by
          funext j
          by_cases hj : j = k
          · subst j; simp [w]
          · have hh : j < k+1 ↔ j < k := by omega
            simp [w, Function.update_of_ne hj, hh]
        have hh := hl (w k) k (by omega) (x k)
        rw [← he, abs_sub_comm] at hh
        have h := abs_add_le (f (w (k+1)) - f (w k)) (f (w k))
        rw [sub_add_cancel] at h
        push_cast
        linarith [ih (by omega)]
    rw [hd x (w m) (fun i hi => (if_pos hi).symm)]
    exact aux m le_rfl
  have fint := Integrable.of_bound (μ := drawLaw) hf.aestronglyMeasurable
    (|f 0| + 2 * m) (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact b x))
  have hr : Measurable r := hf.sub measurable_const
  have hb : ∃ C : ℝ, ∀ w, |r w| ≤ C :=
    ⟨|f 0| + 2*m + |∫ y, f y ∂drawLaw|, fun w =>
      (abs_sub _ _).trans (add_le_add_left (b w) _)⟩
  have hz : (∫ x, r x ∂drawLaw) = 0 := by
    dsimp only [r]
    rw [integral_sub fint (integrable_const _)]
    simp
  have hvar := influence_bound m r hr hb hz
    (fun x y e => by simp only [r, hd x y e])
    (fun x i hi u => by simpa only [r, sub_sub_sub_cancel_right] using hl x i hi u) hs
  simp only [r, ne_eq, sub_left_inj] at hvar
  obtain ⟨C, hC⟩ := hb
  have hInt : Integrable (fun x => (r x)^2) drawLaw := by
    apply Integrable.of_bound (hr.pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x => sq_nonneg (r x))) hInt (t^2)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg t))
    (hmark.trans hvar)
  intro x hx
  change t ≤ |r x| at hx
  exact (pow_le_pow_left₀ ht.le hx 2).trans_eq (sq_abs (r x))

/-- Triangular-array CLT for the signed diagonal score alone. The zeroth
coordinate is a birth. The following odd/even pairs are births/services. -/
def H1 : Prop :=
  let term := fun (n i : ℕ) (w : ℕ → I) =>
    (if i = 0 ∨ i % 2 = 1 then (1 : ℝ) else -1) *
      (if (w i : ℝ) ≤ ((((i+1)/2 : ℕ) : ℝ) + 1) / ((n : ℝ)+1) then (1 : ℝ) else 0)
  let D := fun (n : ℕ) (w : ℕ → I) => ∑ i ∈ Finset.range (2*n+1), term n i w
  TendstoInDistribution (fun n w => D n w / Real.sqrt ((n : ℝ) + 1))
    atTop (id : ℝ → ℝ) (fun _ => drawLaw) (gaussianReal 0 (1/3))

/-- The residual after subtracting the diagonal score changes with
vanishing average probability under independent one-coordinate replacement. -/
def H2 : Prop :=
  let term := fun (n i : ℕ) (w : ℕ → I) =>
    (if i = 0 ∨ i % 2 = 1 then (1 : ℝ) else -1) *
      (if (w i : ℝ) ≤ ((((i+1)/2 : ℕ) : ℝ) + 1) / ((n : ℝ)+1) then (1 : ℝ) else 0)
  let D := fun (n : ℕ) (w : ℕ → I) => ∑ i ∈ Finset.range (2*n+1), term n i w
  let R := fun (n : ℕ) (w : ℕ → I) => ((configuration w n).card : ℝ) - D n w
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    (∑ i ∈ Finset.range (2*n+1), (drawLaw.prod drawLaw).real
      {p | R n p.1 ≠ R n (Function.update p.1 i (p.2 i))}) ≤ δ * ((n : ℝ)+1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_102188.main := by
  intro h1 h2
  let term := fun (n i : ℕ) (w : ℕ → I) =>
    (if i = 0 ∨ i % 2 = 1 then (1 : ℝ) else -1) *
      (if (w i : ℝ) ≤ ((((i+1)/2 : ℕ) : ℝ) + 1) / ((n : ℝ)+1) then (1 : ℝ) else 0)
  let D := fun (n : ℕ) (w : ℕ → I) => ∑ i ∈ Finset.range (2*n+1), term n i w
  let R := fun (n : ℕ) (w : ℕ → I) => ((configuration w n).card : ℝ) - D n w
  let c := fun n => ∫ w, R n w ∂drawLaw
  let a := fun n : ℕ => Real.sqrt ((n : ℝ) + 1)
  let X := fun n w => D n w / a n
  let Y := fun n w => (R n w - c n) / a n
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (1/3), inferInstance⟩
  have ha (n) : 0 < a n := by unfold a; positivity
  have mr (n) : Measurable (R n) := by
    have mt (i) : Measurable (term n i) := by
      apply Measurable.mul measurable_const
      exact Measurable.ite (measurableSet_le
        (measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const)
        measurable_const measurable_const
    have md : Measurable (D n) := by
      unfold D
      fun_prop
    exact ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (QueueMeasurability.card_measurable n)).sub md
  have dep (n) (w v : ℕ → I) (h : ∀ i < 2*n+1, w i = v i) : R n w = R n v := by
    have e : D n w = D n v := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [term, h i (Finset.mem_range.mp hi)]
    simp only [R, e, configuration_eq_of_eqOn w v n (fun i hi => h i (by omega))]
  have lip (n) (w : ℕ → I) (i) (hi : i < 2*n+1) (u : I) :
      |R n w - R n (Function.update w i u)| ≤ 2 := by
    let v := Function.update w i u
    have hD : |D n w - D n v| ≤ 1 := by
      unfold D
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · unfold term
        split_ifs <;> norm_num
      · intro j _ hj
        simp [term, v, Function.update_of_ne hj]
    have hN := configuration_card_change_le_one w n i u
    change |((configuration w n).card : ℝ) - ((configuration v n).card : ℝ)| ≤ 1 at hN
    change |(((configuration w n).card : ℝ) - D n w) -
      (((configuration v n).card : ℝ) - D n v)| ≤ 2
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  have hy : TendstoInMeasure drawLaw Y atTop (fun _ => (0 : ℝ)) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro ε hε
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let δ := η * ε^2 / 4
    filter_upwards [h2 δ (by unfold δ; positivity)] with n hn
    have ht := influence_tail (2*n+1) (R n) (mr n) (dep n) (lip n)
      swap_draw_preserving (ε * a n) (mul_pos hε (ha n))
    let S := {x | ε * a n ≤ |R n x - c n|}
    have he : {x | ε ≤ ‖Y n x - (0 : ℝ)‖} = S := by
      ext x
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Y, abs_div, abs_of_pos (ha n),
        le_div_iff₀ (ha n), S]
    change dist (drawLaw.real {x | ε ≤ ‖Y n x - (0 : ℝ)‖}) 0 < η
    rw [he, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hh : (ε * a n)^2 * drawLaw.real S ≤ 2 * (δ * ((n : ℝ)+1)) :=
      ht.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have ha2 : (a n)^2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (ε * a n))
    refine lt_of_le_of_lt hh ?_
    rw [mul_pow, ha2]
    unfold δ
    nlinarith [show 0 < η * ε^2 * ((n : ℝ)+1) by positivity]
  refine ⟨c, a, ν, ha, ?_, ?_⟩
  · intro x hx
    let _ : NullSingletonClass (ν : Measure ℝ) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1/3) (by norm_num)
    have hh : (ν : Measure ℝ) {x} = 0 := measure_singleton x
    rw [hx, Measure.dirac_apply_of_mem (Set.mem_singleton x)] at hh
    exact one_ne_zero hh
  · have hx : TendstoInDistribution X atTop (id : ℝ → ℝ)
        (fun _ => drawLaw) (ν : Measure ℝ) := h1
    have hm (n) : AEMeasurable (Y n) drawLaw :=
      (((mr n).sub measurable_const).div_const (a n)).aemeasurable
    have h := hx.add_of_tendstoInMeasure_const hy hm
    have he : (fun n => X n + Y n) = (fun n w =>
        (((configuration w n).card : ℝ) - c n) / a n) := by
      funext n w
      simp only [Pi.add_apply, X, Y, R]
      ring
    rw [he] at h
    simpa only [add_zero] using h

end OMA.R_mo_102188_R2
