import OMAStatements.S_mo_364810
/- References:
Pi66, Image of function contains identity elements, MathOverflow, 2020, https://mathoverflow.net/questions/364810
Left to Solve contributors, Lean proof of A truthful public selection from two sets of intervals, 2026, https://lefttosolve.com/p/mo-312603
-/

open Set MeasureTheory Filter
open scoped ENNReal

namespace OMA.Mo364810
open OMA.S_mo_364810

inductive Piece (u : ℝ) : Set ℝ → Prop
  | interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ u) : Piece u (Icc a b)
  | union {s t : Set ℝ} : Piece u s → Piece u t → Piece u (s ∪ t)

lemma Piece.bounds {u : ℝ} {s : Set ℝ} (hs : Piece u s) : s ⊆ Icc 0 u := by
  induction hs with
  | interval ha hab hb => exact Icc_subset_Icc ha hb
  | union hs ht il ir => exact union_subset il ir

lemma Piece.widen {u v : ℝ} {s : Set ℝ} (hs : Piece u s) (huv : u ≤ v) : Piece v s := by
  induction hs with
  | interval ha hab hb => exact .interval ha hab (hb.trans huv)
  | union _ _ ihs iht => exact .union ihs iht

lemma Piece.admissible {u : ℝ} {s : Set ℝ} (hs : Piece u s) (hu : u ≤ 1) :
    IsAdmissible s := by
  induction hs with
  | @interval a b ha hab hb =>
    refine ⟨⟨a, le_rfl, hab.le⟩, Icc_subset_Icc ha (hb.trans hu),
      1, fun _ => a, fun _ => b, fun _ => hab, ?_⟩
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩
  | @union s t hs ht ihs iht =>
    obtain ⟨hne, hsb, n, a, b, hab, he⟩ := ihs
    obtain ⟨_, htb, m, c, d, hcd, hf⟩ := iht
    refine ⟨hne.mono subset_union_left, union_subset hsb htb,
      n + m, Fin.addCases a c, Fin.addCases b d, ?_, ?_⟩
    · simpa only [Fin.forall_fin_add, Fin.addCases_left, Fin.addCases_right] using And.intro hab hcd
    · ext x
      rw [mem_iUnion, mem_union, he, hf, mem_iUnion, mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i.castAdd m, by simpa using hi⟩
        · exact ⟨i.natAdd n, by simpa using hi⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.addCases (m := n) (n := m) (fun j hj => Or.inl ⟨j, ?_⟩)
          (fun j hj => Or.inr ⟨j, ?_⟩) i <;> simpa using hj

lemma positive (A : U) : 0 < volume A.1 := by
  obtain ⟨hne, _, n, a, b, hab, he⟩ := A.2
  obtain ⟨x, hx⟩ := hne
  rw [he, mem_iUnion] at hx
  obtain ⟨i, _⟩ := hx
  have hle : Icc (a i) (b i) ⊆ A.1 := he ▸ subset_iUnion (fun j => Icc (a j) (b j)) i
  calc
    0 < volume (Icc (a i) (b i)) := by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))
    _ ≤ volume A.1 := measure_mono hle

abbrev M := Bool × Bool × Bool

def num (p : M) := p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.toNat

-- Each triple of corresponding points in the first three fifths contributes two winners.
def win (p q : M) : M :=
  let a := num p
  let b := num q
  if a = 4 ∨ a = 5 then
    if b = 2 ∨ b = 6 then (false,true,true) else (true,false,true)
  else if a = 2 ∨ a = 6 then
    if b = 4 ∨ b = 5 ∨ b = 6 ∨ (a = 6 ∧ b = 2) then (false,true,true)
    else (true,true,false)
  else if b = 4 ∨ b = 5 then (true,false,true) else (true,true,false)

def count (p : M) := p.1.toNat + p.2.1.toNat + p.2.2.toNat
def both (p q : M) : M := (p.1 && q.1, p.2.1 && q.2.1, p.2.2 && q.2.2)
def score (p q : M) := count (both p q)

lemma finite_rules : ∀ a b x : M,
    count (win a b) = 2 ∧ count a ≤ score a (win a b) + score a (win a b) ∧
    count b ≤ score b (win a b) + score b (win a b) ∧
    score a (win x b) ≤ score a (win a b) ∧ score b (win a x) ≤ score b (win a b) := by
  decide

inductive Step {α : Type} : (ℝ → α) → Prop
  | const (v : α) : Step (fun _ => v)
  | cut (k : ℝ) {f g : ℝ → α} : Step f → Step g →
      Step (fun x => if x ≤ k then f x else g x)

lemma Step.map {α β : Type} (u : α → β) {f : ℝ → α} (hf : Step f) :
    Step (fun x => u (f x)) := by
  induction hf with
  | const v => exact .const _
  | cut k hf hg il ir =>
    convert Step.cut k il ir using 1
    funext x
    by_cases hx : x ≤ k <;> simp [hx]

lemma Step.map₂ {α β γ : Type} (u : α → β → γ) {f : ℝ → α} {g : ℝ → β}
    (hf : Step f) (hg : Step g) : Step (fun x => u (f x) (g x)) := by
  induction hf with
  | const v => exact hg.map (u v)
  | cut k hf hr il ir =>
    convert Step.cut k il ir using 1
    funext x
    by_cases hx : x ≤ k <;> simp [hx]

lemma Step.shift {α : Type} {f : ℝ → α} (hf : Step f) (d : ℝ) :
    Step (fun x => f (x+d)) := by
  induction hf with
  | const v => exact .const _
  | cut k hf hg il ir =>
    convert Step.cut (k-d) il ir using 1
    funext x
    simp only [le_sub_iff_add_le]

lemma Step.meas {α : Type} [MeasurableSpace α] {f : ℝ → α} (hf : Step f) : Measurable f := by
  induction hf with
  | const v => exact measurable_const
  | cut k hf hg il ir => exact Measurable.ite measurableSet_Iic il ir

def supp (f : ℝ → Bool) : Set ℝ := {x | f x = true}

lemma input (A : U) : ∃ f : ℝ → Bool, Step f ∧ supp f =ᵐ[volume] A.1 := by
  obtain ⟨_, _, n, a, b, _, he⟩ := A.2
  have interval (i : Fin n) : ∃ f : ℝ → Bool, Step f ∧ supp f =ᵐ[volume] Icc (a i) (b i) := by
    refine ⟨fun x => if x ≤ a i then false else if x ≤ b i then true else false,
      .cut (a i) (.const _) (.cut (b i) (.const _) (.const _)), ?_⟩
    have hs : supp (fun x => if x ≤ a i then false else if x ≤ b i then true else false) =
        Ioc (a i) (b i) := by
      ext x
      simp [supp, mem_Ioc, not_le]
    rw [hs]
    exact Ioc_ae_eq_Icc
  have aux (J : Finset (Fin n)) :
      ∃ f : ℝ → Bool, Step f ∧ supp f =ᵐ[volume] ⋃ i ∈ J, Icc (a i) (b i) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => false, .const _, by simp [supp]⟩
    | @insert i J _ ih =>
      obtain ⟨f, hf, ef⟩ := interval i
      obtain ⟨g, hg, eg⟩ := ih
      refine ⟨_, hf.map₂ (· || ·) hg, ?_⟩
      rw [Finset.set_biUnion_insert]
      simpa [supp, Set.union_def] using ef.union eg
  rw [he]
  simpa using aux Finset.univ

def Realized (u : ℝ) (s : Set ℝ) := ∃ t : Set ℝ, (t = ∅ ∨ Piece u t) ∧ s =ᵐ[volume] t

lemma realized_union {u : ℝ} {s t : Set ℝ} (hs : Realized u s) (ht : Realized u t) :
    Realized u (s ∪ t) := by
  obtain ⟨u,hu,eu⟩ := hs
  obtain ⟨v,hv,ev⟩ := ht
  refine ⟨u ∪ v, ?_, eu.union ev⟩
  rcases hu with rfl | hu
  · simpa using hv
  rcases hv with rfl | hv
  · simpa using Or.inr hu
  exact Or.inr (.union hu hv)

lemma realize {f : ℝ → Bool} (hf : Step f) {a b u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ u) : Realized u (Ioc a b ∩ supp f) := by
  induction hf generalizing a b with
  | const v =>
    cases v
    · refine ⟨∅, Or.inl rfl, ?_⟩
      simp [supp]
    · refine ⟨Icc a b, Or.inr (.interval ha hab hb), ?_⟩
      simpa [supp] using (Ioc_ae_eq_Icc (a := a) (b := b) (μ := volume))
  | @cut k f g hf hg il ir =>
    by_cases hka : k ≤ a
    · convert ir ha hab hb using 1
      ext x
      simp only [mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
      by_cases hx : a < x ∧ x ≤ b
      · simp [hx, not_le.mpr (lt_of_le_of_lt hka hx.1)]
      · simp [hx]
    by_cases hbk : b ≤ k
    · convert il ha hab hb using 1
      ext x
      simp only [mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
      by_cases hx : a < x ∧ x ≤ b
      · simp [hx, hx.2.trans hbk]
      · simp [hx]
    have hak : a < k := lt_of_not_ge hka
    have hkb : k < b := lt_of_not_ge hbk
    convert realized_union (il ha hak (hkb.le.trans hb)) (ir (ha.trans hak.le) hkb hb) using 1
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ioc, supp, mem_ofPred_eq]
    split <;> grind

noncomputable def model (A : U) := (input A).choose
lemma model_step (A : U) : Step (model A) := (input A).choose_spec.1
lemma model_ae (A : U) : supp (model A) =ᵐ[volume] A.1 := (input A).choose_spec.2

noncomputable abbrev h : ℝ := 1/5
noncomputable def mask (f : ℝ → Bool) (x : ℝ) : M := (f x, f (x+h), f (x+2*h))
lemma mask_step {f : ℝ → Bool} (hf : Step f) : Step (mask f) :=
  hf.map₂ Prod.mk ((hf.shift h).map₂ Prod.mk (hf.shift (2*h)))

noncomputable def tile (v : ℝ → M) (y : ℝ) : Bool :=
  if y ≤ h then (v y).1 else if y ≤ 2*h then (v (y-h)).2.1 else (v (y-2*h)).2.2

lemma tile_step {v : ℝ → M} (hv : Step v) : Step (tile v) := by
  exact .cut h (hv.map Prod.fst) (.cut (2*h)
    (by simpa [sub_eq_add_neg] using (hv.shift (-h)).map (fun p : M => p.2.1))
    (by simpa [sub_eq_add_neg] using (hv.shift (-(2*h))).map (fun p : M => p.2.2)))

lemma tile_mask (v : ℝ → M) {x : ℝ} (hx : x ∈ Ioc 0 h) : mask (tile v) x = v x := by
  obtain ⟨hx0,hx1⟩ := hx
  have h1 : ¬ x+h ≤ h := by linarith
  have h2 : x+h ≤ 2*h := by linarith
  have h3 : ¬ x+2*h ≤ h := by dsimp [h] at *; linarith
  have h4 : ¬ x+2*h ≤ 2*h := by linarith
  simp only [mask, tile, if_pos hx1, if_neg h1, if_pos h2, if_neg h3, if_neg h4,
    add_sub_cancel_right, Prod.mk.eta]

noncomputable def output (f g : ℝ → Bool) := tile (fun x => win (mask f x) (mask g x))
lemma output_step {f g : ℝ → Bool} (hf : Step f) (hg : Step g) : Step (output f g) :=
  tile_step ((mask_step hf).map₂ win (mask_step hg))

noncomputable def domain := Ioc (0 : ℝ) (3*h)
noncomputable def mass (f : ℝ → Bool) := volume (domain ∩ supp f)
noncomputable def weight (b : Bool) : ℝ≥0∞ := b.toNat

lemma supp_meas {f : ℝ → Bool} (hf : Step f) : MeasurableSet (supp f) :=
  hf.meas (measurableSet_singleton true)

lemma mass_integral {f : ℝ → Bool} (hf : Step f) :
    mass f = ∫⁻ y in domain, weight (f y) := by
  have eqf : (fun y => weight (f y)) = (supp f).indicator (1 : ℝ → ℝ≥0∞) := by
    funext y
    cases hfy : f y <;> simp [indicator, supp, hfy, weight]
  rw [eqf, lintegral_indicator_one (supp_meas hf), Measure.restrict_apply (supp_meas hf)]
  simp [mass, inter_comm]

lemma shift_integral (u : ℝ → ℝ≥0∞) (d : ℝ) :
    (∫⁻ x in Ioc 0 h, u (x+d)) = ∫⁻ y in Ioc d (h+d), u y := by
  have hp := (measurePreserving_add_right (volume : Measure ℝ) d).restrict_preimage_emb
    (measurableEmbedding_addRight d) (Ioc d (h+d))
  have he : (fun x : ℝ => x+d) ⁻¹' Ioc d (h+d) = Ioc 0 h := by
    ext x
    simp
  rw [he] at hp
  exact hp.lintegral_comp_emb (measurableEmbedding_addRight d) u

lemma add_split (u : ℝ → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ y in Ioc a c, u y) = (∫⁻ y in Ioc a b, u y) + ∫⁻ y in Ioc b c, u y := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma fiber {f : ℝ → Bool} (hf : Step f) :
    mass f = ∫⁻ x in Ioc 0 h, (count (mask f x) : ℝ≥0∞) := by
  let u := fun y => weight (f y)
  have hL : Measurable u := (hf.map weight).meas
  have hM : Measurable (fun x => u (x+h)) := ((hf.shift h).map weight).meas
  have hcount (x : ℝ) : (count (mask f x) : ℝ≥0∞) = u x + u (x+h) + u (x+2*h) := by
    simp [u,weight,count,mask]
  simp_rw [hcount]
  have hu12 : Measurable (fun x => u x + u (x+h)) := hL.add hM
  rw [lintegral_add_left hu12 (fun x => u (x+2*h)), lintegral_add_left hL (fun x => u (x+h)),
    shift_integral u h, shift_integral u (2*h), mass_integral hf]
  change (∫⁻ y in Ioc 0 (3*h), u y) = _
  have he : h+h = 2*h := by ring
  have he' : h+2*h = 3*h := by norm_num [h]
  rw [he,he',add_split u (a := 0) (b := 2*h) (c := 3*h) (by norm_num [h]) (by norm_num [h]),
    add_split u (a := 0) (b := h) (c := 2*h) (by norm_num [h]) (by norm_num [h])]

lemma mass_le {f g : ℝ → Bool} (hf : Step f) (hg : Step g)
    (H : ∀ x ∈ Ioc 0 h, count (mask f x) ≤ count (mask g x)) : mass f ≤ mass g := by
  rw [fiber hf, fiber hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
    with x hx
  exact_mod_cast H x hx

lemma mass_le_twice {f g : ℝ → Bool} (hf : Step f) (hg : Step g)
    (H : ∀ x ∈ Ioc 0 h, count (mask f x) ≤ count (mask g x) + count (mask g x)) :
    mass f ≤ mass g + mass g := by
  rw [fiber hf, fiber hg, ← lintegral_add_left ((mask_step hg).map
    (fun p => (count p : ℝ≥0∞))).meas]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
    with x hx
  exact_mod_cast H x hx

lemma fixed_mass {f g : ℝ → Bool} (hf : Step f) (hg : Step g) :
    mass (output f g) = ENNReal.ofReal (2/5) := by
  rw [fiber (output_step hf hg)]
  calc
    _ = ∫⁻ _x in Ioc (0:ℝ) h, (2 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := h))]
        with x hx
      rw [output, tile_mask _ hx, (finite_rules (mask f x) (mask g x) (mask f x)).1]
      norm_num
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      have he : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [he, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring

def meet (f g : ℝ → Bool) := fun x => f x && g x
lemma meet_step {f g : ℝ → Bool} (hf : Step f) (hg : Step g) : Step (meet f g) :=
  hf.map₂ (· && ·) hg

lemma meet_mask (f g : ℝ → Bool) (x : ℝ) : mask (meet f g) x = both (mask f x) (mask g x) := rfl

lemma utility_mask (f g k : ℝ → Bool) {x : ℝ} (hx : x ∈ Ioc 0 h) :
    count (mask (meet f (output g k)) x) = score (mask f x) (win (mask g x) (mask k x)) := by
  rw [meet_mask,output,tile_mask _ hx]
  rfl


noncomputable abbrev endpoint : ℝ := 3*h

lemma core_exists (A B : U) :
    ∃ S : {s : Set ℝ // Piece endpoint s},
      (domain ∩ supp (output (model A) (model B)) : Set ℝ) =ᵐ[volume] S.1 := by
  obtain ⟨s, hs, he⟩ := realize (output_step (model_step A) (model_step B))
    (a := 0) (b := endpoint) (by norm_num) (by norm_num [h]) le_rfl
  rcases hs with rfl | hs
  · have hh := measure_congr he
    change mass (output (model A) (model B)) = volume (∅ : Set ℝ) at hh
    rw [fixed_mass (model_step A) (model_step B), measure_empty] at hh
    norm_num at hh
  exact ⟨⟨s, hs⟩, he⟩

noncomputable def core (A B : U) := (core_exists A B).choose

lemma core_ae (A B : U) :
    (domain ∩ supp (output (model A) (model B)) : Set ℝ) =ᵐ[volume] (core A B).1 :=
  (core_exists A B).choose_spec

-- A report extending past the core receives the entire remaining interval.
noncomputable def cutoff (A B : U) : ℝ := by
  classical
  exact if A.1 ⊆ Icc 0 endpoint ∧ B.1 ⊆ Icc 0 endpoint then 4*h else 1

lemma cutoff_le (A B : U) : cutoff A B ≤ 1 := by
  unfold cutoff
  split <;> norm_num [h]

lemma endpoint_lt_cutoff (A B : U) : endpoint < cutoff A B := by
  unfold cutoff
  split <;> norm_num [h]

noncomputable def F (p : U × U) : U :=
  ⟨(core p.1 p.2).1 ∪ Icc endpoint (cutoff p.1 p.2),
    (Piece.union ((core p.1 p.2).2.widen (v := 1) (by norm_num [h]))
      (.interval (by norm_num [h]) (endpoint_lt_cutoff _ _) (cutoff_le _ _))).admissible le_rfl⟩

lemma F_def (A B : U) :
    (F (A, B)).1 = (core A B).1 ∪ Icc endpoint (cutoff A B) := rfl

lemma F_ae (A B : U) :
    (F (A, B)).1 =ᵐ[volume]
      ((domain ∩ supp (output (model A) (model B))) ∪ Ioc endpoint (cutoff A B) : Set ℝ) := by
  rw [F_def]
  exact (core_ae A B).symm.union Ioc_ae_eq_Icc.symm

lemma domain_disjoint_tail (c : ℝ) : Disjoint domain (Ioc endpoint c) :=
  Ioc_disjoint_Ioc_of_le le_rfl

lemma F_proper (A B : U) : (F (A, B)).1 ≠ Icc 0 1 := by
  have ht := (domain_disjoint_tail (cutoff A B)).inter_eq
  have he := measure_congr (EventuallyEq.rfl.inter (F_ae A B) :
    (domain ∩ (F (A, B)).1 : Set ℝ) =ᵐ[volume]
      (domain ∩ ((domain ∩ supp (output (model A) (model B))) ∪ Ioc endpoint (cutoff A B)) : Set ℝ))
  rw [inter_union_distrib_left, ht, union_empty, ← inter_assoc, inter_self] at he
  change volume (domain ∩ (F (A, B)).1) = mass (output (model A) (model B)) at he
  intro hfull
  have hs : domain ⊆ Icc 0 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num [h]))
  rw [hfull, inter_eq_left.mpr hs, fixed_mass (model_step A) (model_step B)] at he
  have hmeasure : volume domain = ENNReal.ofReal (3/5) := by
    rw [domain, Real.volume_Ioc]
    congr 1
    norm_num [h]
  rw [hmeasure] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hr
  norm_num at hr

lemma input_mass (A : U) (ha : A.1 ⊆ Icc 0 endpoint) : mass (model A) = volume A.1 := by
  have he : (domain ∩ supp (model A) : Set ℝ) =ᵐ[volume] (Icc 0 endpoint ∩ A.1 : Set ℝ) :=
    Ioc_ae_eq_Icc.inter (model_ae A)
  rw [inter_eq_right.mpr ha] at he
  exact measure_congr he

lemma admissible_measurable (T : U) : MeasurableSet T.1 := by
  obtain ⟨_, _, n, a, b, _, he⟩ := T.2
  rw [he]
  exact MeasurableSet.iUnion (fun _ => measurableSet_Icc)

lemma core_mass (T A B : U) :
    volume (T.1 ∩ (domain ∩ supp (output (model A) (model B)))) =
      mass (meet (model T) (output (model A) (model B))) := by
  have he : (T.1 ∩ (domain ∩ supp (output (model A) (model B))) : Set ℝ) =ᵐ[volume]
      (supp (model T) ∩ (domain ∩ supp (output (model A) (model B))) : Set ℝ) :=
    (model_ae T).symm.inter EventuallyEq.rfl
  rw [measure_congr he]
  unfold mass
  congr 1
  ext x
  simp [supp, meet, and_left_comm]

lemma utility (T A B : U) :
    volume (T.1 ∩ (F (A, B)).1) =
      mass (meet (model T) (output (model A) (model B))) +
        volume (T.1 ∩ Ioc endpoint (cutoff A B)) := by
  have he : (T.1 ∩ (F (A, B)).1 : Set ℝ) =ᵐ[volume]
      (T.1 ∩ ((domain ∩ supp (output (model A) (model B))) ∪ Ioc endpoint (cutoff A B)) : Set ℝ) :=
    EventuallyEq.rfl.inter (F_ae A B)
  rw [measure_congr he, inter_union_distrib_left]
  rw [measure_union ?_ ((admissible_measurable T).inter measurableSet_Ioc), core_mass]
  exact (domain_disjoint_tail _).mono (fun _ hx => hx.2.1) (fun _ hx => hx.2)

lemma tail_opt (T : U) {c d : ℝ} (hc : c ≤ 1)
    (hd : ¬ T.1 ⊆ Icc 0 endpoint → d = 1) :
    volume (T.1 ∩ Ioc endpoint c) ≤ volume (T.1 ∩ Ioc endpoint d) := by
  by_cases ht : T.1 ⊆ Icc 0 endpoint
  · have he : T.1 ∩ Ioc endpoint c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => (not_lt_of_ge (ht hx.1).2) hx.2.1
    rw [he, measure_empty]
    exact zero_le
  rw [hd ht]
  exact measure_mono (inter_subset_inter_right _ (Ioc_subset_Ioc le_rfl hc))

lemma intersects (T A B : U) (hreport : T = A ∨ T = B) :
    (T.1 ∩ (F (A, B)).1).Nonempty := by
  by_cases ht : T.1 ⊆ Icc 0 endpoint
  · have hb := mass_le_twice (model_step T)
        (meet_step (model_step T) (output_step (model_step A) (model_step B))) (fun x hx => by
      rw [utility_mask _ _ _ hx]
      rcases hreport with rfl | rfl
      · exact (finite_rules _ _ (false, false, false)).2.1
      · exact (finite_rules _ _ (false, false, false)).2.2.1)
    rw [input_mass T ht] at hb
    by_contra hempty
    have hzero : volume (T.1 ∩ (F (A, B)).1) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    rw [utility] at hzero
    have hz : mass (meet (model T) (output (model A) (model B))) = 0 :=
      le_antisymm ((self_le_add_right _ _).trans_eq hzero) zero_le
    rw [hz, add_zero] at hb
    exact (positive T).not_ge hb
  · obtain ⟨x, hxt, hxo⟩ := not_subset.mp ht
    have hx1 := T.2.2.1 hxt
    have hxl : endpoint < x := lt_of_not_ge (fun hx => hxo ⟨hx1.1, hx⟩)
    have hc : cutoff A B = 1 := by
      rw [cutoff, if_neg]
      rintro ⟨hA, hB⟩
      rcases hreport with rfl | rfl
      · exact ht hA
      · exact ht hB
    refine ⟨x, hxt, ?_⟩
    rw [F_def, hc]
    exact Or.inr ⟨hxl.le, hx1.2⟩

lemma truthful_left (A B X : U) :
    volume ((F (X, B)).1 ∩ A.1) ≤ volume ((F (A, B)).1 ∩ A.1) := by
  rw [inter_comm _ A.1, inter_comm _ A.1, utility, utility]
  apply add_le_add
  · apply mass_le (meet_step (model_step A) (output_step (model_step X) (model_step B)))
      (meet_step (model_step A) (output_step (model_step A) (model_step B)))
    intro x hx
    rw [utility_mask _ _ _ hx, utility_mask _ _ _ hx]
    exact (finite_rules _ _ _).2.2.2.1
  · apply tail_opt A (cutoff_le X B)
    intro hA
    rw [cutoff, if_neg (fun hp => hA hp.1)]

lemma truthful_right (A B X : U) :
    volume ((F (A, X)).1 ∩ B.1) ≤ volume ((F (A, B)).1 ∩ B.1) := by
  rw [inter_comm _ B.1, inter_comm _ B.1, utility, utility]
  apply add_le_add
  · apply mass_le (meet_step (model_step B) (output_step (model_step A) (model_step X)))
      (meet_step (model_step B) (output_step (model_step A) (model_step B)))
    intro x hx
    rw [utility_mask _ _ _ hx, utility_mask _ _ _ hx]
    exact (finite_rules _ _ _).2.2.2.2
  · apply tail_opt B (cutoff_le A X)
    intro hB
    rw [cutoff, if_neg (fun hp => hB hp.2)]

lemma F_good : Good F := by
  intro A B
  exact ⟨F_proper A B, by simpa [inter_comm] using intersects A A B (Or.inl rfl),
    by simpa [inter_comm] using intersects B A B (Or.inr rfl),
    truthful_left A B, truthful_right A B⟩

noncomputable def initial : U :=
  ⟨Icc 0 endpoint, (Piece.interval (by norm_num) (by norm_num [h]) le_rfl).admissible
    (by norm_num [h])⟩

lemma initial_image_not_fixed : F (F (initial, initial), F (initial, initial)) ≠
    F (initial, initial) := by
  let C := F (initial, initial)
  change F (C, C) ≠ C
  have hcut : cutoff initial initial = 4*h := by
    exact if_pos ⟨Subset.rfl, Subset.rfl⟩
  have hC : ¬ C.1 ⊆ Icc 0 endpoint := by
    intro hs
    have hm : 4*h ∈ C.1 := by
      change 4*h ∈ (F (initial, initial)).1
      rw [F_def, hcut]
      exact Or.inr ⟨by norm_num [h], le_rfl⟩
    have := (hs hm).2
    norm_num [h] at this
  have hCC : cutoff C C = 1 := by
    rw [cutoff, if_neg (fun hp => hC hp.1)]
  have hout : (1 : ℝ) ∈ (F (C, C)).1 := by
    rw [F_def, hCC]
    exact Or.inr ⟨by norm_num [h], le_rfl⟩
  intro he
  rw [he] at hout
  change (1 : ℝ) ∈ (F (initial, initial)).1 at hout
  rw [F_def, hcut] at hout
  rcases hout with hl | hr
  · have := ((core initial initial).2.bounds hl).2
    norm_num [h] at this
  · have := hr.2
    norm_num [h] at this

end OMA.Mo364810

open OMA.Mo364810

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364810.main) := by
  intro hm
  have he := hm F F_good
  have hr : F (initial, initial) ∈ Set.range F := ⟨(initial, initial), rfl⟩
  rw [he] at hr
  exact initial_image_not_fixed hr
