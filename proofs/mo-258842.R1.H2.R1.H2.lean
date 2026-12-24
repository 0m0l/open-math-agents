import OMAReductions.R_mo_258842_R1_H2_R1

namespace Mo258842R1H2R1H2

open Set

private def hasTag (i : ℕ) (c : ℕ → Bool) : Prop :=
  (∀ k < i, c k = false) ∧ c i = true

private lemma hasTag_inj {i i' : ℕ} {c : ℕ → Bool} (h : hasTag i c) (h' : hasTag i' c) :
    i = i' := by
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exfalso; have := h'.1 i hlt; rw [h.2] at this; exact Bool.false_ne_true this.symm
  · rfl
  · exfalso; have := h.1 i' hgt; rw [h'.2] at this; exact Bool.false_ne_true this.symm

private lemma measurableSet_hasTag (i : ℕ) : MeasurableSet {c : ℕ → Bool | hasTag i c} := by
  have heq : {c : ℕ → Bool | hasTag i c} =
      (⋂ k : ℕ, ⋂ (_ : k < i), {c : ℕ → Bool | c k = false}) ∩ {c : ℕ → Bool | c i = true} := by
    ext c; simp [hasTag]
  rw [heq]
  refine (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_).inter ?_
  · exact (measurable_pi_apply (X := fun _ : ℕ => Bool) k) (MeasurableSet.singleton false)
  · exact (measurable_pi_apply (X := fun _ : ℕ => Bool) i) (MeasurableSet.singleton true)

private def stripTag (i : ℕ) (c : ℕ → Bool) : ℕ → Bool :=
  fun n => c (i + 1 + n)

private lemma measurable_stripTag (i : ℕ) : Measurable (stripTag i) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (X := fun _ : ℕ => Bool) (i + 1 + n)

private def prependTag (i : ℕ) (c : ℕ → Bool) : ℕ → Bool :=
  fun n => if n < i then false else if n = i then true else c (n - (i + 1))

private lemma hasTag_prependTag (i : ℕ) (c : ℕ → Bool) : hasTag i (prependTag i c) := by
  constructor
  · intro k hk; simp [prependTag, hk]
  · simp [prependTag]

private lemma stripTag_prependTag (i : ℕ) (c : ℕ → Bool) : stripTag i (prependTag i c) = c := by
  funext n
  simp only [stripTag, prependTag]
  have h1 : ¬ (i + 1 + n < i) := by omega
  have h2 : ¬ (i + 1 + n = i) := by omega
  simp [h1, h2]

private def shift2 (c : ℕ → Bool) : ℕ → Bool :=
  fun n => c (n + 2)

private lemma measurable_shift2 : Measurable shift2 :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (X := fun _ : ℕ => Bool) (n + 2)

private def stream (n : ℕ) (c : ℕ → Bool) : ℕ → Bool :=
  fun m => c (Nat.pair n m + 2)

private lemma measurable_stream (n : ℕ) : Measurable (stream n) :=
  measurable_pi_iff.mpr fun m => measurable_pi_apply (X := fun _ : ℕ => Bool) (Nat.pair n m + 2)

private def pack (b0 b1 : Bool) (s : ℕ → (ℕ → Bool)) : ℕ → Bool :=
  fun k => match k with
    | 0 => b0
    | 1 => b1
    | k + 2 => s (Nat.unpair k).1 (Nat.unpair k).2

private lemma stream_pack (b0 b1 : Bool) (s : ℕ → (ℕ → Bool)) (n : ℕ) :
    stream n (pack b0 b1 s) = s n := by
  funext m
  simp [stream, pack, Nat.unpair_pair]

private def step (rel : ℕ → ℕ → Prop) (j : ℕ)
    (prev : ∀ i, rel i j → Set ((ℕ → Bool) × (ℕ → Bool))) :
    Set ((ℕ → Bool) × (ℕ → Bool)) :=
  (⋃ i : ℕ, {p : (ℕ → Bool) × (ℕ → Bool) |
      p.1 0 = false ∧ p.1 1 = true ∧ hasTag i (shift2 p.1) ∧ p.2 i = true}) ∪
  (⋃ i : ℕ, ⋃ h : rel i j, {p : (ℕ → Bool) × (ℕ → Bool) |
      p.1 0 = true ∧ p.1 1 = false ∧ hasTag i (shift2 p.1) ∧
        (stripTag i (shift2 p.1), p.2) ∉ prev i h}) ∪
  (⋃ n : ℕ, ⋃ i : ℕ, ⋃ h : rel i j, {p : (ℕ → Bool) × (ℕ → Bool) |
      p.1 0 = true ∧ p.1 1 = true ∧ hasTag i (stream n p.1) ∧
        (stripTag i (stream n p.1), p.2) ∈ prev i h})

private lemma measurableSet_step {rel : ℕ → ℕ → Prop} {j : ℕ}
    {prev : ∀ i, rel i j → Set ((ℕ → Bool) × (ℕ → Bool))}
    (hprev : ∀ i h, MeasurableSet (prev i h)) :
    MeasurableSet (step rel j prev) := by
  unfold step
  refine ((MeasurableSet.iUnion fun i => ?_).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun h => ?_)).union
    (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun h => ?_)
  · have h0 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = false} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 0).comp measurable_fst)
        (MeasurableSet.singleton false)
    have h1 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = true} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 1).comp measurable_fst)
        (MeasurableSet.singleton true)
    have h2 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (shift2 p.1)} :=
      (measurable_shift2.comp measurable_fst) (measurableSet_hasTag i)
    have h3 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.2 i = true} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) i).comp measurable_snd)
        (MeasurableSet.singleton true)
    exact (by
      have heq : {p : (ℕ → Bool) × (ℕ → Bool) |
          p.1 0 = false ∧ p.1 1 = true ∧ hasTag i (shift2 p.1) ∧ p.2 i = true} =
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = false} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = true} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (shift2 p.1)} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | p.2 i = true} := by
        ext p; simp [and_assoc]
      rw [heq]
      exact ((h0.inter h1).inter h2).inter h3)
  · have h0 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = true} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 0).comp measurable_fst)
        (MeasurableSet.singleton true)
    have h1 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = false} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 1).comp measurable_fst)
        (MeasurableSet.singleton false)
    have h2 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (shift2 p.1)} :=
      (measurable_shift2.comp measurable_fst) (measurableSet_hasTag i)
    have h3 : MeasurableSet
        {p : (ℕ → Bool) × (ℕ → Bool) | (stripTag i (shift2 p.1), p.2) ∉ prev i h} :=
      (((measurable_stripTag i).comp measurable_shift2).comp measurable_fst |>.prodMk
        measurable_snd) (hprev i h).compl
    exact (by
      have heq : {p : (ℕ → Bool) × (ℕ → Bool) |
          p.1 0 = true ∧ p.1 1 = false ∧ hasTag i (shift2 p.1) ∧
            (stripTag i (shift2 p.1), p.2) ∉ prev i h} =
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = true} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = false} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (shift2 p.1)} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | (stripTag i (shift2 p.1), p.2) ∉ prev i h} := by
        ext p; simp [and_assoc]
      rw [heq]
      exact ((h0.inter h1).inter h2).inter h3)
  · have h0 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = true} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 0).comp measurable_fst)
        (MeasurableSet.singleton true)
    have h1 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = true} :=
      ((measurable_pi_apply (X := fun _ : ℕ => Bool) 1).comp measurable_fst)
        (MeasurableSet.singleton true)
    have h2 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (stream n p.1)} :=
      ((measurable_stream n).comp measurable_fst) (measurableSet_hasTag i)
    have h3 : MeasurableSet
        {p : (ℕ → Bool) × (ℕ → Bool) | (stripTag i (stream n p.1), p.2) ∈ prev i h} :=
      (((measurable_stripTag i).comp (measurable_stream n)).comp measurable_fst |>.prodMk
        measurable_snd) (hprev i h)
    exact (by
      have heq : {p : (ℕ → Bool) × (ℕ → Bool) |
          p.1 0 = true ∧ p.1 1 = true ∧ hasTag i (stream n p.1) ∧
            (stripTag i (stream n p.1), p.2) ∈ prev i h} =
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 = true} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 1 = true} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | hasTag i (stream n p.1)} ∩
          {p : (ℕ → Bool) × (ℕ → Bool) | (stripTag i (stream n p.1), p.2) ∈ prev i h} := by
        ext p; simp [and_assoc]
      rw [heq]
      exact ((h0.inter h1).inter h2).inter h3)

end Mo258842R1H2R1H2

theorem OMA.solution : OMA.R_mo_258842_R1_H2_R1.H2 := by
  intro rel level _ hwf hgen
  classical
  let U : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := hwf.fix (Mo258842R1H2R1H2.step rel)
  have hU_eq : ∀ j, U j = Mo258842R1H2R1H2.step rel j (fun i _ => U i) :=
    fun j => hwf.fix_eq (Mo258842R1H2R1H2.step rel) j
  have hU : ∀ j, MeasurableSet (U j) ∧
      ∀ s ∈ level j, ∃ code : ℕ → Bool, s = {z | (code, z) ∈ U j} := by
    intro j
    refine hwf.induction (C := fun j => MeasurableSet (U j) ∧
      ∀ s ∈ level j, ∃ code : ℕ → Bool, s = {z | (code, z) ∈ U j}) j ?_
    intro j ih
    constructor
    · rw [hU_eq j]
      exact Mo258842R1H2R1H2.measurableSet_step (fun i hi => (ih i hi).1)
    · intro s hs
      rcases hgen j s hs with rfl | ⟨i, rfl⟩ | ⟨i, t, hij, hti, rfl⟩ | ⟨idx, terms, hterms, rfl⟩
      · refine ⟨fun _ => false, ?_⟩
        ext z
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
        rw [hU_eq j]
        simp [Mo258842R1H2R1H2.step]
      · let code : ℕ → Bool := fun k => match k with
          | 0 => false
          | 1 => true
          | k + 2 => Mo258842R1H2R1H2.prependTag i (fun _ => false) k
        refine ⟨code, ?_⟩
        ext z
        rw [hU_eq j]
        simp only [Set.mem_ofPred_eq, Mo258842R1H2R1H2.step, Set.mem_union, Set.mem_iUnion]
        have hshift : Mo258842R1H2R1H2.shift2 code =
            Mo258842R1H2R1H2.prependTag i (fun _ => false) := rfl
        constructor
        · intro hz
          left; left
          refine ⟨i, rfl, rfl, ?_, hz⟩
          rw [hshift]
          exact Mo258842R1H2R1H2.hasTag_prependTag i (fun _ => false)
        · rintro ((⟨i', _, _, htag, hzi'⟩ | ⟨i', _, hfalse, _⟩) | ⟨n, i', _, hfalse, _⟩)
          · rw [hshift] at htag
            have heq := Mo258842R1H2R1H2.hasTag_inj htag
              (Mo258842R1H2R1H2.hasTag_prependTag i (fun _ => false))
            subst heq
            exact hzi'
          · cases hfalse
          · cases hfalse
      · obtain ⟨c', hc'⟩ := (ih i hij).2 t hti
        let code : ℕ → Bool := fun k => match k with
          | 0 => true
          | 1 => false
          | k + 2 => Mo258842R1H2R1H2.prependTag i c' k
        refine ⟨code, ?_⟩
        ext z
        rw [hU_eq j, hc']
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Mo258842R1H2R1H2.step, Set.mem_union,
          Set.mem_iUnion]
        have hshift : Mo258842R1H2R1H2.shift2 code =
            Mo258842R1H2R1H2.prependTag i c' := rfl
        constructor
        · intro hz
          left; right
          refine ⟨i, hij, rfl, rfl, ?_, ?_⟩
          · rw [hshift]
            exact Mo258842R1H2R1H2.hasTag_prependTag i c'
          · rw [hshift, Mo258842R1H2R1H2.stripTag_prependTag]
            exact hz
        · rintro ((⟨i', hfalse, _⟩ | ⟨i', hrel, _, _, htag, hnot⟩) | ⟨n, i', _, _, hfalse, _⟩)
          · cases hfalse
          · rw [hshift] at htag
            have heq := Mo258842R1H2R1H2.hasTag_inj htag
              (Mo258842R1H2R1H2.hasTag_prependTag i c')
            subst heq
            rw [hshift, Mo258842R1H2R1H2.stripTag_prependTag] at hnot
            exact hnot
          · cases hfalse
      · have hch : ∀ n, ∃ cn : ℕ → Bool, terms n = {z | (cn, z) ∈ U (idx n)} :=
          fun n => (ih (idx n) (hterms n).1).2 (terms n) (hterms n).2
        choose cn hcn using hch
        let code : ℕ → Bool := Mo258842R1H2R1H2.pack true true
          (fun n => Mo258842R1H2R1H2.prependTag (idx n) (cn n))
        refine ⟨code, ?_⟩
        ext z
        rw [hU_eq j]
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Mo258842R1H2R1H2.step, Set.mem_union]
        constructor
        · rintro ⟨n, hzn⟩
          right
          refine ⟨n, idx n, (hterms n).1, rfl, rfl, ?_, ?_⟩
          · rw [Mo258842R1H2R1H2.stream_pack]
            exact Mo258842R1H2R1H2.hasTag_prependTag (idx n) (cn n)
          · rw [Mo258842R1H2R1H2.stream_pack, Mo258842R1H2R1H2.stripTag_prependTag]
            rw [hcn n] at hzn
            exact hzn
        · rintro ((⟨i', hfalse, _⟩ | ⟨i', _, _, hfalse, _⟩) | ⟨n, i', hrel, _, _, htag, hin⟩)
          · cases hfalse
          · cases hfalse
          · rw [Mo258842R1H2R1H2.stream_pack] at htag hin
            have heq := Mo258842R1H2R1H2.hasTag_inj htag
              (Mo258842R1H2R1H2.hasTag_prependTag (idx n) (cn n))
            subst heq
            rw [Mo258842R1H2R1H2.stripTag_prependTag] at hin
            refine ⟨n, ?_⟩
            rw [hcn n]
            exact hin
  let test : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    ⋃ j : ℕ, {p : (ℕ → Bool) × (ℕ → Bool) |
      Mo258842R1H2R1H2.hasTag j p.1 ∧ (Mo258842R1H2R1H2.stripTag j p.1, p.2) ∈ U j}
  refine ⟨test, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun j => ?_
    have h1 : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | Mo258842R1H2R1H2.hasTag j p.1} :=
      measurable_fst (Mo258842R1H2R1H2.measurableSet_hasTag j)
    have h2 : MeasurableSet
        {p : (ℕ → Bool) × (ℕ → Bool) | (Mo258842R1H2R1H2.stripTag j p.1, p.2) ∈ U j} :=
      (((Mo258842R1H2R1H2.measurable_stripTag j).comp measurable_fst).prodMk measurable_snd)
        (hU j).1
    have heq : {p : (ℕ → Bool) × (ℕ → Bool) |
        Mo258842R1H2R1H2.hasTag j p.1 ∧ (Mo258842R1H2R1H2.stripTag j p.1, p.2) ∈ U j} =
        {p : (ℕ → Bool) × (ℕ → Bool) | Mo258842R1H2R1H2.hasTag j p.1} ∩
        {p : (ℕ → Bool) × (ℕ → Bool) | (Mo258842R1H2R1H2.stripTag j p.1, p.2) ∈ U j} := by
      ext p; simp
    rw [heq]
    exact h1.inter h2
  · intro j s hs
    obtain ⟨c, hc⟩ := (hU j).2 s hs
    refine ⟨Mo258842R1H2R1H2.prependTag j c, ?_⟩
    ext z
    rw [hc]
    simp only [test, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      refine ⟨j, Mo258842R1H2R1H2.hasTag_prependTag j c, ?_⟩
      rwa [Mo258842R1H2R1H2.stripTag_prependTag]
    · rintro ⟨j', htag, hmem⟩
      have heq := Mo258842R1H2R1H2.hasTag_inj htag (Mo258842R1H2R1H2.hasTag_prependTag j c)
      subst heq
      rwa [Mo258842R1H2R1H2.stripTag_prependTag] at hmem
