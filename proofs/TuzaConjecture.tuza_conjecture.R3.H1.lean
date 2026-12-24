import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3

/-!
Cover: the base pair of every marked triangle and all three edges of every other
member of the maximum packing. If a triangle T is not covered, every packing member
sharing an edge with T is marked and meets T in a non-base edge. Replace each such
member by base plus a tip, tips chosen greedily, and add T: a larger packing.
The page exchange idea is from N. M. Vuong, arXiv:2612.12882, Section 6.
-/

open TuzaConjecture

namespace TuzaR3H1

/-- Two finite sets meet in at most one element. -/
def M1 {V : Type} (s t : Finset V) : Prop :=
  ∀ a ∈ s, a ∈ t → ∀ b ∈ s, b ∈ t → a = b

lemma M1.symm {V : Type} {s t : Finset V} (h : M1 s t) : M1 t s :=
  fun a ha hat b hb hbt => h a hat ha b hbt hb

lemma m1_iff {V : Type} [DecidableEq V] (s t : Finset V) :
    ((s : Set V) ∩ (t : Set V)).ncard ≤ 1 ↔ M1 s t := by
  rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.card_le_one]
  constructor
  · intro h a ha hat b hb hbt
    exact h a (Finset.mem_inter.mpr ⟨ha, hat⟩) b (Finset.mem_inter.mpr ⟨hb, hbt⟩)
  · intro h a ha b hb
    exact h a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2 b
      (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2

/-- Greedy choice from lists: every earlier choice kills at most one option. -/
lemma greedy {α β : Type} [DecidableEq α] [DecidableEq β] (d : β)
    (bad : α → β → α → β → Prop)
    (hsymm : ∀ t x t' y, bad t x t' y → bad t' y t x) :
    ∀ (K : Finset α) (L : α → Finset β),
      (∀ t ∈ K, K.card ≤ (L t).card) →
      (∀ t ∈ K, ∀ t' ∈ K, t ≠ t' → ∀ y ∈ L t', ∀ x₁ ∈ L t, ∀ x₂ ∈ L t,
        bad t x₁ t' y → bad t x₂ t' y → x₁ = x₂) →
      ∃ x : α → β, (∀ t ∈ K, x t ∈ L t) ∧
        ∀ t ∈ K, ∀ t' ∈ K, t ≠ t' → ¬ bad t (x t) t' (x t') := by
  classical
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro L _ _
    exact ⟨fun _ => d, by simp, by simp⟩
  | insert t0 K0 ht0 ih =>
    intro L hcard hone
    have hpos : 0 < (L t0).card := by
      have := hcard t0 (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem ht0] at this
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
    have hL'sub : ∀ t, (L t).filter (fun x => ¬ bad t x t0 x0) ⊆ L t :=
      fun t => Finset.filter_subset _ _
    have hcard' : ∀ t ∈ K0, K0.card ≤ ((L t).filter (fun x => ¬ bad t x t0 x0)).card := by
      intro t ht
      have h1 := hcard t (Finset.mem_insert_of_mem ht)
      rw [Finset.card_insert_of_notMem ht0] at h1
      have hne : t ≠ t0 := fun h => ht0 (h ▸ ht)
      have h2 : ((L t).filter (fun x => bad t x t0 x0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hone t (Finset.mem_insert_of_mem ht) t0 (Finset.mem_insert_self _ _) hne x0 hx0
          a ha.1 b hb.1 ha.2 hb.2
      have h3 := Finset.card_filter_add_card_filter_not (s := L t) (fun x => bad t x t0 x0)
      omega
    have hone' : ∀ t ∈ K0, ∀ t' ∈ K0, t ≠ t' →
        ∀ y ∈ (L t').filter (fun x => ¬ bad t' x t0 x0),
        ∀ x₁ ∈ (L t).filter (fun x => ¬ bad t x t0 x0),
        ∀ x₂ ∈ (L t).filter (fun x => ¬ bad t x t0 x0),
        bad t x₁ t' y → bad t x₂ t' y → x₁ = x₂ := by
      intro t ht t' ht' hne y hy x₁ hx₁ x₂ hx₂
      exact hone t (Finset.mem_insert_of_mem ht) t' (Finset.mem_insert_of_mem ht') hne
        y (hL'sub _ hy) x₁ (hL'sub _ hx₁) x₂ (hL'sub _ hx₂)
    obtain ⟨x, hxL, hxbad⟩ :=
      ih (fun t => (L t).filter (fun x => ¬ bad t x t0 x0)) hcard' hone'
    refine ⟨Function.update x t0 x0, ?_, ?_⟩
    · intro t ht
      by_cases hne : t = t0
      · rw [hne, Function.update_self]
        exact hx0
      · rw [Function.update_of_ne hne]
        have ht' : t ∈ K0 := by
          rcases Finset.mem_insert.mp ht with h | h
          · exact absurd h hne
          · exact h
        exact hL'sub _ (hxL t ht')
    · intro t ht t' ht' hne
      by_cases h0 : t = t0
      · have hne' : t' ≠ t0 := fun h => hne (h0.trans h.symm)
        have ht'K : t' ∈ K0 := by
          rcases Finset.mem_insert.mp ht' with h | h
          · exact absurd h hne'
          · exact h
        rw [h0, Function.update_self, Function.update_of_ne hne']
        intro hb
        exact (Finset.mem_filter.mp (hxL t' ht'K)).2 (hsymm _ _ _ _ hb)
      · have htK : t ∈ K0 := by
          rcases Finset.mem_insert.mp ht with h | h
          · exact absurd h h0
          · exact h
        by_cases h0' : t' = t0
        · rw [h0', Function.update_self, Function.update_of_ne h0]
          exact (Finset.mem_filter.mp (hxL t htK)).2
        · have ht'K : t' ∈ K0 := by
            rcases Finset.mem_insert.mp ht' with h | h
            · exact absurd h h0'
            · exact h
          rw [Function.update_of_ne h0, Function.update_of_ne h0']
          exact hxbad t htK t' ht'K hne

lemma swap_ok {V : Type} [DecidableEq V] (t t' Bt : Finset V) (x : V) (hB : Bt ⊆ t)
    (hm : M1 t t') (hx : ∀ a ∈ Bt, a ∈ t' → x ∉ t') : M1 (insert x Bt) t' := by
  intro p hp hpt' r hr hrt'
  rcases Finset.mem_insert.mp hp with hpx | hp
  · rcases Finset.mem_insert.mp hr with hrx | hr
    · exact hpx.trans hrx.symm
    · exact absurd (hpx ▸ hpt') (hx r hr hrt')
  · rcases Finset.mem_insert.mp hr with hrx | hr
    · exact absurd (hrx ▸ hrt') (hx p hp hpt')
    · exact hm p (hB hp) hpt' r (hB hr) hrt'

lemma ins_ok {V : Type} [DecidableEq V] (Bt T : Finset V) (x : V) (hx : x ∉ T)
    (h : M1 Bt T) : M1 (insert x Bt) T := by
  intro p hp hpT r hr hrT
  rcases Finset.mem_insert.mp hp with hpx | hp
  · exact absurd (hpx ▸ hpT) hx
  · rcases Finset.mem_insert.mp hr with hrx | hr
    · exact absurd (hrx ▸ hrT) hx
    · exact h p hp hpT r hr hrT

/-- The shape of a marked packing member sharing a non-base edge with `T`. -/
lemma shape {V : Type} [DecidableEq V] (t Bt T : Finset V) (ht : t.card = 3) (hB : Bt ⊆ t)
    (hB2 : Bt.card = 2) (hT : T.card = 3) (h1 : M1 Bt T) (h2 : ¬ M1 t T) :
    ∃ a b q w, a ≠ b ∧ a ≠ q ∧ b ≠ q ∧ w ≠ a ∧ w ≠ q ∧ w ≠ b ∧ b ∉ T ∧
      t = {a, b, q} ∧ Bt = {a, b} ∧ T = {a, q, w} := by
  unfold M1 at h2
  push Not at h2
  obtain ⟨p, hpt, hpT, p', hp't, hp'T, hne⟩ := h2
  have hsd : (t \ Bt).card = 1 := by
    rw [Finset.card_sdiff_of_subset hB]; omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hsd
  have hqmem : ∀ z, z ∈ t → z ∉ Bt → z = q := by
    intro z hz hz'
    have : z ∈ t \ Bt := Finset.mem_sdiff.mpr ⟨hz, hz'⟩
    rw [hq] at this
    exact Finset.mem_singleton.mp this
  have hq' : q ∈ t ∧ q ∉ Bt := by
    have : q ∈ t \ Bt := by rw [hq]; exact Finset.mem_singleton_self _
    exact Finset.mem_sdiff.mp this
  have key : q ∈ T ∧ ∃ a ∈ Bt, a ∈ T := by
    by_cases hp : p ∈ Bt
    · by_cases hp' : p' ∈ Bt
      · exact absurd (h1 p hp hpT p' hp' hp'T) hne
      · have e := hqmem p' hp't hp'
        exact ⟨e ▸ hp'T, p, hp, hpT⟩
    · have e := hqmem p hpt hp
      by_cases hp' : p' ∈ Bt
      · exact ⟨e ▸ hpT, p', hp', hp'T⟩
      · exact absurd (e.trans (hqmem p' hp't hp').symm) hne
  obtain ⟨hqT, a, haB, haT⟩ := key
  have hBe : (Bt.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem haB]; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBe
  have hbmem : b ∈ Bt ∧ b ≠ a := by
    have : b ∈ Bt.erase a := by rw [hb]; exact Finset.mem_singleton_self _
    exact ⟨(Finset.mem_erase.mp this).2, (Finset.mem_erase.mp this).1⟩
  have hBall : ∀ z ∈ Bt, z = a ∨ z = b := by
    intro z hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have : z ∈ Bt.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
      rw [hb] at this
      exact Finset.mem_singleton.mp this
  have hbT : b ∉ T := fun h => hbmem.2 (h1 b hbmem.1 h a haB haT)
  have haq : a ≠ q := fun h => hq'.2 (h ▸ haB)
  have hbq : b ≠ q := fun h => hq'.2 (h ▸ hbmem.1)
  have hTe : ((T.erase a).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨haq.symm, hqT⟩),
      Finset.card_erase_of_mem haT]
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hTe
  have hwmem : w ≠ q ∧ w ≠ a ∧ w ∈ T := by
    have : w ∈ (T.erase a).erase q := by rw [hw]; exact Finset.mem_singleton_self _
    have h' := Finset.mem_erase.mp this
    have h'' := Finset.mem_erase.mp h'.2
    exact ⟨h'.1, h''.1, h''.2⟩
  refine ⟨a, b, q, w, hbmem.2.symm, haq, hbq, hwmem.2.1, hwmem.1, ?_, hbT, ?_, ?_, ?_⟩
  · intro h
    exact hbT (h ▸ hwmem.2.2)
  · ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hzB : z ∈ Bt
      · rcases hBall z hzB with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hqmem z hz hzB))
    · intro hz
      rcases hz with h | h | h
      · rw [h]; exact hB haB
      · rw [h]; exact hB hbmem.1
      · rw [h]; exact hq'.1
  · ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hBall z
    · intro hz
      rcases hz with h | h
      · rw [h]; exact haB
      · rw [h]; exact hbmem.1
  · ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzq : z = q
        · exact Or.inr (Or.inl hzq)
        · right; right
          have : z ∈ (T.erase a).erase q :=
            Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
          rw [hw] at this
          exact Finset.mem_singleton.mp this
    · intro hz
      rcases hz with h | h | h
      · rw [h]; exact haT
      · rw [h]; exact hqT
      · rw [h]; exact hwmem.2.2

lemma kprop {V : Type} [DecidableEq V] (s T : Finset V) (a b q w : V)
    (hwa : w ≠ a) (hwq : w ≠ q) (hwb : w ≠ b)
    (hs : s = {a, b, q}) (hT : T = {a, q, w}) :
    w ∈ T ∧ T \ s = {w} ∧ ∀ v ∈ T, v ≠ w → v ∈ s := by
  subst hs hT
  refine ⟨by simp, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact absurd (Or.inl h) hn
      · exact absurd (Or.inr (Or.inr h)) hn
      · exact h
    · intro h
      refine ⟨Or.inr (Or.inr h), ?_⟩
      rw [h]
      rintro (h' | h' | h')
      · exact hwa h'
      · exact hwb h'
      · exact hwq h'
  · intro v hv hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact absurd h hvw

lemma card_bound {V : Type} [DecidableEq V] (T : Finset V) (hT3 : T.card = 3)
    (K : Finset (Finset V))
    (hK : ∀ s ∈ K, ∃ z ∈ T, T \ s = {z} ∧ ∀ v ∈ T, v ≠ z → v ∈ s)
    (hKm : ∀ s ∈ K, ∀ s' ∈ K, s ≠ s' → M1 s s')
    (a q w : V) (haq : a ≠ q) (hwa : w ≠ a) (hwq : w ≠ q) (hT : T = {a, q, w})
    (Xt : Finset V) (hX3 : 3 ≤ Xt.card) (hXa : ∀ x ∈ Xt, x ≠ a ∧ x ≠ q)
    (hXs : ∀ x ∈ Xt, ∀ s ∈ K, a ∈ s → x ∉ s) :
    K.card ≤ (Xt.filter (fun x => x ∉ T)).card := by
  classical
  have haT : a ∈ T := by rw [hT]; simp
  have hqT : q ∈ T := by rw [hT]; simp
  have hwT : w ∈ T := by rw [hT]; simp
  have hinj : Set.InjOn (fun s => T \ s) (K : Set (Finset V)) := by
    intro s hs s' hs' heq
    by_contra hne
    obtain ⟨z, hz, hsz, hsall⟩ := hK s hs
    obtain ⟨z', hz', hsz', hsall'⟩ := hK s' hs'
    have hzz : z = z' := by
      have : ({z} : Finset V) = {z'} := by rw [← hsz, ← hsz']; exact heq
      exact Finset.singleton_injective this
    rw [← hzz] at hsall'
    have hc : 1 < (T.erase z).card := by
      rw [Finset.card_erase_of_mem hz, hT3]; norm_num
    obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hc
    have hp' := Finset.mem_erase.mp hp
    have hr' := Finset.mem_erase.mp hr
    exact hpr (hKm s hs s' hs' hne p (hsall p hp'.2 hp'.1) (hsall' p hp'.2 hp'.1)
      r (hsall r hr'.2 hr'.1) (hsall' r hr'.2 hr'.1))
  by_cases hw : w ∈ Xt
  · have hK2 : K.card ≤ ((T.erase q).image (fun z => ({z} : Finset V))).card := by
      apply Finset.card_le_card_of_injOn (fun s => T \ s) _ hinj
      intro s hs
      obtain ⟨z, hz, hsz, hsall⟩ := hK s hs
      change T \ s ∈ ((T.erase q).image (fun z => ({z} : Finset V)))
      rw [hsz]
      refine Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨?_, hz⟩, rfl⟩
      intro hzq
      rw [hzq] at hsall
      exact hXs w hw s hs (hsall a haT haq) (hsall w hwT hwq)
    have h2 : ((T.erase q).image (fun z => ({z} : Finset V))).card ≤ 2 := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem hqT, hT3]
    have h3 : (Xt.erase w).card ≤ (Xt.filter (fun x => x ∉ T)).card := by
      apply Finset.card_le_card
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      refine Finset.mem_filter.mpr ⟨hx'.2, ?_⟩
      rw [hT]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hXa x hx'.2).1, (hXa x hx'.2).2, hx'.1⟩
    rw [Finset.card_erase_of_mem hw] at h3
    omega
  · have hK3 : K.card ≤ (T.image (fun z => ({z} : Finset V))).card := by
      apply Finset.card_le_card_of_injOn (fun s => T \ s) _ hinj
      intro s hs
      obtain ⟨z, hz, hsz, hsall⟩ := hK s hs
      change T \ s ∈ (T.image (fun z => ({z} : Finset V)))
      rw [hsz]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have h2 : (T.image (fun z => ({z} : Finset V))).card ≤ 3 :=
      le_trans Finset.card_image_le (le_of_eq hT3)
    have h3 : Xt.filter (fun x => x ∉ T) = Xt := by
      apply Finset.filter_true_of_mem
      intro x hx
      rw [hT]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hXa x hx).1, (hXa x hx).2, fun h => hw (h ▸ hx)⟩
    rw [h3]
    omega

lemma conflict1 {V : Type} [DecidableEq V] (t Bt t' Bt' T : Finset V)
    (a b q w a' b' q' w' x y : V)
    (haq : a ≠ q) (hbT : b ∉ T) (ht : t = {a, b, q}) (hBt : Bt = {a, b}) (hT : T = {a, q, w})
    (ha'q' : a' ≠ q') (hb'T : b' ∉ T) (ht' : t' = {a', b', q'}) (hBt' : Bt' = {a', b'})
    (hT' : T = {a', q', w'})
    (hm : M1 t t')
    (hxT : x ∉ T) (hxt : x ∉ t) (hx : ∀ c ∈ Bt, c ∈ t' → x ∉ t')
    (hyT : y ∉ T) (hyt : y ∉ t') (hy : ∀ c ∈ Bt', c ∈ t → y ∉ t)
    (h : ¬ M1 (insert x Bt) (insert y Bt')) :
    x = y ∨ (y = b ∧ x = b') := by
  have haT : a ∈ T := by rw [hT]; simp
  have hqT : q ∈ T := by rw [hT]; simp
  have ha'T : a' ∈ T := by rw [hT']; simp
  have hq'T : q' ∈ T := by rw [hT']; simp
  have hat : a ∈ t := by rw [ht]; simp
  have hbt : b ∈ t := by rw [ht]; simp
  have hqt : q ∈ t := by rw [ht]; simp
  have ha't' : a' ∈ t' := by rw [ht']; simp
  have hb't' : b' ∈ t' := by rw [ht']; simp
  have hq't' : q' ∈ t' := by rw [ht']; simp
  have haB : a ∈ Bt := by rw [hBt]; simp
  have ha'B : a' ∈ Bt' := by rw [hBt']; simp
  have hbb' : b ≠ b' := by
    intro hbb
    have h1 : a' = a ∨ a' = q ∨ a' = w := by
      have := ha'T; rw [hT] at this; simpa using this
    have h2 : q' = a ∨ q' = q ∨ q' = w := by
      have := hq'T; rw [hT] at this; simpa using this
    have hz : ∃ z, z ∈ T ∧ z ∈ t ∧ z ∈ t' := by
      rcases h1 with h1 | h1 | h1
      · exact ⟨a', ha'T, h1 ▸ hat, ha't'⟩
      · exact ⟨a', ha'T, h1 ▸ hqt, ha't'⟩
      · rcases h2 with h2 | h2 | h2
        · exact ⟨q', hq'T, h2 ▸ hat, hq't'⟩
        · exact ⟨q', hq'T, h2 ▸ hqt, hq't'⟩
        · exact absurd (h1.trans h2.symm) ha'q'
    obtain ⟨z, hzT, hzt, hzt'⟩ := hz
    have : z = b := hm z hzt hzt' b hbt (hbb ▸ hb't')
    exact hbT (this ▸ hzT)
  unfold M1 at h
  push Not at h
  obtain ⟨p, hp, hp', r, hr, hr', hpr⟩ := h
  have cls : ∀ z, z ∈ insert x Bt → z ∈ insert y Bt' →
      (z = a ∧ a = a') ∨ (z = b ∧ b = y) ∨ (z = x ∧ (x = y ∨ x = b')) := by
    intro z hz hz'
    rw [hBt] at hz
    rw [hBt'] at hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with hzx | hza | hzb
    · rcases hz' with h | h | h
      · exact Or.inr (Or.inr ⟨hzx, Or.inl (hzx.symm.trans h)⟩)
      · exact absurd ((hzx.symm.trans h) ▸ ha'T) hxT
      · exact Or.inr (Or.inr ⟨hzx, Or.inr (hzx.symm.trans h)⟩)
    · rcases hz' with h | h | h
      · exact absurd ((hza.symm.trans h) ▸ haT) hyT
      · exact Or.inl ⟨hza, hza.symm.trans h⟩
      · exact absurd ((hza.symm.trans h) ▸ haT) hb'T
    · rcases hz' with h | h | h
      · exact Or.inr (Or.inl ⟨hzb, hzb.symm.trans h⟩)
      · exact absurd ((hzb.symm.trans h).symm ▸ ha'T) hbT
      · exact absurd (hzb.symm.trans h) hbb'
  have hxb : x ≠ b := fun e => hxt (e ▸ hbt)
  have hxa : x ≠ a := fun e => hxt (e ▸ hat)
  have hab : a ≠ b := by
    intro e
    exact hbT (e ▸ haT)
  rcases cls p hp hp' with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ | ⟨e1, e1'⟩
  · rcases cls r hr hr' with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ | ⟨e2, e2'⟩
    · exact absurd (e1.trans e2.symm) hpr
    · exfalso
      exact hy a' ha'B (e1' ▸ hat) (e2' ▸ hbt)
    · rcases e2' with e2' | e2'
      · exact Or.inl e2'
      · exfalso
        exact hx a haB (e1' ▸ ha't') (e2' ▸ hb't')
  · rcases cls r hr hr' with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ | ⟨e2, e2'⟩
    · exfalso
      exact hy a' ha'B (e2' ▸ hat) (e1' ▸ hbt)
    · exact absurd (e1.trans e2.symm) hpr
    · rcases e2' with e2' | e2'
      · exact absurd (e2'.trans e1'.symm) hxb
      · exact Or.inr ⟨e1'.symm, e2'⟩
  · rcases cls r hr hr' with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ | ⟨e2, e2'⟩
    · rcases e1' with e1' | e1'
      · exact Or.inl e1'
      · exfalso
        exact hx a haB (e2' ▸ ha't') (e1' ▸ hb't')
    · rcases e1' with e1' | e1'
      · exact absurd (e1'.trans e2'.symm) hxb
      · exact Or.inr ⟨e2'.symm, e1'⟩
    · exact absurd (e1.trans e2.symm) hpr

/-- The exchange: an uncovered triangle gives a packing with one more member. -/
lemma exchange {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (P S : Finset (Finset V)) (B X : Finset V → Finset V)
    (hPc : ∀ t ∈ P, G.IsNClique 3 t)
    (hPm : ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → M1 t t')
    (hbook : ∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
      ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
        ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s)
    (T : Finset V) (hT : G.IsNClique 3 T)
    (hunS : ∀ t ∈ S, M1 (B t) T) (hunP : ∀ t ∈ P, t ∉ S → M1 t T) :
    ∃ φ : Finset V → Finset V, (∀ t ∈ P, G.IsNClique 3 (φ t)) ∧ (∀ t ∈ P, M1 (φ t) T) ∧
      (∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → M1 (φ t) (φ t')) := by
  classical
  have hT3 : T.card = 3 := hT.card_eq
  have hKP : ∀ t ∈ P.filter (fun t => ¬ M1 t T), t ∈ P :=
    fun t ht => (Finset.mem_filter.mp ht).1
  have hKn : ∀ t ∈ P.filter (fun t => ¬ M1 t T), ¬ M1 t T :=
    fun t ht => (Finset.mem_filter.mp ht).2
  have hKS : ∀ t ∈ P.filter (fun t => ¬ M1 t T), t ∈ S := by
    intro t ht
    by_contra h
    exact hKn t ht (hunP t (hKP t ht) h)
  have hsh : ∀ t ∈ P.filter (fun t => ¬ M1 t T),
      ∃ a b q w, a ≠ b ∧ a ≠ q ∧ b ≠ q ∧ w ≠ a ∧ w ≠ q ∧ w ≠ b ∧ b ∉ T ∧
      t = {a, b, q} ∧ B t = {a, b} ∧ T = {a, q, w} := by
    intro t ht
    have hb := hbook t (hKS t ht)
    exact shape t (B t) T (hPc t (hKP t ht)).card_eq hb.1 hb.2.1 hT3 (hunS t (hKS t ht))
      (hKn t ht)
  have hKz : ∀ s ∈ P.filter (fun t => ¬ M1 t T),
      ∃ z ∈ T, T \ s = {z} ∧ ∀ v ∈ T, v ≠ z → v ∈ s := by
    intro s hs
    obtain ⟨a, b, q, w, hab, haq, hbq, hwa, hwq, hwb, hbT, hs', hBs, hTs⟩ := hsh s hs
    exact ⟨w, kprop s T a b q w hwa hwq hwb hs' hTs⟩
  have hsymm : ∀ (t : Finset V) (x : V) (t' : Finset V) (y : V),
      ¬ M1 (insert x (B t)) (insert y (B t')) → ¬ M1 (insert y (B t')) (insert x (B t)) := by
    intro t x t' y h h'
    exact h h'.symm
  have hcard : ∀ t ∈ P.filter (fun t => ¬ M1 t T),
      (P.filter (fun t => ¬ M1 t T)).card ≤ ((X t).filter (fun x => x ∉ T)).card := by
    intro t ht
    obtain ⟨a, b, q, w, hab, haq, hbq, hwa, hwq, hwb, hbT, ht', hBt, hTt⟩ := hsh t ht
    have hb := hbook t (hKS t ht)
    refine card_bound T hT3 _ hKz (fun s hs s' hs' hne => hPm s (hKP s hs) s' (hKP s' hs') hne)
      a q w haq hwa hwq hTt (X t) hb.2.2.1 ?_ ?_
    · intro x hx
      have hxt := (hb.2.2.2 x hx).1
      rw [ht'] at hxt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxt
      exact ⟨hxt.1, hxt.2.2⟩
    · intro x hx s hs has
      refine (hb.2.2.2 x hx).2.2 a ?_ s (hKP s hs) has
      rw [hBt]; simp
  have hone : ∀ t ∈ P.filter (fun t => ¬ M1 t T), ∀ t' ∈ P.filter (fun t => ¬ M1 t T),
      t ≠ t' → ∀ y ∈ (X t').filter (fun x => x ∉ T),
      ∀ x₁ ∈ (X t).filter (fun x => x ∉ T), ∀ x₂ ∈ (X t).filter (fun x => x ∉ T),
      ¬ M1 (insert x₁ (B t)) (insert y (B t')) → ¬ M1 (insert x₂ (B t)) (insert y (B t')) →
      x₁ = x₂ := by
    intro t ht t' ht' hne y hy x₁ hx₁ x₂ hx₂ h1 h2
    obtain ⟨a, b, q, w, hab, haq, hbq, hwa, hwq, hwb, hbT, hteq, hBt, hTt⟩ := hsh t ht
    obtain ⟨a', b', q', w', hab', haq', hbq', hwa', hwq', hwb', hbT', hteq', hBt', hTt'⟩ :=
      hsh t' ht'
    have hb := hbook t (hKS t ht)
    have hb' := hbook t' (hKS t' ht')
    have hy' := Finset.mem_filter.mp hy
    have hx₁' := Finset.mem_filter.mp hx₁
    have hx₂' := Finset.mem_filter.mp hx₂
    have hm := hPm t (hKP t ht) t' (hKP t' ht') hne
    have c1 := conflict1 t (B t) t' (B t') T a b q w a' b' q' w' x₁ y haq hbT hteq hBt hTt
      haq' hbT' hteq' hBt' hTt' hm hx₁'.2 (hb.2.2.2 x₁ hx₁'.1).1
      (fun c hc hct' => (hb.2.2.2 x₁ hx₁'.1).2.2 c hc t' (hKP t' ht') hct')
      hy'.2 (hb'.2.2.2 y hy'.1).1
      (fun c hc hct => (hb'.2.2.2 y hy'.1).2.2 c hc t (hKP t ht) hct) h1
    have c2 := conflict1 t (B t) t' (B t') T a b q w a' b' q' w' x₂ y haq hbT hteq hBt hTt
      haq' hbT' hteq' hBt' hTt' hm hx₂'.2 (hb.2.2.2 x₂ hx₂'.1).1
      (fun c hc hct' => (hb.2.2.2 x₂ hx₂'.1).2.2 c hc t' (hKP t' ht') hct')
      hy'.2 (hb'.2.2.2 y hy'.1).1
      (fun c hc hct => (hb'.2.2.2 y hy'.1).2.2 c hc t (hKP t ht) hct) h2
    have hbt : b ∈ t := by rw [hteq]; simp
    rcases c1 with c1 | ⟨c1, c1'⟩
    · rcases c2 with c2 | ⟨c2, c2'⟩
      · exact c1.trans c2.symm
      · exfalso
        apply (hb.2.2.2 x₁ hx₁'.1).1
        rw [c1, c2]
        exact hbt
    · rcases c2 with c2 | ⟨c2, c2'⟩
      · exfalso
        apply (hb.2.2.2 x₂ hx₂'.1).1
        rw [c2, c1]
        exact hbt
      · exact c1'.trans c2'.symm
  obtain ⟨d, hd⟩ : T.Nonempty := by
    rw [← Finset.card_pos, hT3]; norm_num
  obtain ⟨x, hxL, hxbad⟩ := greedy d
    (fun (t : Finset V) (x : V) (t' : Finset V) (y : V) =>
      ¬ M1 (insert x (B t)) (insert y (B t')))
    hsymm (P.filter (fun t => ¬ M1 t T)) (fun t => (X t).filter (fun x => x ∉ T)) hcard hone
  refine ⟨fun t => if t ∈ P.filter (fun t => ¬ M1 t T) then insert (x t) (B t) else t,
    ?_, ?_, ?_⟩
  · intro t ht
    beta_reduce
    by_cases hK : t ∈ P.filter (fun t => ¬ M1 t T)
    · rw [if_pos hK]
      exact ((hbook t (hKS t hK)).2.2.2 (x t) (Finset.mem_filter.mp (hxL t hK)).1).2.1
    · rw [if_neg hK]
      exact hPc t ht
  · intro t ht
    beta_reduce
    by_cases hK : t ∈ P.filter (fun t => ¬ M1 t T)
    · rw [if_pos hK]
      exact ins_ok (B t) T (x t) (Finset.mem_filter.mp (hxL t hK)).2 (hunS t (hKS t hK))
    · rw [if_neg hK]
      by_contra h
      exact hK (Finset.mem_filter.mpr ⟨ht, h⟩)
  · intro t ht t' ht' hne
    beta_reduce
    by_cases hK : t ∈ P.filter (fun t => ¬ M1 t T) <;>
      by_cases hK' : t' ∈ P.filter (fun t => ¬ M1 t T)
    · rw [if_pos hK, if_pos hK']
      exact not_not.mp (hxbad t hK t' hK' hne)
    · rw [if_pos hK, if_neg hK']
      have hb := hbook t (hKS t hK)
      exact swap_ok t t' (B t) (x t) hb.1 (hPm t ht t' ht' hne)
        (fun a ha hat' =>
          (hb.2.2.2 (x t) (Finset.mem_filter.mp (hxL t hK)).1).2.2 a ha t' ht' hat')
    · rw [if_neg hK, if_pos hK']
      have hb := hbook t' (hKS t' hK')
      exact (swap_ok t' t (B t') (x t') hb.1 (hPm t' ht' t ht (Ne.symm hne))
        (fun a ha hat =>
          (hb.2.2.2 (x t') (Finset.mem_filter.mp (hxL t' hK')).1).2.2 a ha t ht hat)).symm
    · rw [if_neg hK, if_neg hK']
      exact hPm t ht t' ht' hne

end TuzaR3H1

open TuzaR3H1

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R3.H1 := by
  intro V _ _ G P S B X hP hmax hS hbook
  classical
  have hPc : ∀ t ∈ P, G.IsNClique 3 t := fun t ht => hP.1 t (Finset.mem_coe.mpr ht)
  have hPm : ∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → M1 t t' := by
    intro t ht t' ht' hne
    exact (m1_iff t t').mp (hP.2 t (Finset.mem_coe.mpr ht) t' (Finset.mem_coe.mpr ht') hne)
  have hbdd : BddAbove {n : ℕ | ∃ U : Set (Finset V),
      IsTrianglePacking G U ∧ U.ncard = n} := by
    refine ⟨Nat.card (Finset V), ?_⟩
    rintro n ⟨U, _, rfl⟩
    exact Set.ncard_le_card U
  have hf1 : ∀ t ∈ S, (if t ∈ S then B t else t) = B t := fun t ht => if_pos ht
  have hf2 : ∀ t, t ∉ S → (if t ∈ S then B t else t) = t := fun t ht => if_neg ht
  have hfsub : ∀ t ∈ P, (if t ∈ S then B t else t) ⊆ t := by
    intro t ht
    by_cases h : t ∈ S
    · rw [hf1 t h]; exact (hbook t h).1
    · rw [hf2 t h]
  have hcover : IsTriangleCover G
      ((P.biUnion (fun t => (if t ∈ S then B t else t).offDiag.image Sym2.mk.uncurry) :
        Finset (Sym2 V)) : Set (Sym2 V)) := by
    constructor
    · intro e he
      obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_offDiag] at hab
      exact (hPc t ht).isClique (hfsub t ht hab.1) (hfsub t ht hab.2.1) hab.2.2
    · intro T hT
      by_contra hno
      push Not at hno
      have hun : ∀ t ∈ P, M1 (if t ∈ S then B t else t) T := by
        intro t ht a ha haT b hb hbT
        by_contra hab
        obtain ⟨z, hz, hzT⟩ := hno s(a, b) (by
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨t, ht, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩)
        rcases Sym2.mem_iff.mp hz with h | h
        · exact hzT (h ▸ haT)
        · exact hzT (h ▸ hbT)
      obtain ⟨φ, h1, h2, h3⟩ := exchange G P S B X hPc hPm hbook T hT
        (fun t ht => by have := hun t (hS ht); rwa [hf1 t ht] at this)
        (fun t ht hts => by have := hun t ht; rwa [hf2 t hts] at this)
      have hinj : Set.InjOn φ (P : Set (Finset V)) := by
        intro t ht t' ht' heq
        by_contra hne
        have hm := h3 t ht t' ht' hne
        rw [← heq] at hm
        have hc : 1 < (φ t).card := by rw [(h1 t ht).card_eq]; norm_num
        obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hc
        exact hpr (hm p hp hp r hr hr)
      have hTn : T ∉ P.image φ := by
        intro hmem
        obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
        have hm := h2 t ht
        rw [heq] at hm
        have hc : 1 < T.card := by rw [hT.card_eq]; norm_num
        obtain ⟨p, hp, r, hr, hpr⟩ := Finset.one_lt_card.mp hc
        exact hpr (hm p hp hp r hr hr)
      have hcardP' : (insert T (P.image φ)).card = P.card + 1 := by
        rw [Finset.card_insert_of_notMem hTn, Finset.card_image_of_injOn hinj]
      have hpack : IsTrianglePacking G ((insert T (P.image φ) : Finset (Finset V)) :
          Set (Finset V)) := by
        constructor
        · intro t ht
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with h | h
          · rw [h]; exact hT
          · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp h
            rw [← hst]; exact h1 s hs
        · intro t₁ ht₁ t₂ ht₂ hne
          rw [m1_iff]
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht₁) with e₁ | e₁
          · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht₂) with e₂ | e₂
            · exact absurd (e₁.trans e₂.symm) hne
            · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp e₂
              rw [e₁, ← hst]
              exact (h2 s hs).symm
          · obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp e₁
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht₂) with e₂ | e₂
            · rw [e₂, ← hst]
              exact h2 s hs
            · obtain ⟨s', hs', hst'⟩ := Finset.mem_image.mp e₂
              rw [← hst, ← hst']
              refine h3 s hs s' hs' ?_
              intro hss
              apply hne
              rw [← hst, ← hst', hss]
      have hle : (insert T (P.image φ)).card ≤ trianglePackingNumber G :=
        le_csSup hbdd ⟨_, hpack, Set.ncard_coe_finset _⟩
      omega
  have hcardC : (P.biUnion (fun t => (if t ∈ S then B t else t).offDiag.image
      Sym2.mk.uncurry)).card + 2 * S.card ≤ 3 * P.card := by
    have h1 : (P.biUnion (fun t => (if t ∈ S then B t else t).offDiag.image
        Sym2.mk.uncurry)).card ≤ ∑ t ∈ P, (if t ∈ S then 1 else 3) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum ?_)
      intro t ht
      rw [Sym2.card_image_offDiag]
      by_cases h : t ∈ S
      · rw [hf1 t h, (hbook t h).2.1, if_pos h]
        decide
      · rw [hf2 t h, (hPc t ht).card_eq, if_neg h]
        decide
    have e1 : ∑ t ∈ S, (if t ∈ S then 1 else 3) = S.card := by
      have : ∀ t ∈ S, (if t ∈ S then 1 else 3) = 1 := fun t ht => if_pos ht
      rw [Finset.sum_congr rfl this]
      simp
    have e2 : ∑ t ∈ P \ S, (if t ∈ S then 1 else 3) = 3 * (P \ S).card := by
      have : ∀ t ∈ P \ S, (if t ∈ S then 1 else 3) = 3 :=
        fun t ht => if_neg (Finset.mem_sdiff.mp ht).2
      rw [Finset.sum_congr rfl this]
      simp [mul_comm]
    have e3 := Finset.sum_sdiff hS (f := fun t => if t ∈ S then (1 : ℕ) else 3)
    have e4 := Finset.card_sdiff_of_subset hS
    have e5 := Finset.card_le_card hS
    omega
  have hcover_le : triangleCoverNumber G ≤ (P.biUnion (fun t =>
      (if t ∈ S then B t else t).offDiag.image Sym2.mk.uncurry)).card :=
    Nat.sInf_le ⟨_, hcover, Set.ncard_coe_finset _⟩
  omega
