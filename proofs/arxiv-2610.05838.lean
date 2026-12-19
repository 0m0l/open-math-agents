import OMAStatements.S_arxiv_2610_05838
import Mathlib

namespace OMA.S_arxiv_2610_05838.Proof

open Set

def along : Bool → ℝ × ℝ → ℝ
  | true, p => p.1
  | false, p => p.2

def across : Bool → ℝ × ℝ → ℝ
  | true, p => p.2
  | false, p => p.1

def pt : Bool → ℝ → ℝ → ℝ × ℝ
  | true, c, e => (e, c)
  | false, c, e => (c, e)

def Seg (h : Bool) (c l r : ℝ) : Set (ℝ × ℝ) :=
  {p | across h p = c ∧ l ≤ along h p ∧ along h p ≤ r}

def OSeg (h : Bool) (c l r : ℝ) : Set (ℝ × ℝ) :=
  {p | across h p = c ∧ l < along h p ∧ along h p < r}

theorem eq_pt (h : Bool) (p : ℝ × ℝ) : p = pt h (across h p) (along h p) := by
  cases h <;> rfl

theorem along_pt (h : Bool) (c e : ℝ) : along h (pt h c e) = e := by cases h <;> rfl
theorem across_pt (h : Bool) (c e : ℝ) : across h (pt h c e) = c := by cases h <;> rfl
theorem along_pt' (h : Bool) (c e : ℝ) : along (!h) (pt h c e) = c := by cases h <;> rfl
theorem across_pt' (h : Bool) (c e : ℝ) : across (!h) (pt h c e) = e := by cases h <;> rfl

theorem conv (x y : ℝ × ℝ) (hne : x ≠ y) (hax : x.1 = y.1 ∨ x.2 = y.2) :
    ∃ (h : Bool) (c l r : ℝ), l < r ∧ segment ℝ x y = Seg h c l r ∧
      openSegment ℝ x y = OSeg h c l r ∧ (pt h c l = x ∨ pt h c l = y) ∧
      (pt h c r = x ∨ pt h c r = y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at hax
  by_cases h2 : x2 = y2
  · subst h2
    have h1 : x1 ≠ y1 := fun h => hne (by rw [h])
    refine ⟨true, x2, min x1 y1, max x1 y1, min_lt_max.mpr h1, ?_, ?_, ?_, ?_⟩
    · rw [← Prod.image_mk_segment_left, segment_eq_Icc']
      ext ⟨p1, p2⟩
      simp only [mem_image, mem_Icc, Prod.mk.injEq, Seg, along, across, mem_setOf_eq]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact ⟨p1, hs, rfl, rfl⟩
    · rw [← Prod.image_mk_openSegment_left, openSegment_eq_Ioo' h1]
      ext ⟨p1, p2⟩
      simp only [mem_image, mem_Ioo, Prod.mk.injEq, OSeg, along, across, mem_setOf_eq]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact ⟨p1, hs, rfl, rfl⟩
    · rcases min_choice x1 y1 with h | h <;> rw [h] <;> simp [pt]
    · rcases max_choice x1 y1 with h | h <;> rw [h] <;> simp [pt]
  · have h1 : x1 = y1 := hax.resolve_right h2
    subst h1
    refine ⟨false, x1, min x2 y2, max x2 y2, min_lt_max.mpr h2, ?_, ?_, ?_, ?_⟩
    · rw [← Prod.image_mk_segment_right, segment_eq_Icc']
      ext ⟨p1, p2⟩
      simp only [mem_image, mem_Icc, Prod.mk.injEq, Seg, along, across, mem_setOf_eq]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact ⟨p2, hs, rfl, rfl⟩
    · rw [← Prod.image_mk_openSegment_right, openSegment_eq_Ioo' h2]
      ext ⟨p1, p2⟩
      simp only [mem_image, mem_Ioo, Prod.mk.injEq, OSeg, along, across, mem_setOf_eq]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact ⟨p2, hs, rfl, rfl⟩
    · rcases min_choice x2 y2 with h | h <;> rw [h] <;> simp [pt]
    · rcases max_choice x2 y2 with h | h <;> rw [h] <;> simp [pt]

/-- Two parallel segments that meet, with disjoint interiors, lie on one line and touch. -/
theorem par {h : Bool} {c1 l1 r1 c2 l2 r2 : ℝ} (h1 : l1 < r1) (h2 : l2 < r2)
    (hi : (Seg h c1 l1 r1 ∩ Seg h c2 l2 r2).Nonempty)
    (hd : Disjoint (OSeg h c1 l1 r1) (OSeg h c2 l2 r2)) : c1 = c2 ∧ (r1 = l2 ∨ r2 = l1) := by
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, ⟨hq1, hq2, hq3⟩⟩ := hi
  have hc : c1 = c2 := hp1.symm.trans hq1
  refine ⟨hc, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hne1, hne2⟩ := hne
  have hlo : max l1 l2 < min r1 r2 := by
    rcases le_total l1 l2 with a | a <;> rcases le_total r1 r2 with b | b <;>
      simp only [max_eq_right, max_eq_left, min_eq_left, min_eq_right, a, b]
    · exact lt_of_le_of_ne (by linarith) hne1.symm
    · exact h2
    · exact h1
    · exact lt_of_le_of_ne (by linarith) hne2.symm
  set m := (max l1 l2 + min r1 r2) / 2
  have hm1 : max l1 l2 < m := by simp only [m]; linarith
  have hm2 : m < min r1 r2 := by simp only [m]; linarith
  have : pt h c1 m ∈ OSeg h c1 l1 r1 ∩ OSeg h c2 l2 r2 := by
    refine ⟨⟨across_pt _ _ _, ?_, ?_⟩, ⟨(across_pt _ _ _).trans hc, ?_, ?_⟩⟩ <;> rw [along_pt]
    · exact lt_of_le_of_lt (le_max_left _ _) hm1
    · exact lt_of_lt_of_le hm2 (min_le_left _ _)
    · exact lt_of_le_of_lt (le_max_right _ _) hm1
    · exact lt_of_lt_of_le hm2 (min_le_right _ _)
  exact (Set.disjoint_left.mp hd) this.1 this.2

theorem touch {h : Bool} {c l1 r1 l2 r2 : ℝ} (h1 : l1 < r1) (h2 : l2 < r2) (he : r1 = l2) :
    Seg h c l1 r1 ∩ Seg h c l2 r2 = {pt h c r1} := by
  ext p
  simp only [Seg, mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hp1, hp2, hp3⟩, ⟨-, hq2, hq3⟩⟩
    rw [eq_pt h p, hp1]
    congr 1
    linarith
  · rintro rfl
    refine ⟨⟨across_pt _ _ _, ?_, ?_⟩, ⟨across_pt _ _ _, ?_, ?_⟩⟩ <;> rw [along_pt] <;> linarith

theorem perp {h : Bool} {c1 l1 r1 c2 l2 r2 : ℝ} {p : ℝ × ℝ}
    (hp1 : p ∈ Seg h c1 l1 r1) (hp2 : p ∈ Seg (!h) c2 l2 r2) : p = pt h c1 c2 := by
  obtain ⟨a1, -, -⟩ := hp1
  obtain ⟨b1, -, -⟩ := hp2
  rw [eq_pt h p, a1]
  congr 1
  cases h <;> simpa [across, along] using b1

variable {ι : Type} (h : ι → Bool) (c l r : ι → ℝ)

/-- Key step: two parallel segments touch at `P`; any third one meeting both is perpendicular
and passes through `P`. -/
theorem key (hlr : ∀ t, l t < r t) (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpar : h i = h j)
    (hint : ∀ s t, s ≠ t → (Seg (h s) (c s) (l s) (r s) ∩ Seg (h t) (c t) (l t) (r t)).Nonempty)
    (hdis : ∀ s t, s ≠ t → Disjoint (OSeg (h s) (c s) (l s) (r s)) (OSeg (h t) (c t) (l t) (r t))) :
    ∃ P, Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) = {P} ∧
      P ∈ Seg (h k) (c k) (l k) (r k) ∧ h k ≠ h i ∧
      (P = pt (h i) (c i) (l i) ∨ P = pt (h i) (c i) (r i)) ∧
      (P = pt (h j) (c j) (l j) ∨ P = pt (h j) (c j) (r j)) := by
  have hij' := hint i j hij
  rw [← hpar] at hij'
  have hdij := hdis i j hij
  rw [← hpar] at hdij
  obtain ⟨hc, hlr'⟩ := par (hlr i) (hlr j) hij' hdij
  -- the touching point
  obtain ⟨P, hP, hPi, hPj⟩ : ∃ P, Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) = {P} ∧
      (P = pt (h i) (c i) (l i) ∨ P = pt (h i) (c i) (r i)) ∧
      (P = pt (h j) (c j) (l j) ∨ P = pt (h j) (c j) (r j)) := by
    rw [← hpar, ← hc]
    rcases hlr' with e | e
    · exact ⟨_, touch (hlr i) (hlr j) e, Or.inr rfl, Or.inl (by rw [e])⟩
    · refine ⟨_, ?_, Or.inl (by rw [e]), Or.inr rfl⟩
      rw [inter_comm]
      exact touch (hlr j) (hlr i) e
  refine ⟨P, hP, ?_, ?_, hPi, hPj⟩
  · by_cases hk : h k = h i
    · exfalso
      have hik' := hint i k hik
      have hjk' := hint j k hjk
      have hdik := hdis i k hik
      have hdjk := hdis j k hjk
      rw [hk] at hik' hdik
      rw [hk, ← hpar] at hjk' hdjk
      obtain ⟨-, e2⟩ := par (hlr i) (hlr k) hik' hdik
      obtain ⟨-, e3⟩ := par (hlr j) (hlr k) hjk' hdjk
      have := hlr i; have := hlr j; have := hlr k
      rcases hlr' with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> linarith
    · have hk' : h k = !(h i) := by cases hh : h i <;> cases hk2 : h k <;> simp_all
      obtain ⟨q, hqk, hqi⟩ := hint k i (Ne.symm hik)
      obtain ⟨q', hq'k, hq'j⟩ := hint k j (Ne.symm hjk)
      rw [hk'] at hqk hq'k
      have e1 := perp hqi hqk
      rw [← hpar] at hq'j
      have e2 := perp hq'j hq'k
      have hqq : q = q' := by rw [e1, e2, hc]
      have : q ∈ Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) := ⟨hqi, by
        rw [hqq, ← hpar]; exact hq'j⟩
      rw [hP, mem_singleton_iff] at this
      rw [← this]
      rw [hk']
      exact hqk
  · intro hk
    -- same orientation leads to three parallel touching segments
    have hik' := hint i k hik
    have hjk' := hint j k hjk
    have hdik := hdis i k hik
    have hdjk := hdis j k hjk
    rw [hk] at hik' hdik
    rw [hk, ← hpar] at hjk' hdjk
    obtain ⟨-, e2⟩ := par (hlr i) (hlr k) hik' hdik
    obtain ⟨-, e3⟩ := par (hlr j) (hlr k) hjk' hdjk
    have := hlr i; have := hlr j; have := hlr k
    rcases hlr' with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> linarith

end OMA.S_arxiv_2610_05838.Proof

open Set OMA.S_arxiv_2610_05838.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor
  · intro a b hne hax hint hdis
    choose h c l r hlr hseg hoseg hl hr using fun i => conv (a i) (b i) (hne i) (hax i)
    have hint' : ∀ s t, s ≠ t →
        (Seg (h s) (c s) (l s) (r s) ∩ Seg (h t) (c t) (l t) (r t)).Nonempty := by
      intro s t hst; rw [← hseg, ← hseg]; exact hint s t hst
    have hdis' : ∀ s t, s ≠ t →
        Disjoint (OSeg (h s) (c s) (l s) (r s)) (OSeg (h t) (c t) (l t) (r t)) := by
      intro s t hst; rw [← hoseg, ← hoseg]; exact hdis s t hst
    have tri : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → h i = h j →
        ∃! p : ℝ × ℝ, ∀ t, p ∈ segment ℝ (a t) (b t) := by
      intro i j k hij hik hjk hpar
      obtain ⟨P, hP, hPk, -, -, -⟩ := key h c l r hlr i j k hij hik hjk hpar hint' hdis'
      have hPij : P ∈ Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) := by
        rw [hP]; rfl
      have hall : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k := by
        intro t
        simp only [ne_eq, Fin.ext_iff] at hij hik hjk ⊢
        have := t.isLt; have := i.isLt; have := j.isLt; have := k.isLt
        omega
      refine ⟨P, fun t => ?_, fun q hq => ?_⟩
      · rw [hseg]
        rcases hall t with rfl | rfl | rfl
        · exact hPij.1
        · exact hPij.2
        · exact hPk
      · have hq' : q ∈ Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) := by
          have h1 := hq i; have h2 := hq j
          rw [hseg] at h1 h2
          exact ⟨h1, h2⟩
        rw [hP] at hq'
        exact hq'
    by_cases h01 : h 0 = h 1
    · exact tri 0 1 2 (by decide) (by decide) (by decide) h01
    by_cases h02 : h 0 = h 2
    · exact tri 0 2 1 (by decide) (by decide) (by decide) h02
    have h12 : h 1 = h 2 := by
      cases h0 : h 0 <;> cases h1 : h 1 <;> cases h2 : h 2 <;> simp_all
    exact tri 1 2 0 (by decide) (by decide) (by decide) h12
  · intro a b hne hax hint hdis
    choose h c l r hlr hseg hoseg hl hr using fun i => conv (a i) (b i) (hne i) (hax i)
    have hint' : ∀ s t, s ≠ t →
        (Seg (h s) (c s) (l s) (r s) ∩ Seg (h t) (c t) (l t) (r t)).Nonempty := by
      intro s t hst; rw [← hseg, ← hseg]; exact hint s t hst
    have hdis' : ∀ s t, s ≠ t →
        Disjoint (OSeg (h s) (c s) (l s) (r s)) (OSeg (h t) (c t) (l t) (r t)) := by
      intro s t hst; rw [← hoseg, ← hoseg]; exact hdis s t hst
    have endpt : ∀ t (P : ℝ × ℝ), (P = pt (h t) (c t) (l t) ∨ P = pt (h t) (c t) (r t)) →
        (P = a t ∨ P = b t) := by
      intro t P hP
      rcases hP with rfl | rfl
      · exact hl t
      · exact hr t
    have quad : ∀ i j k m : Fin 4, i ≠ j → i ≠ k → j ≠ k → i ≠ m → j ≠ m → k ≠ m →
        h i = h j → ∃ p : ℝ × ℝ, (∀ t, p ∈ segment ℝ (a t) (b t) ∧ (p = a t ∨ p = b t)) ∧
          ∀ q : ℝ × ℝ, (∀ t, q ∈ segment ℝ (a t) (b t)) → q = p := by
      intro i j k m hij hik hjk him hjm hkm hpar
      obtain ⟨P, hP, hPk, hki, hPi, hPj⟩ := key h c l r hlr i j k hij hik hjk hpar hint' hdis'
      obtain ⟨P2, hP2, hP2m, hmi, -, -⟩ := key h c l r hlr i j m hij him hjm hpar hint' hdis'
      have hPP2 : P2 = P := by
        have : P2 ∈ ({P} : Set (ℝ × ℝ)) := by rw [← hP, hP2]; rfl
        exact this
      rw [hPP2] at hP2m
      have hkm' : h k = h m := by
        cases hh : h i <;> cases hk : h k <;> cases hm : h m <;> simp_all
      obtain ⟨P3, hP3, -, -, hP3k, hP3m⟩ :=
        key h c l r hlr k m i hkm (Ne.symm hik) (Ne.symm him) hkm' hint' hdis'
      have hPP3 : P = P3 := by
        have : P ∈ Seg (h k) (c k) (l k) (r k) ∩ Seg (h m) (c m) (l m) (r m) := ⟨hPk, hP2m⟩
        rw [hP3] at this
        exact this
      have hPij : P ∈ Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) := by
        rw [hP]; rfl
      have hall : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = m := by
        intro t
        simp only [ne_eq, Fin.ext_iff] at hij hik hjk him hjm hkm ⊢
        have := t.isLt; have := i.isLt; have := j.isLt; have := k.isLt; have := m.isLt
        omega
      refine ⟨P, fun t => ?_, fun q hq => ?_⟩
      · rw [hseg]
        rcases hall t with rfl | rfl | rfl | rfl
        · exact ⟨hPij.1, endpt _ _ hPi⟩
        · exact ⟨hPij.2, endpt _ _ hPj⟩
        · exact ⟨hPk, endpt _ _ (hPP3 ▸ hP3k)⟩
        · exact ⟨hP2m, endpt _ _ (hPP3 ▸ hP3m)⟩
      · have hq' : q ∈ Seg (h i) (c i) (l i) (r i) ∩ Seg (h j) (c j) (l j) (r j) := by
          have h1 := hq i; have h2 := hq j
          rw [hseg] at h1 h2
          exact ⟨h1, h2⟩
        rw [hP] at hq'
        exact hq'
    by_cases h01 : h 0 = h 1
    · exact quad 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h01
    by_cases h02 : h 0 = h 2
    · exact quad 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h02
    have h12 : h 1 = h 2 := by
      cases h0 : h 0 <;> cases h1 : h 1 <;> cases h2 : h 2 <;> simp_all
    exact quad 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h12
