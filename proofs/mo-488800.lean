import OMAStatements.S_mo_488800
import Mathlib

namespace OMA_H_O
open OMA.S_mo_488800

structure Y : Type where
  r : ℝ
  b : Bool

def Op (S : Set Y) : Prop := ∀ c : ℝ, (⟨c, false⟩ : Y) ∈ S → ∃ ε : ℝ, 0 < ε ∧
  ∀ d : ℝ, |d - c| < ε → (⟨d, false⟩ : Y) ∈ S ∧ (d ≠ 0 → (⟨d, true⟩ : Y) ∈ S)

instance instY : TopologicalSpace Y where
  IsOpen := Op
  isOpen_univ := fun c _ => ⟨1, one_pos, fun d _ => ⟨trivial, fun _ => trivial⟩⟩
  isOpen_inter := by
    intro s t hs ht c hc
    obtain ⟨e, he, h1⟩ := hs c hc.1
    obtain ⟨e', he', h2⟩ := ht c hc.2
    refine ⟨min e e', lt_min he he', fun d hd => ?_⟩
    have a1 := h1 d (lt_of_lt_of_le hd (min_le_left _ _))
    have a2 := h2 d (lt_of_lt_of_le hd (min_le_right _ _))
    exact ⟨⟨a1.1, a2.1⟩, fun h => ⟨a1.2 h, a2.2 h⟩⟩
  isOpen_sUnion := by
    intro S hS c hc
    obtain ⟨s, hs, hcs⟩ := hc
    obtain ⟨e, he, h1⟩ := hS s hs c hcs
    exact ⟨e, he, fun d hd => ⟨⟨s, hs, (h1 d hd).1⟩, fun h => ⟨s, hs, (h1 d hd).2 h⟩⟩⟩

lemma op_iff (S : Set Y) : IsOpen S ↔ Op S := Iff.rfl

def i (c : ℝ) : Y := ⟨c, false⟩

lemma ci : Continuous i := by
  refine ⟨fun s hs => ?_⟩
  rw [Metric.isOpen_iff]
  intro c hc
  obtain ⟨e, he, h⟩ := (op_iff s).1 hs c hc
  refine ⟨e, he, fun d hd => (h d ?_).1⟩
  rwa [Metric.mem_ball, Real.dist_eq] at hd

lemma opt (d : ℝ) : IsOpen ({⟨d, true⟩} : Set Y) := by
  rw [op_iff]
  intro c hc
  simp at hc

def N (c ε : ℝ) : Set Y := {p | |p.r - c| < ε ∧ (p.b = true → p.r ≠ 0)}

lemma opN (c ε : ℝ) : IsOpen (N c ε) := by
  rw [op_iff]
  intro x hx
  have hx1 : |x - c| < ε := hx.1
  refine ⟨ε - |x - c|, by linarith, fun d hd => ?_⟩
  have h : |d - c| < ε := by
    have := abs_sub_le d x c
    linarith
  exact ⟨⟨h, by simp⟩, fun h0 => ⟨h, fun _ => h0⟩⟩

lemma tw {Z : Type} [TopologicalSpace Z] [T1Space Z] {U : Set Y} (hU : IsOpen U) {g : Y → Z}
    (hg : ContinuousOn g U) (d : ℝ) (hd : d ≠ 0) (hm : (⟨d, false⟩ : Y) ∈ U) :
    g ⟨d, true⟩ = g ⟨d, false⟩ := by
  by_contra hne
  have ho : IsOpen (U ∩ g ⁻¹' {g ⟨d, true⟩}ᶜ) := hg.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨e, he, h⟩ := (op_iff _).1 ho d ⟨hm, fun h => hne h.symm⟩
  exact ((h d (by simpa using he)).2 hd).2 rfl

lemma nb {U : Set Y} (hU : IsOpen U) (c : ℝ) (hc : (⟨c, false⟩ : Y) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ N c ε ⊆ U := by
  obtain ⟨e, he, h⟩ := (op_iff _).1 hU c hc
  refine ⟨e, he, ?_⟩
  rintro ⟨d, b⟩ hp
  cases b
  · exact (h d hp.1).1
  · exact (h d hp.1).2 (hp.2 rfl)

lemma red {Z : Type} [TopologicalSpace Z] [T1Space Z] {U : Set Y} (hU : IsOpen U) {g : Y → Z}
    (hg : ContinuousOn g U) {c ε : ℝ} (hN : N c ε ⊆ U) (p : Y) (hp : p ∈ N c ε) :
    g p = g (i p.r) := by
  obtain ⟨d, b⟩ := p
  cases b
  · rfl
  · exact tw hU hg d (hp.2 rfl) (hN ⟨hp.1, by simp⟩)

lemma con {Z : Type} [TopologicalSpace Z] {U : Set Y} {g : Y → Z}
    (hg : ContinuousOn g U) {c ε : ℝ} (hN : N c ε ⊆ U) :
    ContinuousOn (fun d => g (i d)) (Metric.ball c ε) := by
  refine hg.comp ci.continuousOn (fun d hd => hN ⟨?_, by simp [i]⟩)
  rwa [Metric.mem_ball, Real.dist_eq] at hd

lemma bp (c ε : ℝ) : IsPreconnected (Metric.ball c ε) := (convex_ball c ε).isPreconnected

lemma mb {c ε : ℝ} {p : Y} (hp : p ∈ N c ε) : p.r ∈ Metric.ball c ε := by
  rw [Metric.mem_ball, Real.dist_eq]; exact hp.1

lemma w : WLLPO Y := by
  intro U hU a ha h1 _ p hp
  have key : (∀ n, a (2*n) p = false) ∨ (∀ n, a (2*n+1) p = false) := by
    by_contra h
    push Not at h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
    have := h1 p hp (2*m) (2*n+1) (by simpa using hm) (by simpa using hn)
    omega
  obtain ⟨c, b⟩ := p
  cases b
  · obtain ⟨e, he, hN⟩ := nb hU c hp
    have hc : (⟨c, false⟩ : Y) ∈ N c e := ⟨by simpa using he, by simp⟩
    have hk : ∀ n, ∀ y ∈ N c e, a n y = a n ⟨c, false⟩ := by
      intro n y hy
      rw [red hU (ha n) hN y hy]
      exact (bp c e).constant (con (ha n) hN) (mb hy) (mb hc)
    refine ⟨N c e, opN c e, hc, hN, ?_⟩
    rcases key with k | k
    · left; intro y hy n; rw [hk _ y hy]; exact k n
    · right; intro y hy n; rw [hk _ y hy]; exact k n
  · refine ⟨{⟨c, true⟩}, opt c, rfl, by simpa using hp, ?_⟩
    rcases key with k | k
    · left; intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact k
    · right; intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact k

lemma aa : A Y := by
  intro U hU g hg hq p hp
  obtain ⟨c, b⟩ := p
  cases b
  · obtain ⟨e, he, hN⟩ := nb hU c hp
    have hc : (⟨c, false⟩ : Y) ∈ N c e := ⟨by simpa using he, by simp⟩
    refine ⟨N c e, opN c e, hc, hN, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨⟨y, hy, hy0⟩, ⟨z, hz, hz0⟩⟩ := h
    rw [red hU hg hN y hy] at hy0
    rw [red hU hg hN z hz] at hz0
    have im := (bp c e).intermediate_value (mb hz) (mb hy) (con hg hN)
    have rat : ∀ q : ℚ, ∀ d ∈ Metric.ball c e, g (i d) = q → d = 0 := by
      intro q d hd hgd
      by_contra hd0
      rw [Metric.mem_ball, Real.dist_eq] at hd
      have hm : (⟨d, true⟩ : Y) ∈ N c e := ⟨hd, fun _ => hd0⟩
      refine hq q {⟨d, true⟩} (opt d) (by simpa using hN hm) ⟨_, rfl⟩ ?_
      intro x hx
      rw [Set.mem_singleton_iff.1 hx, red hU hg hN _ hm]
      exact hgd
    obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn hz0
    obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn hy0
    obtain ⟨d1, m1, e1⟩ := im ⟨h1.le, by linarith⟩
    obtain ⟨d2, m2, e2⟩ := im ⟨by linarith, h2'.le⟩
    have z1 := rat q1 d1 m1 e1
    have z2 := rat q2 d2 m2 e2
    subst z1
    subst z2
    simp only at e1 e2
    linarith
  · refine ⟨{⟨c, true⟩}, opt c, rfl, by simpa using hp, ?_⟩
    rcases le_total (g ⟨c, true⟩) 0 with k | k
    · left; intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact k
    · right; intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact k

noncomputable def F (p : Y) : ℝ := if p.b = true ∧ p.r = 0 then 1 else p.r

lemma cF : Continuous F := by
  refine ⟨fun s hs => ?_⟩
  rw [op_iff]
  intro c hc
  have hc' : c ∈ s := by simpa [F] using hc
  obtain ⟨e, he, h⟩ := Metric.isOpen_iff.1 hs c hc'
  refine ⟨e, he, fun d hd => ?_⟩
  have hd' : d ∈ s := h (by rwa [Metric.mem_ball, Real.dist_eq])
  exact ⟨by simpa [F] using hd', fun h0 => by simpa [F, h0] using hd'⟩

lemma nB : ¬ B Y := by
  intro h
  obtain ⟨V, hV, h0, -, hh⟩ := h Set.univ isOpen_univ F cF.continuousOn (by
    rintro V hV - ⟨⟨d, b⟩, hp⟩ hall
    cases b
    · have hd : d = 0 := by simpa [F] using hall _ hp
      subst hd
      obtain ⟨e, he, h⟩ := (op_iff _).1 hV 0 hp
      have h2 : e / 2 ≠ 0 := by positivity
      have := hall _ ((h (e/2) (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)).2 h2)
      simp [F, he.ne'] at this
    · have := hall _ hp
      by_cases hd : d = 0 <;> simp [F, hd] at this) ⟨0, false⟩ trivial
  obtain ⟨e, he, h⟩ := (op_iff _).1 hV 0 h0
  have p1 := (h (e/2) (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)).1
  have p2 := (h (-(e/2)) (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)).1
  rcases hh with k | k
  · have := k _ p1
    simp [F] at this
    linarith
  · have := k _ p2
    simp [F] at this
    linarith

end OMA_H_O

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488800.main) := by
  intro h
  exact OMA_H_O.nB (h OMA_H_O.Y OMA_H_O.w OMA_H_O.aa)
