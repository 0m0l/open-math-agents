import OMAStatements.S_mo_231303

/- Credit: @bigdegenenergy.
The common-exponent case only needs an ample bundle at exponent zero.
It gives the same exponent for both questions, with the original atlas
on the divisor and constant local lifts of the anticanonical section. -/

namespace OMA.R_mo_231303_R1

open OMA.S_mo_231303
open scoped Topology

def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [Nonempty X]
    (A : Atlas n X), IsAtlas A → (∃ L : Transition X, Ample A L) →
    (∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    ∃ m : ℕ, 0 < m ∧ SectionOf A (Anti A m) (fun _ _ => 1) ∧
      ∃ (L : Transition X) (h : X → X → ℂ),
        Ample A L ∧ SectionOf A L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn A m h

def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] (A : Atlas n X), IsAtlas A → NefAnticanonical A →
    (¬ ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      Anti A e i j x = 1) →
    (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
    (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
      IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
      SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h)

lemma commonExponentCase : H1 := by
  intro n X _ _ A _ hample he
  obtain ⟨m, hm, htrans⟩ := he
  refine ⟨m, hm, ⟨?_, ?_⟩, ?_⟩
  · intro i x hx
    exact differentiableAt_const (1 : ℂ)
  · intro i j x hi hj
    simp [htrans i j x hi hj]
  · obtain ⟨L, hLine, k, d, s, _, hs, hsep, hbase⟩ := hample
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨j, hj, _⟩ := hbase x
    refine ⟨fun a b p => L a b p ^ k, s j, ?_, hs j, ⟨x, hj⟩, ?_⟩
    · refine ⟨⟨?_, ?_⟩, 1, d, s, Nat.zero_lt_one, ?_, hsep, hbase⟩
      · intro a b p ha hb
        obtain ⟨hn, hd⟩ := hLine.1 a b p ha hb
        exact ⟨pow_ne_zero _ hn, hd.pow k⟩
      · intro a b c p ha hb hc
        change L a c p ^ k = L b c p ^ k * L a b p ^ k
        rw [hLine.2 a b c p ha hb hc, mul_pow]
      · simpa only [pow_one] using hs
    · refine ⟨fun _ _ => 1, ?_, ?_⟩
      · intro i p hp
        refine ⟨analyticAt_const, ?_⟩
        intro a _ ha
        simpa only [mul_one] using ha
      · intro a b p ha hb
        have hcont : ContinuousAt (A a).symm (A a p) :=
          (A a).continuousAt_symm ((A a).map_source ha)
        have hnear : ∀ᶠ y in 𝓝 (A a p),
            (A a).symm y ∈ (A a).source ∩ (A b).source := by
          apply hcont.eventually
          rw [(A a).left_inv ha]
          exact ((A a).open_source.inter (A b).open_source).mem_nhds ⟨ha, hb⟩
        refine ⟨fun _ => 0, analyticAt_const, hnear.mono ?_⟩
        intro y hy
        simp [htrans a b ((A a).symm y) hy.1 hy.2]

theorem main : H1 → H2 → type_of% @OMA.S_mo_231303.main := by
  intro h1 h2
  have both : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
      [ConnectedSpace X] [CompactSpace X] (A : Atlas n X),
      IsAtlas A → NefAnticanonical A →
      (∃ m : ℕ, 0 < m ∧ ∃ s, SectionOf A (Anti A m) s ∧ ∃ x, s x x ≠ 0) ∧
      (∃ m : ℕ, 0 < m ∧ ∃ (B : Atlas n X) (L : Transition X) (h : X → X → ℂ),
        IsAtlas B ∧ Compatible A B ∧ Compatible B A ∧ Ample B L ∧
        SectionOf B L h ∧ (∃ x, h x x ≠ 0) ∧ EffectiveOn B m h) := by
    intro n X _ _ _ _ A hA hnef
    by_cases he : ∃ e : ℕ, 0 < e ∧ ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
        Anti A e i j x = 1
    · have hample : ∃ L : Transition X, Ample A L := by
        obtain ⟨L, hL⟩ := hnef
        exact ⟨L, by simpa only [Anti, pow_zero, mul_one] using hL 0⟩
      obtain ⟨m, hm, hs, L, h, hL, hh, hnonzero, heff⟩ := h1 n X A hA hample he
      obtain ⟨x, hx⟩ := hnonzero
      exact ⟨⟨m, hm, fun _ _ => 1, hs, x, one_ne_zero⟩,
        ⟨m, hm, A, L, h, hA, hA.2, hA.2, hL, hh, ⟨x, hx⟩, heff⟩⟩
    · exact h2 n X A hA hnef he
  constructor
  · intro n X _ _ _ _ A hA hnef
    exact (both n X A hA hnef).1
  · intro n X _ _ _ _ A hA hnef
    exact (both n X A hA hnef).2

end OMA.R_mo_231303_R1
