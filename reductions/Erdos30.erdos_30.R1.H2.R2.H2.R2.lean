import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2
import Mathlib

/-!
# Disjoint witnesses for complementary differences

For a ruler of diameter D, fold the positive differences at each of the
periods D+1 through D+n. A double occupation at d uses two positive
differences d and P-d. Hitting every four-mark pair by deleting t marks costs
at most 2nt signed differences. A repeated lower or upper endpoint
accounts for at most four lengths per mark by uniqueness of pair sums.
Hence a single period with a small matching of witnesses suffices,
regardless of what happens elsewhere.

The remaining estimate compares two counts in a strip of
width n. It is only needed when every diagonal in that strip carries
many vertex-disjoint representations. No individual diagonal estimate
is required.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R2

open Finset Filter

/-- The finite transversal problem for representations by two differences.
For P greater than the diameter, a lower endpoint cannot equal the
other upper endpoint, so the displayed inequalities force four marks. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (P t : ℕ),
    (∃ B ⊆ A, A.card ≤ B.card + 4*t ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a < b → c < d → a ≠ c → b ≠ d → b-a + (d-c) ≠ P) ∨
    ∃ F : Finset (Finset ℕ), t < F.card ∧
      (∀ S ∈ F, S ⊆ A ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T

/-- Comparison of four-mark representations with pairs of missing lengths
in the case of large matchings throughout the strip. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset ℕ) (D : ℕ), A.card = n → IsSidon (A : Set ℕ) →
    (∀ a ∈ A, ∀ b ∈ A, b-a ≤ D) → (∃ a ∈ A, ∃ b ∈ A, b-a = D) →
    D < n^2 →
    let t := ⌊(n : ℝ)^δ⌋₊
    let I := Icc (D+1) (D+n)
    (∀ P ∈ I, ∃ F : Finset (Finset ℕ), t < F.card ∧
      (∀ S ∈ F, S ⊆ A ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) →
    let X := ((A ×ˢ A).filter fun z => z.1 < z.2).image fun z => z.2-z.1
    let R (P : ℕ) := ((A ×ˢ A).filter fun z => z.1 < z.2 ∧ ∃ c ∈ A, ∃ d ∈ A,
      c < d ∧ z.1 ≠ c ∧ z.2 ≠ d ∧ z.2-z.1 + (d-c) = P).image fun z => z.2-z.1
    (∑ P ∈ I, (R P).card) ≤
      (∑ P ∈ I, ((Ico 1 P).filter fun d => d ∉ X ∧ P-d ∉ X).card) + n^2*t

section Proof

private def lengths (A : Finset ℕ) :=
  ((A ×ˢ A).filter fun z => z.1 < z.2).image fun z => z.2-z.1

private lemma mem_lengths {A : Finset ℕ} {d : ℕ} :
    d ∈ lengths A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b-a = d := by
  simp only [lengths, mem_image, mem_filter, mem_product, Prod.exists]
  grind

private lemma mass {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) :
    A.card ^ 2 = A.card + 2 * (lengths A).card := by
  let L := (A ×ˢ A).filter fun p => p.1 < p.2
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.2-z.1) (L : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    simp only [L, mem_coe, mem_filter, mem_product] at hp hq
    obtain ⟨h, h'⟩ := Finset.IsSidon.eq_of_tsub hs hp.1.2 hp.1.1 hq.1.2 hq.1.1 hp.2 hq.2 he
    exact Prod.ext h' h
  have hc : (lengths A).card = L.card := card_image_of_injOn hi
  have hu : A ×ˢ A = A.diag ∪ (L ∪ L.image Prod.swap) := by
    ext ⟨a,b⟩
    simp only [L, mem_product, mem_union, mem_diag, mem_filter, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    simp
    rcases lt_trichotomy a b with h|h|h
    · simp [h, h.ne, h.not_gt]
    · subst b
      simp
    · simp [h, h.ne', h.not_gt, and_comm]
  have hd : Disjoint L (L.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2.not_gt (mem_filter.mp hz).2
  have he : Disjoint A.diag (L ∪ L.image Prod.swap) := by
    rw [disjoint_left]
    intro z hz h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2.ne (mem_diag.mp hz).2
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2.ne' (mem_diag.mp hz).2
  have hh := congrArg Finset.card hu
  rw [card_product, card_union_of_disjoint he, diag_card, card_union_of_disjoint hd,
    card_image_of_injective _ (show Function.Injective (@Prod.swap ℕ ℕ) from (Equiv.prodComm ℕ ℕ).injective)] at hh
  rw [sq, hc]
  omega

private lemma fold_count {A : Finset ℕ} {P : ℕ}
    (hs : IsSidon (A : Set ℕ)) (hd : ∀ a ∈ A, ∀ b ∈ A, b-a < P) :
    A.card^2 + ((Ico 1 P).filter fun d => d ∉ lengths A ∧ P-d ∉ lengths A).card =
    A.card + (P-1) + ((Ico 1 P).filter fun d => d ∈ lengths A ∧ P-d ∈ lengths A).card := by
  let X := lengths A
  let Y := X.image fun d => P-d
  have hx : X ⊆ Ico 1 P := by
    intro d h
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_lengths.mp h
    exact mem_Ico.mpr ⟨by omega, hd a ha b hb⟩
  have hy : Y ⊆ Ico 1 P := by
    intro d h
    obtain ⟨x,hx',rfl⟩ := mem_image.mp h
    have := mem_Ico.mp (hx hx')
    exact mem_Ico.mpr (by omega)
  have cy : Y.card = X.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have := mem_Ico.mp (hx ha)
    have := mem_Ico.mp (hx hb)
    dsimp at he
    omega
  have iffY (d : ℕ) (hd' : d ∈ Ico 1 P) : d ∈ Y ↔ P-d ∈ X := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rwa [Nat.sub_sub_self (mem_Ico.mp (hx ha)).2.le]
    · intro h
      exact mem_image.mpr ⟨_, h, Nat.sub_sub_self (mem_Ico.mp hd').2.le⟩
  have holes : ((Ico 1 P).filter fun d => d ∉ X ∧ P-d ∉ X) = Ico 1 P \ (X ∪ Y) := by
    ext d
    by_cases h : d ∈ Ico 1 P <;> simp [h, iffY d, not_or]
  have both : ((Ico 1 P).filter fun d => d ∈ X ∧ P-d ∈ X) = X ∩ Y := by
    ext d
    by_cases h : d ∈ Ico 1 P
    · simp [h, iffY d h]
    · simp [h, show d ∉ X from fun he => h (hx he)]
  have hu := card_sdiff_add_card_eq_card (union_subset hx hy)
  rw [Nat.card_Ico] at hu
  have hv := card_union_add_card_inter X Y
  rw [mass hs, holes, both]
  dsimp only [X] at *
  omega

private def proper (A : Finset ℕ) (P : ℕ) :=
  ((A ×ˢ A).filter fun z => z.1 < z.2 ∧ ∃ c ∈ A, ∃ d ∈ A,
    c < d ∧ z.1 ≠ c ∧ z.2 ≠ d ∧ z.2-z.1 + (d-c) = P).image fun z => z.2-z.1

private lemma two_choices {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (s : ℕ) :
    (A.filter fun y => ∃ z ∈ A, y+z = s).card ≤ 2 := by
  by_cases h : ∃ u ∈ A, ∃ v ∈ A, u+v = s
  · obtain ⟨u,hu,v,hv,he⟩ := h
    refine le_trans (card_le_card ?_) (card_le_two (a := u) (b := v))
    intro y hy
    obtain ⟨hy,z,hz,hz'⟩ := mem_filter.mp hy
    rcases hs y hy u hu z hz v hv (hz'.trans he.symm) with h|h
    · simp [h.1]
    · simp [h.1]
  · have e : (A.filter fun y => ∃ z ∈ A, y+z = s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun y hy => h ⟨y, mem_filter.mp hy⟩
    simp [e]

/-- A collision sharing a lower or upper endpoint fixes a pair sum
once that endpoint is chosen. Each of the two orientations costs at
most two lengths per mark. -/
private lemma repeated {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (P : ℕ) :
    ((Ico 1 P).filter fun d => d ∈ lengths A ∧ P-d ∈ lengths A).card ≤
      (proper A P).card + 4*A.card := by
  let L (x : ℕ) := (A.filter fun y => ∃ z ∈ A, y+z = P+2*x).image fun y => y-x
  let U (x : ℕ) := (A.filter fun y => ∃ z ∈ A, y+z = 2*x-P).image fun y => x-y
  let E := A.biUnion fun x => L x ∪ U x
  have e : E.card ≤ 4*A.card := by
    apply card_biUnion_le.trans
    rw [mul_comm]
    simpa only [smul_eq_mul] using sum_le_card_nsmul A (fun x => (L x ∪ U x).card) 4
      (fun x _ => (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans (two_choices hs (P+2*x)))
          (card_image_le.trans (two_choices hs (2*x-P)))))
  refine le_trans (card_le_card ?_) ((card_union_le (proper A P) E).trans (Nat.add_le_add_left e _))
  intro i hi
  obtain ⟨hi,h,h'⟩ := mem_filter.mp hi
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_lengths.mp h
  obtain ⟨c,hc,d,hd,hcd,he⟩ := mem_lengths.mp h'
  have := (mem_Ico.mp hi).2
  rw [mem_union]
  by_cases hac : a = c
  · right
    apply mem_biUnion.mpr
    refine ⟨a,ha,mem_union.mpr (Or.inl ?_)⟩
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,d,hd,by omega⟩,rfl⟩
  by_cases hbd : b = d
  · right
    apply mem_biUnion.mpr
    refine ⟨b,hb,mem_union.mpr (Or.inr ?_)⟩
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,c,hc,by omega⟩,rfl⟩
  left
  refine mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
    hab,c,hc,d,hd,hcd,hac,hbd,?_⟩,rfl⟩
  dsimp
  omega

private lemma transversal_bound {A B : Finset ℕ} {P n t : ℕ}
    (hn : A.card = n) (hs : IsSidon (A : Set ℕ))
    (hd : ∀ a ∈ A, ∀ b ∈ A, b-a < P) (hb : B ⊆ A)
    (hc : A.card ≤ B.card + 4*t)
    (hf : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a < b → c < d → a ≠ c → b ≠ d → b-a + (d-c) ≠ P) :
    n^2 ≤ 5*n + (P-1) + 8*n*t := by
  have hzero : proper B P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨a,b⟩,hab,_⟩ := mem_image.mp hx
    obtain ⟨hp,hlt,c,hc',d,hd',hcd,hac,hbd,he⟩ := mem_filter.mp hab
    exact hf a (mem_product.mp hp).1 b (mem_product.mp hp).2 c hc' d hd' hlt hcd hac hbd he
  have hsub : IsSidon (B : Set ℕ) :=
    fun a ha b hbb c hcc d hdd => hs a (hb ha) b (hb hbb) c (hb hcc) d (hb hdd)
  have h := fold_count hsub (fun a ha b hb' => hd a (hb ha) b (hb hb'))
  have rep := repeated hsub P
  rw [hzero, card_empty] at rep
  have hle : B.card ≤ n := hn ▸ card_le_card hb
  have ha := Nat.mul_le_mul_right (n+B.card) (show n ≤ B.card + 4*t by omega)
  have hh := Nat.mul_le_mul_left (4*t) (show n+B.card ≤ 2*n by omega)
  nlinarith only [ha, hh, hle, show B.card^2 ≤ 5*B.card + (P-1) by omega]

private lemma strip_bound (h₁ : H1) (n D t : ℕ) (hn : 0 < n)
    (A : Finset ℕ) (hc : A.card = n) (hs : IsSidon (A : Set ℕ))
    (hd : ∀ a ∈ A, ∀ b ∈ A, b-a ≤ D)
    (h₂ : (∀ P ∈ Icc (D+1) (D+n), ∃ F : Finset (Finset ℕ), t < F.card ∧
      (∀ S ∈ F, S ⊆ A ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
        a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) →
      (∑ P ∈ Icc (D+1) (D+n), (proper A P).card) ≤
      (∑ P ∈ Icc (D+1) (D+n), ((Ico 1 P).filter fun d =>
        d ∉ lengths A ∧ P-d ∉ lengths A).card) + n^2*t) :
    n^2 ≤ D + 6*n + 8*n*t := by
  let I := Icc (D+1) (D+n)
  have hI : I.card = n := by unfold I; rw [Nat.card_Icc]; omega
  have bound (P : ℕ) (hP : P ∈ I) : ∀ a ∈ A, ∀ b ∈ A, b-a < P := by
    intro a ha b hb
    exact lt_of_le_of_lt (hd a ha b hb) (mem_Icc.mp hP).1
  by_contra! bad
  have hav := h₂ (by
    intro P hP
    rcases h₁ A P t with ⟨B,hb,he,hf⟩|hm
    · have := transversal_bound hc hs (bound P hP) hb he hf
      have := (mem_Icc.mp hP).2
      omega
    · exact hm)
  let U (P : ℕ) := ((Ico 1 P).filter fun d => d ∉ lengths A ∧ P-d ∉ lengths A).card
  let V (P : ℕ) := (proper A P).card
  have avg : (∑ P ∈ I, V P) ≤ (∑ P ∈ I, (U P + n*t)) := by
    rw [sum_add_distrib, sum_const, hI, smul_eq_mul, ← mul_assoc, ← sq]
    exact hav
  have hne : I.Nonempty := card_pos.mp (by omega)
  apply (not_lt_of_ge avg)
  apply sum_lt_sum_of_nonempty hne
  intro P hP
  have he : n^2 + U P ≤ n + (P-1) + (V P + 4*n) := by
    have hh := fold_count hs (bound P hP)
    have hr := repeated hs P
    rw [hc] at hh hr
    exact hh.le.trans (Nat.add_le_add_left hr _)
  have := (mem_Icc.mp hP).2
  rw [mul_assoc] at bad
  omega

private lemma absorb {x δ : ℝ} (hx : 1 ≤ x) (h : 10 ≤ x^δ) :
    6*x + 8*x*⌊x^δ⌋₊ ≤ x^(1+(δ+δ)) := by
  have hx' : 0 < x := by linarith
  have hf := Nat.floor_le (show 0 ≤ x^δ by positivity)
  rw [Real.rpow_add hx', Real.rpow_one, Real.rpow_add hx']
  have hh : 6 + 8 * (⌊x^δ⌋₊ : ℝ) ≤ x^δ * x^δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x^δ by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh hx'.le]

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H2 := by
  intro h₁ h₂ ε hε hε'
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ < 1/4 := by unfold δ; linarith
  have ev : ∀ᶠ n : ℕ in atTop, 10 ≤ (n : ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((h₂ δ hδ hδ').and (ev.and (eventually_ge_atTop 1)))
  refine ⟨K, ?_⟩
  intro A hs hA
  obtain ⟨h, hlarge, hn⟩ := hK A.card hA
  have hne : A.Nonempty := card_pos.mp hn
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := min'_mem A hne
  have hb : b ∈ A := max'_mem A hne
  have hab : a ≤ b := min'_le A b hb
  have hd : ∀ u ∈ A, ∀ v ∈ A, v-u ≤ b-a :=
    fun u hu v hv => tsub_le_tsub (le_max' A v hv) (min'_le A u hu)
  refine ⟨a,ha,b,hb,?_⟩
  rw [← Nat.cast_sub hab]
  by_cases small : b-a < A.card^2
  · have he := strip_bound h₁ A.card (b-a) ⌊(A.card : ℝ)^δ⌋₊ hn A rfl hs hd
      (h A _ rfl hs hd ⟨a,ha,b,hb,rfl⟩ small)
    have hr := absorb (show (1 : ℝ) ≤ A.card by exact_mod_cast hn) hlarge
    rw [show δ+δ = ε by unfold δ; ring] at hr
    have he' := Nat.cast_le (α := ℝ) |>.mpr he
    push_cast only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at he'
    linarith
  · have hle : (A.card : ℝ)^2 ≤ ((b-a : ℕ) : ℝ) := by exact_mod_cast le_of_not_gt small
    exact (sub_le_self _ (by positivity)).trans hle

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R2
