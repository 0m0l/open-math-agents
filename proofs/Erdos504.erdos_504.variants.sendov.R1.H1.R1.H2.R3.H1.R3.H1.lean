import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R3
import Mathlib

-- Step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R3.H1
-- Credit: @jangsa

/-
The weighted Sendov bound in the presence of a saturated center.

A spare-line count leaves three shapes. For at most two rays use
the one-ray bound twice. For three rays pair the unoccupied parts
of the two even gaps. For four consecutive directions expand all
other centers to full size. A neighboring point gets its tag t
from the direction in which the center sees it.

The main new observation is SendovFour.Chart.oneBit. In the hard
case the two exceptional sets A and B force every neighbor to
use just one sign on labels 1,2,3 of edges among the neighbors.
The proof uses the apex triangles and betweenness within the
neighbor chart. The edge to the apex itself is excluded here.

See S. Hiseman, Sections 4 and 5, for the substitution principle
and the narrow-center result that motivate the counting argument.
https://github.com/SeanHiseman/erdos504-sendov-substitution
-/


/- ## Shapes of a star with n − 3 spare classes -/

namespace SendovShape

open Sendov504

private def offset (k c a : ℕ) := (a+k-c)%k

private lemma offset_lt {k : ℕ} (hk : 0 < k) (c a : ℕ) : offset k c a < k :=
  Nat.mod_lt _ hk

private lemma offset_diff {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    offset k (offset k c a) (offset k c b) = offset k a b := by
  have hk : 0 < k := by omega
  unfold offset
  rw [circleResidue (Nat.mod_lt (a+k-c) hk) (Nat.mod_lt (b+k-c) hk), circleResidue ha hb]
  rw [circleResidue hc ha, circleResidue hc hb]
  split_ifs <;> omega

private lemma offset_inj {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k)
    (h : offset k c a = offset k c b) : a = b := by
  unfold offset at h
  rw [circleResidue hc ha, circleResidue hc hb] at h
  split_ifs at h <;> omega

private lemma offset_half {K a c : ℕ} (ha : a < 2*K) (hc : c < 2*K) :
    offset (2*K) c a % K = offset K (c%K) (a%K) := by
  have hk : 0 < K := by omega
  rw [halfResidue (offset_lt (by omega : 0 < 2*K) c a)]
  unfold offset
  rw [circleResidue hc ha, circleResidue (Nat.mod_lt c hk) (Nat.mod_lt a hk),
    halfResidue ha, halfResidue hc]
  split_ifs <;> omega

private lemma offset_move {K a c s : ℕ} (ha : a < 2*K) (hc : c < 2*K)
    (hs : s ≤ 2) (hk : 9 ≤ K)
    (h : offset (2*K) c a + s ≤ 3 ∨ 2*K ≤ offset (2*K) c a + s) :
    offset (2*K) (offset (2*K) s c) a ≤ 3 := by
  have hs' : s < 2*K := by omega
  unfold offset at h ⊢
  rw [circleResidue (Nat.mod_lt (c+2*K-s) (by omega : 0 < 2*K)) ha]
  rw [circleResidue hs' hc]
  rw [circleResidue hc ha] at h
  split_ifs at h ⊢ <;> omega

/-- Three or more rays must contain an adjacent pair. -/
private lemma adjacentPair {n K : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (S R : Finset ℕ) (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    (hr : ∀ a ∈ R, a < 2*K)
    (hang : ∀ a ∈ R, ∀ b ∈ R, a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K))
    (hav : ∀ a ∈ R, ∀ i ∈ S, 2 ≤ min ((i+K-a%K)%K) ((a%K+K-i)%K))
    (heq : S.card = n-3) (hray : 2 < R.card) :
    ∃ c ∈ R, ∃ b ∈ R, offset (2*K) c b = 1 := by
  have hk : 0 < K := by omega
  by_contra! hbad
  have far (a : ℕ) (ha : a ∈ R) (b : ℕ) (hb : b ∈ R) (hne : a ≠ b) :
      2 ≤ min ((a%K+K-b%K)%K) ((b%K+K-a%K)%K) := by
    by_contra hneg
    have ne := nearRays (hr a ha) (hr b hb) (hang a ha b hb) hneg
    have h₁ := hbad _ ha _ hb
    have h₂ := hbad _ hb _ ha
    have ha' := hr a ha
    have hb' := hr b hb
    unfold offset at h₁ h₂
    rw [circleResidue ha' hb'] at h₁
    rw [circleResidue hb' ha'] at h₂
    split_ifs at h₁ h₂ <;> omega
  let D := R.image (fun a => a%K)
  have hdc : D.card = R.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb e
    change a%K = b%K at e
    rw [halfResidue (hr a ha), halfResidue (hr b hb)] at e
    have := hang a ha b hb
    split_ifs at e <;> omega
  have hd : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi'
    have hh := hav a ha _ hi
    rw [show a%K+K-a%K = K by omega, Nat.mod_self, min_self] at hh
    omega
  have hcard : (S ∪ D).card ≤ n-1 := by
    apply indepCard (by omega : 4 ≤ n) hK
    · intro i hi
      rcases Finset.mem_union.mp hi with h₁ | h₂
      · exact hs _ h₁
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₂
        exact Nat.mod_lt a hk
    · intro i hi j hj hne
      rcases Finset.mem_union.mp hi with hiS | hiD
      · rcases Finset.mem_union.mp hj with hjS | hjD
        · exact h _ hiS _ hjS hne
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjD
          exact hav _ ha _ hiS
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiD
        rcases Finset.mem_union.mp hj with hjS | hjD
        · rw [min_comm]
          exact hav _ ha _ hjS
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hjD
          exact far _ ha _ hb (fun e => hne (congrArg (fun z => z%K) e))
  rw [Finset.card_union_of_disjoint hd, hdc] at hcard
  omega

/-- The spare classes and their successors occupy the whole interval
[3,K) except for precisely two places. A ray on an interior line D
forces these places to be D and D+1. -/
private lemma packed {n K : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, 3 ≤ i ∧ i ≤ K-2)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i+2 ≤ j ∨ j+2 ≤ i)
    (heq : S.card = n-3) (D : ℕ) (hlo : 3 ≤ D) (hhi : D ≤ K-2)
    (hd : ∀ i ∈ S, i+2 ≤ D ∨ D+2 ≤ i) :
    D%2 = 1 ∧ ∀ a < K, (∀ i ∈ S, i+2 ≤ a ∨ a+2 ≤ i) →
      a ≤ 1 ∨ a = D ∨ (a = 2 ∧ D = 3) ∨ (a = K-1 ∧ D = K-2) := by
  let T := S ∪ S.image Nat.succ
  have hmem (j : ℕ) : j ∈ T ↔ j ∈ S ∨ ∃ i ∈ S, i+1 = j := by
    simp only [T, Finset.mem_union, Finset.mem_image, Nat.succ_eq_add_one]
  have hdis : Disjoint S (S.image Nat.succ) := by
    rw [Finset.disjoint_left]
    intro j hj hh
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
    have := h i hi _ hj (by omega)
    omega
  have hcard : T.card = S.card + S.card := by
    unfold T
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ Nat.succ_injective]
  have hmiss (a : ℕ) (ha : ∀ i ∈ S, i+2 ≤ a ∨ a+2 ≤ i) :
      a ∉ T ∧ a+1 ∉ T := by
    constructor <;> intro hm <;> rcases (hmem _).mp hm with hm' | ⟨i, hi, _⟩
    · have := ha _ hm'
      omega
    · have := ha _ hi
      omega
    · have := ha _ hm'
      omega
    · have := ha _ hi
      omega
  obtain ⟨hd0, hd1⟩ := hmiss D hd
  have hcov : insert D (insert (D+1) T) = Finset.Ico 3 K := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_Ico]
      simp only [Finset.mem_insert, hmem] at hj
      rcases hj with rfl | rfl | hjS | ⟨i, hi, rfl⟩
      · omega
      · omega
      · have := hs _ hjS
        omega
      · have := hs _ hi
        omega
    · rw [Finset.card_insert_of_notMem (by simp [hd0]), Finset.card_insert_of_notMem hd1,
        hcard, Nat.card_Ico]
      omega
  have holes (x : ℕ) (hx : 3 ≤ x) (hx' : x < K) (hm : x ∉ T) :
      x = D ∨ x = D+1 := by
    have hh : x ∈ Finset.Ico 3 K := Finset.mem_Ico.mpr ⟨hx, hx'⟩
    rw [← hcov] at hh
    simpa only [Finset.mem_insert, hm, or_false] using hh
  have hodd (j : ℕ) (hj : 2*j+3 < D) : 2*j+3 ∈ S := by
    have hm : 2*j+3 ∈ T := by
      by_contra hno
      have := holes _ (by omega) (by omega) hno
      omega
    induction j with
    | zero =>
      rcases (hmem _).mp hm with h₃ | ⟨i, hi, he⟩
      · exact h₃
      · have := hs _ hi
        omega
    | succ j ih =>
      have prev : 2*j+3 ∈ S := ih (by omega) (by
        by_contra hno
        have := holes _ (by omega) (by omega) hno
        omega)
      rcases (hmem _).mp hm with hjS | ⟨i, hi, he⟩
      · exact hjS
      · have := h _ prev _ hi (by omega)
        omega
  constructor
  · by_contra hpar
    have := hd _ (hodd (D/2-2) (by omega))
    omega
  · intro a ha hgap
    obtain ⟨h₁, h₂⟩ := hmiss a hgap
    by_cases hlow : a ≤ 1
    · exact Or.inl hlow
    by_cases htwo : a = 2
    · have := holes (a+1) (by omega) (by omega) h₂
      omega
    have := holes a (by omega) ha h₁
    by_cases hlast : a = K-1
    · omega
    have := holes (a+1) (by omega) (by omega) h₂
    omega

private lemma normalized {n K : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (S R : Finset ℕ) (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min (offset K j i) (offset K i j))
    (hr : ∀ a ∈ R, a < 2*K)
    (hang : ∀ a ∈ R, ∀ b ∈ R, offset (2*K) a b + 2 ≤ K ∨ K+2 ≤ offset (2*K) a b)
    (hav : ∀ a ∈ R, ∀ i ∈ S, 2 ≤ min (offset K (a%K) i) (offset K i (a%K)))
    (heq : S.card = n-3) (h0 : 0 ∈ R) (h1 : 1 ∈ R) :
    (∃ s ≤ 2, ∀ a ∈ R, a+s ≤ 3 ∨ 2*K ≤ a+s) ∨
    ∃ D : ℕ, 3 ≤ D ∧ D ≤ K-2 ∧ D%2 = 1 ∧ ∃ t : ℕ, (t = D ∨ t = K+D) ∧
      ∀ a ∈ R, a ≤ 1 ∨ a = t := by
  have hk : 0 < K := by omega
  have ha0 (a : ℕ) (ha : a ∈ R) : a+2 ≤ K ∨ K+3 ≤ a := by
    have h₀ := hang 0 h0 a ha
    have h₁ := hang 1 h1 a ha
    unfold offset at h₀ h₁
    rw [circleResidue (by omega : 0 < 2*K) (hr _ ha)] at h₀
    rw [circleResidue (by omega : 1 < 2*K) (hr _ ha)] at h₁
    split_ifs at h₀ h₁ <;> omega
  have bounds (i : ℕ) (hi : i ∈ S) : 3 ≤ i ∧ i ≤ K-2 := by
    have h₀ := hav 0 h0 i hi
    have h₁ := hav 1 h1 i hi
    unfold offset at h₀ h₁
    have hi' := hs _ hi
    rw [Nat.zero_mod, circleResidue hk hi', circleResidue hi' hk, le_min_iff] at h₀
    rw [Nat.mod_eq_of_lt (by omega : 1 < K), circleResidue (by omega : 1 < K) hi',
      circleResidue hi' (by omega : 1 < K), le_min_iff] at h₁
    split_ifs at h₀ h₁ <;> omega
  have sep (i j : ℕ) (hi : i < K) (hj : j < K)
      (hfar : 2 ≤ min (offset K j i) (offset K i j)) : i+2 ≤ j ∨ j+2 ≤ i := by
    unfold offset at hfar
    rw [circleResidue hj hi, circleResidue hi hj, le_min_iff] at hfar
    split_ifs at hfar <;> omega
  have sa (a : ℕ) (ha : a ∈ R) (i : ℕ) (hi : i ∈ S) :
      i+2 ≤ a%K ∨ a%K+2 ≤ i :=
    sep _ _ (hs _ hi) (Nat.mod_lt _ hk) (hav _ ha _ hi)
  by_cases hint : ∃ b ∈ R, 3 ≤ b%K ∧ b%K ≤ K-2
  · obtain ⟨b, hb, hlo, hhi⟩ := hint
    obtain ⟨hodd, hcases⟩ := packed hn hK S bounds
      (fun i hi j hj hne => sep i j (hs _ hi) (hs _ hj) (h i hi j hj hne))
      heq (b%K) hlo hhi (sa b hb)
    by_cases hthree : ∀ a ∈ R, a ≤ 1 ∨ a = b
    · have := lineCases (hr b hb)
      exact Or.inr ⟨b%K, hlo, hhi, hodd, b, by omega, hthree⟩
    have choices (a : ℕ) (ha : a ∈ R) :
        a ≤ 1 ∨ a = b ∨ (a = 2 ∧ b = 3) ∨ (a = 2*K-1 ∧ b = 2*K-2) := by
      have ht := hang a ha b hb
      unfold offset at ht
      rw [circleResidue (hr a ha) (hr b hb)] at ht
      have hcase := hcases (a%K) (Nat.mod_lt _ hk) (sa a ha)
      have ha' := lineCases (hr a ha)
      have hb' := lineCases (hr b hb)
      have hl := ha0 _ ha
      split at ht <;> omega
    push Not at hthree
    obtain ⟨a, ha, hlow, hne⟩ := hthree
    have := choices _ ha
    have hb' : b = 3 ∨ b = 2*K-2 := by omega
    rcases hb' with hb' | hb'
    · refine Or.inl ⟨0, by omega, ?_⟩
      intro i hi
      have := choices _ hi
      omega
    · refine Or.inl ⟨2, by omega, ?_⟩
      intro i hi
      have := choices _ hi
      omega
  · push Not at hint
    refine Or.inl ⟨1, by omega, ?_⟩
    intro a ha
    have hlow := ha0 _ ha
    have hl := lineCases (hr a ha)
    have hbound := Nat.mod_lt a hk
    have := hint a ha
    by_cases hlt : 3 ≤ a%K
    · have := hint a ha hlt
      omega
    · omega

private lemma rotateAngle {K a b c : ℕ} (ha : a < 2*K) (hb : b < 2*K) (hc : c < 2*K)
    (hang : a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K)) :
    offset (2*K) (offset (2*K) c a) (offset (2*K) c b) + 2 ≤ K ∨
      K+2 ≤ offset (2*K) (offset (2*K) c a) (offset (2*K) c b) := by
  rw [offset_diff ha hb hc]
  unfold offset
  rw [circleResidue ha hb]
  split <;> omega

/-- A star of weight 2^(n−3) either has at most two rays, is in a
four-tick window, or consists of a consecutive pair and an isolated
ray whose unsigned offset is odd. -/
lemma starShape {n K N : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
    (v : Fin N) (hv : v ∈ P) (hsat : (S v).card = n-3)
    (_hsize : ((P.erase v).image (d v)).card ≤ 4) :
    ((P.erase v).image (d v)).card ≤ 2 ∨
    (∃ c < 2*K, ∀ y ∈ P.erase v, (d v y+2*K-c)%(2*K) ≤ 3) ∨
    ∃ c < 2*K, ∃ D : ℕ, 3 ≤ D ∧ D ≤ K-2 ∧ D%2 = 1 ∧
      ∃ t : ℕ, (t = D ∨ t = K+D) ∧ ∀ y ∈ P.erase v,
        (d v y+2*K-c)%(2*K) ≤ 1 ∨ (d v y+2*K-c)%(2*K) = t := by
  let R := (P.erase v).image (d v)
  have hk : 0 < K := by omega
  have hk' : 0 < 2*K := by omega
  have hr (a : ℕ) (ha : a ∈ R) : a < 2*K := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hd v hv x (Finset.mem_erase.mp hx).2
  have ha (a : ℕ) (ha : a ∈ R) (b : ℕ) (hb : b ∈ R) :
      a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxv, hxP⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyv, hyP⟩ := Finset.mem_erase.mp hy
    exact hang v hv x hxP y hyP hxv hyv
  have hav (a : ℕ) (ha : a ∈ R) (i : ℕ) (hi : i ∈ S v) :
      2 ≤ min ((i+K-a%K)%K) ((a%K+K-i)%K) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hxv, hxP⟩ := Finset.mem_erase.mp hx
    exact (hS v hv i hi).2.1 x hxP hxv
  have hs (i : ℕ) (hi : i ∈ S v) := (hS v hv i hi).1
  by_cases hsmall : R.card ≤ 2
  · exact Or.inl hsmall
  obtain ⟨c, hc, b, hb, hcb⟩ := adjacentPair hn hK (S v) R hs
    (fun i hi => (hS v hv i hi).2.2) hr ha hav hsat (by omega)
  have hc' := hr c hc
  have hm := Nat.mod_lt c hk
  let T := (S v).image (offset K (c%K))
  let A := R.image (offset (2*K) c)
  have hc0 : 0 ∈ A := by
    apply Finset.mem_image.mpr
    refine ⟨c, hc, ?_⟩
    unfold offset
    rw [show c+2*K-c = 2*K by omega, Nat.mod_self]
  have hc1 : 1 ∈ A := Finset.mem_image.mpr ⟨b, hb, hcb⟩
  have heq : T.card = n-3 := by
    rw [← hsat]
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    exact offset_inj (hs _ hi) (hs _ hj) hm e
  have hts (i : ℕ) (hi : i ∈ T) : i < K := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact offset_lt hk _ _
  have hta (a : ℕ) (ha : a ∈ A) : a < 2*K := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact offset_lt hk' _ _
  have htt (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hne : i ≠ j) :
      2 ≤ min (offset K j i) (offset K i j) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    rw [offset_diff (hs y hy) (hs x hx) hm, offset_diff (hs x hx) (hs y hy) hm]
    exact (hS v hv x hx).2.2 y hy (fun e => hne (congrArg (offset K (c%K)) e))
  have haa (a : ℕ) (ha' : a ∈ A) (b : ℕ) (hb' : b ∈ A) :
      offset (2*K) a b + 2 ≤ K ∨ K+2 ≤ offset (2*K) a b := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
    exact rotateAngle (hr x hx) (hr y hy) hc' (ha x hx y hy)
  have hat (a : ℕ) (ha' : a ∈ A) (i : ℕ) (hi : i ∈ T) :
      2 ≤ min (offset K (a%K) i) (offset K i (a%K)) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [offset_half (hr x hx) hc', offset_diff (Nat.mod_lt x hk) (hs j hj) hm,
      offset_diff (hs j hj) (Nat.mod_lt x hk) hm]
    exact hav x hx j hj
  have hdv (y : Fin N) (hy : y ∈ P.erase v) : d v y ∈ R := Finset.mem_image_of_mem _ hy
  have hrot (y : Fin N) (hy : y ∈ P.erase v) : offset (2*K) c (d v y) ∈ A :=
    Finset.mem_image_of_mem _ (hdv y hy)
  rcases normalized hn hK T A hts htt hta haa hat heq hc0 hc1 with
    ⟨s, hs', hall⟩ | ⟨D, hlo, hhi, hodd, t, ht, hall⟩
  · refine Or.inr (Or.inl ⟨offset (2*K) s c, offset_lt hk' _ _, ?_⟩)
    intro y hy
    exact offset_move (hr _ (hdv y hy)) hc' hs' (by omega) (hall _ (hrot y hy))
  · exact Or.inr (Or.inr ⟨c, hc', D, hlo, hhi, hodd, t, ht,
      fun y hy => hall _ (hrot y hy)⟩)

end SendovShape


/-
Three rays at a saturated center in the discrete Sendov problem.
A is the family of occupied directed ticks, after expanding every
neighbor into a cube of spare signs. Only pair separation and local
angle exclusions are used here.
-/

namespace SendovThree

variable {X : Type} {K n D : ℕ}
  (A : X → ℕ → Prop)
  (sep : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
  (gap : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)

include sep gap in
lemma pack (S : Finset X) (m : ℕ) (R : ℕ → Prop) (b : ℕ → ℕ)
    (only : ∀ x ∈ S, ∀ y ∈ S, ∀ i < K, A x i → A y (i+K) → R i)
    (size : ∀ i < K, R i → b i < m)
    (dist : ∀ i < K, ∀ j < K, R i → R j → b i = b j → i ≤ j+1 ∧ j ≤ i+1) :
    S.card ≤ 2^m := by
  classical
  let f (x : S) (t : Fin m) := decide (∃ i < K, R i ∧ b i = t.val ∧ A x.val i)
  have different (x y : S) (i : ℕ) (hi : i < K)
      (h : A x.val i ∧ A y.val (i+K)) : f x ≠ f y := by
    have hr := only _ x.property _ y.property i hi h.1 h.2
    let t : Fin m := ⟨b i, size i hi hr⟩
    intro hf
    have he : f y t = true := by
      rw [← hf]
      exact decide_eq_true ⟨i, hi, hr, rfl, h.1⟩
    obtain ⟨j, hj, hjr, hb, hp⟩ := of_decide_eq_true he
    have := dist j hj i hi hjr hr hb
    have := gap y.val j i hj hi hp h.2
    omega
  have inj : Function.Injective f := by
    intro x y he
    by_contra hne
    obtain ⟨i, hi, h | h⟩ := sep x.val y.val (fun h => hne (Subtype.ext h))
    · exact different x y i hi h he
    · exact different y x i hi h he.symm
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective f inj

include sep gap in
theorem threeRayBound [Fintype X] (hn : 4 ≤ n) (hk : K = 2*n-1)
    (lo : 3 ≤ D) (hi : D ≤ K-2) (odd : D % 2 = 1)
    (wrap : ∀ x, A x K → ¬A x (K-1+K))
    (tags : ∀ x, A x K ∨ A x (1+K) ∨ A x (D+K)) :
    Fintype.card X ≤ 2^(n-1) := by
  classical
  let P (x : X) := A x 0 ∨ A x 1 ∨ (A x 2 ∧ A x (K-1+K))
  let S := Finset.univ.filter P
  let T := Finset.univ.filter (fun x => ¬P x ∧ A x 2)
  let U := Finset.univ.filter (fun x => ¬P x ∧ ¬A x 2)
  have info (x : X) (hx : x ∈ S) : ¬A x K ∧ ¬A x (1+K) ∧ A x (D+K) := by
    have hx' : P x := (Finset.mem_filter.mp hx).2
    have h0 : ¬A x K := by
      intro h
      have h' : A x (0+K) := by simpa using h
      rcases hx' with p | p | p
      · have := gap x 0 0 (by omega) (by omega) p h'
        omega
      · have := gap x 1 0 (by omega) (by omega) p h'
        omega
      · exact wrap x h p.2
    have h1 : ¬A x (1+K) := by
      intro h
      rcases hx' with p | p | p
      · have := gap x 0 1 (by omega) (by omega) p h
        omega
      · have := gap x 1 1 (by omega) (by omega) p h
        omega
      · have := gap x 2 1 (by omega) (by omega) p.1 h
        omega
    exact ⟨h0, h1, ((tags x).resolve_left h0).resolve_left h1⟩
  have boundS : S.card ≤ 2^(n-3) := by
    apply pack A sep gap S _ (fun i => 2 ≤ i ∧ (i+2 ≤ D ∨ D+2 ≤ i))
      (fun i => if i < D then (i-2)/2 else (i-5)/2)
    · intro x hx y hy i hlt hp hm
      have hn0 : i ≠ 0 := by
        rintro rfl
        exact (info y hy).1 (by simpa using hm)
      have hn1 : i ≠ 1 := by
        rintro rfl
        exact (info y hy).2.1 hm
      exact ⟨by omega, gap x i D hlt (by omega) hp (info x hx).2.2⟩
    · intro i hlt hr
      split_ifs <;> omega
    · intro i hi' j hj' hri hrj he
      split_ifs at he <;> omega
  have low (x : X) (hx : ¬P x) (i : ℕ) (hp : A x i) : 2 ≤ i := by
    have h0 : i ≠ 0 := fun h => hx (Or.inl (h ▸ hp))
    have h1 : i ≠ 1 := fun h => hx (Or.inr (Or.inl (h ▸ hp)))
    omega
  have boundT : T.card ≤ 2^(n-3) := by
    apply pack A sep gap T _ (fun i => 4 ≤ i ∧ i < K-1) (fun i => (i-4)/2)
    · intro x hx y hy i hlt hp hm
      obtain ⟨hy', hp'⟩ := (Finset.mem_filter.mp hy).2
      have hne : i ≠ K-1 := fun he => hy' (Or.inr (Or.inr ⟨hp', he ▸ hm⟩))
      have := low x (Finset.mem_filter.mp hx).2.1 i hp
      have := gap y 2 i (by omega) hlt hp' hm
      omega
    · intros
      omega
    · intros
      omega
  have boundU : U.card ≤ 2^(n-2) := by
    apply pack A sep gap U _ (fun i => 3 ≤ i) (fun i => (i-3)/2)
    · intro x hx y hy i hlt hp hm
      obtain ⟨hx', hn2⟩ := (Finset.mem_filter.mp hx).2
      have hne : i ≠ 2 := fun he => hn2 (he ▸ hp)
      have := low x hx' i hp
      omega
    · intros
      omega
    · intros
      omega
  have cover : Finset.univ = S ∪ T ∪ U := by
    ext x
    simp only [S, T, U, Finset.mem_univ, Finset.mem_union, Finset.mem_filter]
    tauto
  have card := Finset.card_union_le (S ∪ T) U
  rw [← cover, Finset.card_univ] at card
  have := Finset.card_union_le S T
  rw [show n-2 = n-3+1 by omega, pow_succ] at boundU
  rw [show n-1 = n-3+2 by omega, pow_add]
  omega

end SendovThree

namespace SendovThree

open Sendov504

set_option maxHeartbeats 800000 in
/-- Reverse the chart if the isolated ray is on the other sheet.
The close pair is exchanged and the isolated offset becomes K+1-D.
The rotation starts on the antipodal side to read the neighbors' rays. -/
lemma threeNormalize {n K c D t : ℕ} (hK : K = 2*n-1) (hc : c < 2*K)
    (hl : 3 ≤ D) (hu : D ≤ K-2) (ho : D%2 = 1) (ht : t = D ∨ t = K+D) :
    ∃ (f : ℕ → ℕ) (r E : ℕ), r < 2*K ∧ 3 ≤ E ∧ E ≤ K-2 ∧ E%2 = 1 ∧
      (∀ a < 2*K, f a < 2*K) ∧
      (∀ a < 2*K, ∀ b < 2*K, (f a = a ∧ f b = b) ∨ f a + a = f b + b) ∧
      (∀ a < 2*K, ∀ b < 2*K, (b+K=a ∨ a+K=b) →
        ((a+2*K-c)%(2*K) ≤ 1 ∨ (a+2*K-c)%(2*K) = t) →
        (f b+2*K-r)%(2*K) ≤ 1 ∨ (f b+2*K-r)%(2*K) = E) := by
  rcases ht with h | h <;> subst t
  · let r := if c < K then c+K else c-K
    have hr : r < 2*K := by dsimp [r]; split <;> omega
    refine ⟨fun a => a, r, D, hr, hl, hu, ho, fun _ h => h,
      fun _ _ _ _ => Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a ha b hb hrev h
    rw [circleResidue hc ha] at h
    rw [circleResidue hr hb]
    dsimp only [r]
    split_ifs at h ⊢ <;> omega
  · let r := if c+2 ≤ K then K-2-c else 3*K-2-c
    have hr : r < 2*K := by dsimp [r]; split <;> omega
    refine ⟨fun a => 2*K-1-a, r, K+1-D, hr, by omega, by omega, by omega,
      fun _ _ => by dsimp only; omega, fun _ _ _ _ => Or.inr (by dsimp only; omega), ?_⟩
    intro a ha b hb hrev h
    rw [circleResidue hc ha] at h
    rw [circleResidue hr (by omega : 2*K-1-b < 2*K)]
    dsimp only [r]
    split_ifs at h ⊢ <;> omega

/-- Weighted three-ray bound on the complement of the distinguished center. -/
lemma threeCenter {n K N : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hrev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
    (v : Fin N) (hv : v ∈ P) (c : ℕ) (hc : c < 2*K) (D : ℕ)
    (hl : 3 ≤ D) (hu : D ≤ K-2) (ho : D%2 = 1) (t : ℕ) (ht : t = D ∨ t = K+D)
    (hrt : ∀ y ∈ P.erase v, (d v y+2*K-c)%(2*K) ≤ 1 ∨ (d v y+2*K-c)%(2*K) = t) :
    (∑ x ∈ P.erase v, 2^(S x).card) ≤ 2^(n-1) := by
  obtain ⟨f, r, E, hr, hlo, hup, hodd, hf, hiso, htags⟩ := threeNormalize hK hc hl hu ho ht
  let Q := P.erase v
  let X := Σ x : Q, (↥(S x.val) → Bool)
  obtain ⟨B, hlim, hsep, ha, he⟩ := expand (by omega : 2 ≤ K) P Q
    (Finset.erase_subset _ _) d S hd hrev hang hS
  let C (x : X) (i : ℕ) := ∃ a, B x a ∧ f a = i
  have lim : ∀ x a, C x a → a < 2*K := by
    rintro x _ ⟨a, h, rfl⟩
    exact hf _ (hlim _ _ h)
  have sep : ∀ x y, x ≠ y → ∃ a b, C x a ∧ C y b ∧ (a+K=b ∨ b+K=a) := by
    intro x y hne
    obtain ⟨a, b, hxa, hyb, hab⟩ := hsep x y hne
    refine ⟨f a, f b, ⟨_, hxa, rfl⟩, ⟨_, hyb, rfl⟩, ?_⟩
    have := hiso _ (hlim _ _ hxa) _ (hlim _ _ hyb)
    omega
  have ang : ∀ x a b, C x a → C x b →
      a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K) := by
    rintro x _ _ ⟨a, hxa, rfl⟩ ⟨b, hxb, rfl⟩
    have := hiso _ (hlim _ _ hxa) _ (hlim _ _ hxb)
    have := ha _ _ _ hxa hxb
    omega
  obtain ⟨A, hs, hg, hw, _, htick⟩ := rotateCodes hr C lim sep ang
  have hcX : Fintype.card X = ∑ x ∈ Q, 2 ^ (S x).card := by
    dsimp [X]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Q.sum_attach (fun x => 2 ^ (S x).card)
  rw [← hcX]
  apply threeRayBound A hs hg (by omega) hK hlo hup hodd hw
  intro x
  obtain ⟨hxv, hxp⟩ := Finset.mem_erase.mp x.1.property
  have h := htags _ (hd v hv _ hxp) _ (hd _ hxp v hv)
    (hrev _ hv _ hxp (Ne.symm hxv)) (hrt _ x.1.property)
  have ht' := htick x (f (d x.1.val v)) ⟨_, he x v hv (Ne.symm hxv), rfl⟩ (by omega)
  rcases h with h | h
  · interval_cases (f (d x.1.val v) + 2*K - r) % (2*K)
    · exact Or.inl (by simpa only [zero_add] using ht')
    · exact Or.inr (Or.inl ht')
  · exact Or.inr (Or.inr (by rwa [h] at ht'))

end SendovThree

namespace SendovFour

structure Chart (X : Type) (K : ℕ) where
  t : X → ℕ
  E : X → X → ℕ → Prop
  tag : ∀ x, t x ≤ 3
  lim : ∀ {x y i}, E x y i → i < K
  ir : ∀ {x y i}, E x y i → x ≠ y
  total : ∀ {x y}, x ≠ y → (∃ i, E x y i) ∨ (∃ i, E y x i)
  uniq : ∀ {x y i j}, E x y i → E x y j → i = j
  apex : ∀ {x y i}, E x y i →
    (t x + 2 ≤ i ∨ i + 2 ≤ t x) ∧
    ((t x ≤ t y ∧ t y ≤ i) ∨ (i ≤ t y ∧ t y ≤ t x))
  trans : ∀ {x y z i j}, E x y i → E y z j →
    (i+2 ≤ j ∨ j+2 ≤ i) ∧
    ∃ k, E x z k ∧ ((i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i))
  outwrap : ∀ {x y z}, E x y 0 → E x z (K-1) → False
  inwrap : ∀ {x y z}, E x y 0 → E z y (K-1) → False
  tagwrap : ∀ {x y}, t y = 0 → E x y (K-1) → False

end SendovFour


namespace SendovFour
open Sendov504

variable {K c a b : ℕ}

def cutDir (K c a : ℕ) : ℕ := (a+2*K-c)%(2*K)

lemma cut_spec (hc : c < 2*K) (ha : a < 2*K) :
    cutDir K c a < 2*K ∧
    (cutDir K c a + c = a ∨ cutDir K c a + c = a+2*K) := by
  simp only [cutDir, circleResidue hc ha]
  split <;> omega

lemma cut_opp (hc : c < 2*K) (ha : a < 2*K) (hb : b < 2*K)
    (h : a+K = b ∨ b+K = a) :
    cutDir K c a + K = cutDir K c b ∨ cutDir K c b + K = cutDir K c a := by
  have := cut_spec hc ha
  have := cut_spec hc hb
  omega

lemma cut_turn (hc : c < 2*K) (ha : a < 2*K) (hb : b < 2*K) :
    (b+2*K-a)%(2*K) = (cutDir K c b + 2*K - cutDir K c a)%(2*K) := by
  have ha' := cut_spec hc ha
  have hb' := cut_spec hc hb
  rw [circleResidue ha hb, circleResidue ha'.1 hb'.1]
  split_ifs <;> omega

def AngleOK (K a b : ℕ) : Prop :=
  a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K)

lemma cut_angle (hc : c < 2*K) (ha : a < 2*K) (hb : b < 2*K)
    (h : AngleOK K a b) : AngleOK K (cutDir K c a) (cutDir K c b) := by
  have := cut_spec hc ha
  have := cut_spec hc hb
  unfold AngleOK at *
  omega

lemma cut_middle {d e : ℕ} (hc : c < 2*K)
    (ha : a < 2*K) (hb : b < 2*K) (hd : d < 2*K) (he : e < 2*K)
    (ho : d+K = e ∨ e+K = d)
    (h : let t (i j : ℕ) := (j+2*K-i)%(2*K)
         let u := t a b
         let v := t b d
         let w := t d a
         (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
         (K ≤ u ∧ u+2 ≤ 2*K ∧ K ≤ v ∧ v+2 ≤ 2*K ∧ K ≤ w ∧ w+2 ≤ 2*K))
    (h1 : cutDir K c a < K) (h2 : cutDir K c b < K) :
    cutDir K c e < K ∧
    ((cutDir K c a ≤ cutDir K c e ∧ cutDir K c e ≤ cutDir K c b) ∨
      (cutDir K c b ≤ cutDir K c e ∧ cutDir K c e ≤ cutDir K c a)) := by
  have h3 := (cut_spec hc hd).1
  have h4 := (cut_spec hc he).1
  have := cut_opp hc hd he ho
  dsimp only at h
  rw [cut_turn hc ha hb, cut_turn hc hb hd, cut_turn hc hd ha,
    circleResidue (cut_spec hc ha).1 (cut_spec hc hb).1,
    circleResidue (cut_spec hc hb).1 h3, circleResidue h3 (cut_spec hc ha).1] at h
  split_ifs at h <;> omega

/-- Lexicographic comparison. For a pair of words in a single cluster the
first differing spare line supplies the direction of its edge. -/
def FirstAt (f g : ℕ → ℕ) (i : ℕ) : Prop :=
  f i ≠ g i ∧ ∀ j < i, f j = g j

lemma firstAt_symm {f g : ℕ → ℕ} {i : ℕ} (h : FirstAt f g i) :
    FirstAt g f i := ⟨Ne.symm h.1, fun j hj => (h.2 j hj).symm⟩

lemma firstAt_unique {f g : ℕ → ℕ} {i j : ℕ} (h : FirstAt f g i) (h' : FirstAt f g j) :
    i = j := by
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (h.1 (h'.2 _ hi)).elim
  · exact hi
  · exact (h'.1 (h.2 _ hi)).elim

lemma firstAt_chain {f g h : ℕ → ℕ} {i j : ℕ}
    (h1 : FirstAt f g i) (h2 : FirstAt g h j) (hne : i ≠ j) :
    FirstAt f h i ∨ (FirstAt f h j ∧ f j = g j) := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · left
    exact ⟨fun e => h1.1 (e.trans (h2.2 _ hij).symm),
      fun t ht => (h1.2 t ht).trans (h2.2 t (ht.trans hij))⟩
  · right
    exact ⟨⟨fun e => h2.1 ((h1.2 _ hji).symm.trans e),
      fun t ht => (h1.2 t (ht.trans hji)).trans (h2.2 t ht)⟩, h1.2 _ hji⟩

variable {N : ℕ} {Q : Finset (Fin N)} {S : Fin N → Finset ℕ}

abbrev CubeOver (Q : Finset (Fin N)) (S : Fin N → Finset ℕ) :=
  Σ x : Q, (↥(S x.val) → Bool)

def spareDir (K : ℕ) (x : CubeOver Q S) (i : ℕ) : ℕ :=
  if h : i ∈ S x.1.val then if x.2 ⟨i,h⟩ then i else i+K else i

lemma spare_cases (K : ℕ) (x : CubeOver Q S) (i : ℕ) :
    spareDir K x i = i ∨ spareDir K x i = i+K := by
  unfold spareDir
  split_ifs <;> simp

lemma spare_first {x y : CubeOver Q S} (hk : 0 < K)
    (hne : x ≠ y) (he : x.1.val = y.1.val) :
    ∃ i, FirstAt (spareDir K x) (spareDir K y) i := by
  have ex : ∃ i, spareDir K x i ≠ spareDir K y i := by
    have hw : x.1 = y.1 := Subtype.ext he
    obtain ⟨u, f⟩ := x
    obtain ⟨v, g⟩ := y
    change u = v at hw
    subst v
    have hfg : f ≠ g := fun e => hne (by rw [e])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
    use i.val
    simp only [spareDir, dif_pos i.property]
    have diff (a b : Bool) (h : a ≠ b) :
        (if a then i.val else i.val + K) ≠ (if b then i.val else i.val + K) := by
      cases a <;> cases b <;> simp [hk.ne'] at h ⊢
    exact diff _ _ hi
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  intro i hi
  exact not_ne_iff.mp (Nat.find_min ex hi)

lemma spare_mem {x y : CubeOver Q S} {i : ℕ} (he : x.1.val = y.1.val)
    (h : FirstAt (spareDir K x) (spareDir K y) i) : i ∈ S x.1.val := by
  by_contra hi
  have hi' : i ∉ S y.1.val := he ▸ hi
  exact h.1 (by simp only [spareDir, dif_neg hi, dif_neg hi'])

lemma spare_opp {x y : CubeOver Q S} {i : ℕ} (hc : c < 2*K) (hi : i < K)
    (h : FirstAt (spareDir K x) (spareDir K y) i) :
    cutDir K c (spareDir K x i) + K = cutDir K c (spareDir K y i) ∨
    cutDir K c (spareDir K y i) + K = cutDir K c (spareDir K x i) := by
  have := spare_cases K x i
  have := spare_cases K y i
  have := h.1
  apply cut_opp hc <;> omega

/- Blow up every neighbor into its cube, retaining the direction to all
outside centers. Within the cube compare by first differing spare line. -/
set_option maxHeartbeats 1800000 in
lemma chart_cubes (hk : 4 ≤ K) (hc : c < 2*K) (P : Finset (Fin N))
    (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hrev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      AngleOK K (d x y) (d x z))
    (hbetween : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      cutDir K c (d x y) < K → cutDir K c (d y z) < K →
      cutDir K c (d x z) < K ∧
      ((cutDir K c (d x y) ≤ cutDir K c (d x z) ∧ cutDir K c (d x z) ≤ cutDir K c (d y z)) ∨
       (cutDir K c (d y z) ≤ cutDir K c (d x z) ∧ cutDir K c (d x z) ≤ cutDir K c (d x y))))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
    (v : Fin N) (hv : v ∈ P)
    (hrt : ∀ y ∈ P.erase v, cutDir K c (d v y) ≤ 3) :
    Nonempty (Chart (CubeOver (P.erase v) S) K) := by
  let X := CubeOver (P.erase v) S
  let p (x : X) := x.1.val
  let f (x : X) := spareDir K x
  let r := cutDir K c
  let t (x : X) := r (d v (p x))
  have mp (x : X) : p x ∈ P := (Finset.mem_erase.mp x.1.property).2
  have nv (x : X) : p x ≠ v := (Finset.mem_erase.mp x.1.property).1
  have tag (x : X) : t x ≤ 3 := hrt (p x) x.1.property
  have small (x : X) (i : ℕ) (hi : i ∈ S (p x)) : i < K := (hS _ (mp x) _ hi).1
  have bound (x : X) (i : ℕ) (hi : i ∈ S (p x)) : f x i < 2*K := by
    have := small x i hi
    have hi' : f x i = i ∨ f x i = i + K := spare_cases _ _ _
    omega
  let A (x : X) (a : ℕ) :=
    (∃ y ∈ P, y ≠ p x ∧ a = r (d (p x) y)) ∨
    ∃ i ∈ S (p x), a = r (f x i)
  have cross (x : X) (i : ℕ) (hi : i ∈ S (p x))
      (y : Fin N) (hy : y ∈ P) (hne : y ≠ p x) :
      AngleOK K (r (f x i)) (r (d (p x) y)) :=
    cut_angle hc (bound x i hi) (hd _ (mp x) _ hy)
      (spareAngle (small x i hi) (Nat.mod_lt _ (by omega)) (spare_cases K x i)
        (lineCases (hd _ (mp x) _ hy)) ((hS _ (mp x) _ hi).2.1 _ hy hne))
  have angle (x : X) (a b : ℕ) (ha : A x a) (hb : A x b) : AngleOK K a b := by
    rcases ha with ⟨y, hy, hne, rfl⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hb with ⟨z, hz, hne', rfl⟩ | ⟨j, hj, rfl⟩
    · exact cut_angle hc (hd _ (mp x) _ hy) (hd _ (mp x) _ hz)
        (hang _ (mp x) _ hy _ hz hne hne')
    · have h := cross x j hj y hy hne
      unfold AngleOK at h ⊢
      omega
    · exact cross x i hi z hz hne'
    · by_cases e : i = j
      · subst j
        unfold AngleOK
        omega
      · exact cut_angle hc (bound x i hi) (bound x j hj)
          (spareAngle (small x i hi) (small x j hj) (spare_cases _ _ _) (spare_cases _ _ _)
            ((hS _ (mp x) _ hi).2.2 _ hj e))
  have rev (x y : Fin N) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
      r (d y x) + K = r (d x y) ∨ r (d x y) + K = r (d y x) :=
    cut_opp hc (hd _ hy _ hx) (hd _ hx _ hy) (hrev _ hx _ hy hne)
  have mark (x : X) : A x (t x + K) := by
    have h := rev v (p x) hv (mp x) (nv x).symm
    have ht : r (d v (p x)) ≤ 3 := tag x
    exact Or.inl ⟨v, hv, (nv x).symm, by unfold t; omega⟩
  let E (x y : X) (i : ℕ) := i < K ∧
    ((p x ≠ p y ∧ i = r (d (p x) (p y))) ∨
     (p x = p y ∧ ∃ a, FirstAt (f x) (f y) a ∧ i = r (f x a)))
  have marks {x y : X} {i : ℕ} (h : E x y i) : A x i ∧ A y (i+K) := by
    obtain ⟨hi, h⟩ := h
    rcases h with ⟨hne, rfl⟩ | ⟨he, a, ha, rfl⟩
    · have := rev _ _ (mp x) (mp y) hne
      exact ⟨Or.inl ⟨_, mp y, hne.symm, rfl⟩, Or.inl ⟨_, mp x, hne, by omega⟩⟩
    · have hx : a ∈ S (p x) := spare_mem he ha
      have hy : a ∈ S (p y) := he ▸ hx
      have hop : r (f x a)+K = r (f y a) ∨ r (f y a)+K = r (f x a) :=
        spare_opp hc (small x _ hx) ha
      exact ⟨Or.inr ⟨a, hx, rfl⟩, Or.inr ⟨a, hy, by omega⟩⟩
  refine ⟨⟨t, E, tag, fun h => h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y i h he
    subst y
    have ha := angle x _ _ (marks h).1 (marks h).2
    unfold AngleOK at ha
    omega
  · intro x y hne
    by_cases h : p x = p y
    · obtain ⟨i, hi⟩ := spare_first (by omega : 0 < K) hne h
      have hx : i ∈ S (p x) := spare_mem h hi
      have hy : i ∈ S (p y) := h ▸ hx
      have hop : r (f x i)+K = r (f y i) ∨ r (f y i)+K = r (f x i) :=
        spare_opp hc (small x _ hx) hi
      have bx : r (f x i) < 2*K := (cut_spec hc (bound x _ hx)).1
      have by' : r (f y i) < 2*K := (cut_spec hc (bound y _ hy)).1
      by_cases low : r (f x i) < K
      · exact Or.inl ⟨_, low, Or.inr ⟨h, i, hi, rfl⟩⟩
      · exact Or.inr ⟨r (f y i), by omega, Or.inr ⟨h.symm, i, firstAt_symm hi, rfl⟩⟩
    · have hop := rev _ _ (mp x) (mp y) h
      have bx : r (d (p x) (p y)) < 2*K := (cut_spec hc (hd _ (mp x) _ (mp y))).1
      have by' : r (d (p y) (p x)) < 2*K := (cut_spec hc (hd _ (mp y) _ (mp x))).1
      by_cases low : r (d (p x) (p y)) < K
      · exact Or.inl ⟨_, low, Or.inl ⟨h, rfl⟩⟩
      · exact Or.inr ⟨r (d (p y) (p x)), by omega, Or.inl ⟨Ne.symm h, rfl⟩⟩
  · intro x y i j h g
    rcases h.2 with ⟨hne, rfl⟩ | ⟨he, a, ha, rfl⟩ <;>
      rcases g.2 with ⟨hne', rfl⟩ | ⟨he', b, hb, rfl⟩
    · rfl
    · exact (hne he').elim
    · exact (hne' he).elim
    · rw [firstAt_unique ha hb]
  · intro x y i h
    have ha := angle x _ _ (marks h).1 (mark x)
    have hi := h.1
    have hx := tag x
    have hy := tag y
    unfold AngleOK at ha
    refine ⟨by omega, ?_⟩
    rcases h.2 with ⟨hne, rfl⟩ | ⟨he, _⟩
    · exact (hbetween _ hv _ (mp x) _ (mp y) (nv x).symm hne (nv y).symm
        (show t x < K by omega) hi).2
    · have ht : t x = t y := by unfold t; rw [he]
      omega
  · intro x y z i j h g
    have ha := angle y _ _ (marks g).1 (marks h).2
    have hi := h.1
    have hj := g.1
    unfold AngleOK at ha
    have gap : i+2 ≤ j ∨ j+2 ≤ i := by omega
    refine ⟨gap, ?_⟩
    rcases h.2 with ⟨hne, rfl⟩ | ⟨he, a, hu, rfl⟩ <;>
      rcases g.2 with ⟨hne', rfl⟩ | ⟨he', b, hw, rfl⟩
    · have hn : p x ≠ p z := by
        intro e
        rw [← e] at hj
        have := rev _ _ (mp x) (mp y) hne
        omega
      obtain ⟨hlim, hmid⟩ := hbetween _ (mp x) _ (mp y) _ (mp z) hne hne' hn hi hj
      exact ⟨_, ⟨hlim, Or.inl ⟨hn, rfl⟩⟩, hmid⟩
    · exact ⟨_, ⟨hi, Or.inl ⟨by rw [← he']; exact hne, by rw [he']⟩⟩, by omega⟩
    · exact ⟨_, ⟨hj, Or.inl ⟨by rw [he]; exact hne', by rw [he]⟩⟩, by omega⟩
    · have hab : a ≠ b := by
        intro e
        subst b
        have hx : a ∈ S (p x) := spare_mem he hu
        have hop : r (f x a)+K = r (f y a) ∨ r (f y a)+K = r (f x a) :=
          spare_opp hc (small x _ hx) hu
        omega
      rcases firstAt_chain hu hw hab with hleft | ⟨hright, heq⟩
      · exact ⟨_, ⟨hi, Or.inr ⟨he.trans he', a, hleft, rfl⟩⟩, by omega⟩
      · exact ⟨_, ⟨hj, Or.inr ⟨he.trans he', b, hright, by rw [heq]⟩⟩, by omega⟩
  · intro x y z h g
    have ha := angle x _ _ (marks h).1 (marks g).1
    unfold AngleOK at ha
    omega
  · intro x y z h g
    have ha := angle y _ _ (marks h).2 (marks g).2
    unfold AngleOK at ha
    omega
  · intro x y ht h
    have ha := angle y _ _ (mark y) (marks h).2
    unfold AngleOK at ha
    omega

theorem buildChart {n K N : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hrev : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (htri : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let t (a b : ℕ) := (b+2*K-a)%(2*K)
      let u := t (d x y) (d y z)
      let v := t (d y z) (d z x)
      let w := t (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u+2 ≤ 2*K ∧ K ≤ v ∧ v+2 ≤ 2*K ∧ K ≤ w ∧ w+2 ≤ 2*K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
    (v : Fin N) (hv : v ∈ P) (c : ℕ) (hc : c < 2*K)
    (hrt : ∀ y ∈ P.erase v, (d v y+2*K-c)%(2*K) ≤ 3) :
    ∃ (X : Type) (_ : Fintype X), Fintype.card X = (∑ x ∈ P.erase v, 2^(S x).card) ∧
      Nonempty (Chart X K) := by
  refine ⟨CubeOver (P.erase v) S, inferInstance, ?_, ?_⟩
  · unfold CubeOver
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact (P.erase v).sum_attach (fun x => 2 ^ (S x).card)
  apply chart_cubes (by omega) hc P d S hd hrev _ _ hS v hv hrt
  · intro x hx y hy z hz hyx hzx
    by_cases h : y = z
    · subst z
      unfold AngleOK
      omega
    have hturn := htri _ hy _ hx _ hz hyx hzx.symm h
    dsimp only at hturn
    apply angleOfTurn (hd _ hx _ hz) (hd _ hy _ hx) (hrev _ hx _ hy hyx.symm)
    all_goals omega
  · intro x hx y hy z hz hxy hyz hxz
    exact cut_middle hc (hd _ hx _ hy) (hd _ hy _ hz) (hd _ hz _ hx) (hd _ hx _ hz)
      (hrev _ hx _ hz hxz) (htri _ hx _ hy _ hz hxy hyz hxz)

end SendovFour


namespace SendovFour.Chart
variable {X : Type} {K n : ℕ} (C : Chart X K)

def P (x : X) (i : ℕ) := ∃ y, C.E x y i
def N (x : X) (i : ℕ) := ∃ y, C.E y x i
def A (x : X) := C.P x 3 ∧ C.N x (K-1)
def B (x : X) := C.P x 0 ∧ C.P x 4

lemma avoid {x : X} {i j : ℕ} (p : C.P x i) (q : C.N x j) :
    j+2 ≤ i ∨ i+2 ≤ j := by
  obtain ⟨y, h⟩ := p
  obtain ⟨z, g⟩ := q
  exact (C.trans g h).1

lemma far {x : X} {i : ℕ} (p : C.P x i) :
    C.t x + 2 ≤ i ∨ i + 2 ≤ C.t x := by
  obtain ⟨y, h⟩ := p
  exact (C.apex h).1

lemma untag {x : X} (h : C.N x (K-1)) : C.t x ≠ 0 := by
  obtain ⟨y, g⟩ := h
  exact fun ht => C.tagwrap ht g

lemma tagA {a : X} (h : C.A a) : C.t a = 1 := by
  have := C.far h.1
  have := C.untag h.2
  have := C.tag a
  omega

lemma tagB {b : X} (h : C.B b) : C.t b = 2 := by
  have := C.far h.1
  have := C.far h.2
  have := C.tag b
  omega

lemma noTwo {a x y : X} (ha : C.A a) (he : C.E x y 2) (hy : C.t y = 2) : False := by
  have h1 := C.tagA ha
  have ht := C.tag x
  have h0 := (C.apex he).1
  have hx : C.t x = 0 := by omega
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := C.total (x := x) (y := a) (by intro e; rw [e] at hx; omega)
  · have hi2 := (C.apex hi).1
    have hi3 := C.avoid (j := i) ha.1 ⟨x, hi⟩
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := C.total (x := a) (y := y) (by intro e; rw [e] at h1; omega)
    · obtain ⟨k, hk, hbt⟩ := (C.trans hi hj).2
      have := C.uniq hk he
      have := (C.apex hj).1
      omega
    · have := C.apex hj
      have h : j = 0 := by omega
      subst j
      obtain ⟨w, hw⟩ := ha.2
      exact C.inwrap hj hw
  · have := C.apex hi
    omega

lemma beforeThree {b y : X} (hb : C.B b) (hy : C.t y = 3) :
    ∃ i, C.E b y i ∧ 4 ≤ i := by
  have ht := C.tagB hb
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := C.total (x := b) (y := y) (by intro e; rw [e] at ht; omega)
  · have := C.apex hi
    exact ⟨i, hi, by omega⟩
  · have := C.apex hi
    have := C.avoid (j := i) hb.1 ⟨y, hi⟩
    omega

lemma oneTarget {b x y : X} (hb : C.B b) (he : C.E x y 1) : 2 ≤ C.t y := by
  have := (C.apex he).1
  have := C.tag x
  obtain ⟨i, hi, hl⟩ := C.beforeThree (y := x) hb (by omega)
  obtain ⟨k, hk, hbt⟩ := (C.trans hi he).2
  have := C.tagB hb
  have := C.apex hk
  omega

lemma noThree {a b x y : X} (ha : C.A a) (hb : C.B b) (he : C.E x y 3)
    (hy : C.t y = 3) : False := by
  obtain ⟨i, hi, hl⟩ := C.beforeThree hb hy
  have h2 := C.tagB hb
  have := C.tag x
  have := (C.apex he).1
  have hx : C.t x ≤ 1 := by omega
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ := C.total (x := x) (y := b) (by intro e; rw [e] at hx; omega)
  · have h0 := C.avoid (j := j) hb.1 ⟨x, hj⟩
    have h4 := C.avoid (j := j) hb.2 ⟨x, hj⟩
    have hne : j ≠ 2 := by
      rintro rfl
      exact C.noTwo ha hj h2
    obtain ⟨k, hk, hbt⟩ := (C.trans hj hi).2
    have := C.uniq hk he
    omega
  · have := C.apex hj
    obtain ⟨k, hk, hbt⟩ := (C.trans hj he).2
    have := C.uniq hk hi
    omega

lemma oneBit {a b x : X} (ha : C.A a) (hb : C.B b) {i j : ℕ}
    (p : C.P x i) (q : C.N x j) (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3) : False := by
  have := C.avoid p q
  have := C.tag x
  have := C.far p
  obtain ⟨y, he⟩ := q
  rcases (show j = 1 ∨ j = 3 by omega) with rfl | rfl
  · have := C.oneTarget hb he
    omega
  · exact C.noThree ha hb he (by omega)

/-- Pair the lifted labels in [b,b+2r). Lifting zero to K reverses the edge. -/
lemma interval (S : Finset X) (b r : ℕ) (hk : 7 ≤ K) (_hp : 1 ≤ b)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ i, C.E x y i →
      b ≤ (if i = 0 then K else i) ∧ (if i = 0 then K else i) < b+2*r) :
    S.card ≤ 2^r := by
  classical
  let L (x : X) (i : ℕ) := if i = K then C.N x 0 else C.P x i
  let f (x : S) (t : Fin r) := decide (∃ i, b ≤ i ∧ i ≤ K ∧ (i-b)/2 = t.val ∧ L x.val i)
  have tot (x y : S) (i : ℕ) (he : C.E x.val y.val i) : f x ≠ f y := by
    have hl := C.lim he
    have hb := hs _ x.property _ y.property i he
    intro eq
    by_cases hz : i = 0
    · subst i
      simp only [if_true] at hb
      let t : Fin r := ⟨(K-b)/2, by omega⟩
      have h : f x t = true := by
        rw [eq]
        exact decide_eq_true ⟨K, hb.1, le_rfl, rfl, by simp only [L, if_true]; exact ⟨_, he⟩⟩
      obtain ⟨j, j1, j2, hj, hj'⟩ := of_decide_eq_true h
      change (j-b)/2 = (K-b)/2 at hj
      by_cases hz' : j = K
      · simp only [L, hz', if_true] at hj'
        obtain ⟨w, hw⟩ := hj'
        have := (C.trans hw he).1
        omega
      · simp only [L, if_neg hz'] at hj'
        obtain ⟨w, hw⟩ := hj'
        rw [show j = K-1 by omega] at hw
        exact C.outwrap he hw
    · simp only [if_neg hz] at hb
      let t : Fin r := ⟨(i-b)/2, by omega⟩
      have h : f y t = true := by
        rw [← eq]
        exact decide_eq_true ⟨i, hb.1, hl.le, rfl, by
          simp only [L, if_neg hl.ne]
          exact ⟨_, he⟩⟩
      obtain ⟨j, j1, j2, hj, hj'⟩ := of_decide_eq_true h
      change (j-b)/2 = (i-b)/2 at hj
      by_cases hz' : j = K
      · simp only [L, hz', if_true] at hj'
        obtain ⟨w, hw⟩ := hj'
        rw [show i = K-1 by omega] at he
        exact C.inwrap hw he
      · simp only [L, if_neg hz'] at hj'
        obtain ⟨w, hw⟩ := hj'
        have := (C.trans he hw).1
        omega
  have inj : Function.Injective f := by
    intro x y he
    by_contra hne
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := C.total (x := x.val) (y := y.val)
      (fun h => hne (Subtype.ext h))
    · exact tot x y i hi he
    · exact tot y x i hi he.symm
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective f inj

def High (x : X) := C.P x 2 ∨ C.P x 3
def Low (x : X) := C.P x 0 ∨ C.P x 1

lemma lowtag {x : X} (h : C.Low x) : 2 ≤ C.t x := by
  rcases h with h | h <;> have := C.far h <;> omega

lemma hitag {x : X} (h : C.High x) : C.t x ≤ 1 := by
  have := C.tag x
  rcases h with h | h <;> have := C.far h <;> omega

lemma lowFour {x : X} (h : C.Low x) (hn : ¬C.B x) : ¬C.P x 4 := by
  intro h4
  rcases h with h | h
  · exact hn ⟨h,h4⟩
  · have := C.far h
    have := C.far h4
    have := C.tag x
    omega

lemma highLast {x : X} (h : C.High x) (hn : ¬C.A x) : ¬C.N x (K-1) := by
  intro hl
  rcases h with h | h
  · have := C.untag hl
    have := C.tag x
    have := C.far h
    omega
  · exact hn ⟨h,hl⟩

include C in
lemma cap [Fintype X] (hn : 4 ≤ n) (hk : K = 2*n-1) :
    Fintype.card X ≤ 2^(n-1) := by
  classical
  by_cases both : (∃ a, C.A a) ∧ (∃ b, C.B b)
  · obtain ⟨⟨a,ha⟩, ⟨b,hb⟩⟩ := both
    let P3 (x : X) := ∃ i, (1 ≤ i ∧ i ≤ 3) ∧ C.P x i
    have small (t : Bool) :
        (Finset.univ.filter (fun x => decide (P3 x) = t)).card ≤ 2^(n-2) := by
      apply C.interval _ 4 _ (by omega) (by omega)
      intro x hx y hy i he
      have hi := C.lim he
      have hne : ¬ (1 ≤ i ∧ i ≤ 3) := by
        intro h
        have hp : P3 x := ⟨i, h, _, he⟩
        have hy' : P3 y := of_decide_eq_true
          ((Finset.mem_filter.mp hy).2.trans
            ((Finset.mem_filter.mp hx).2.symm.trans (decide_eq_true hp)))
        obtain ⟨j,hj,hp'⟩ := hy'
        exact C.oneBit ha hb hp' ⟨x,he⟩ hj h
      split_ifs <;> omega
    have ht := small true
    have hf := small false
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ht hf
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) P3
    rw [Finset.card_univ] at total
    rw [show n-1 = n-2+1 by omega, pow_succ]
    rw [← total, Nat.mul_comm _ 2, two_mul]
    exact Nat.add_le_add ht hf
  let S := Finset.univ.filter (fun x => C.High x ∧ ¬C.A x)
  let T := Finset.univ.filter (fun x => C.Low x ∧ ¬C.B x)
  let U := Finset.univ \ (S ∪ T)
  have sb : S.card ≤ 2^(n-3) := by
    apply C.interval S 4 _ (by omega) (by omega)
    intro x hx y hy i he
    obtain ⟨hX,_⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hY,hY'⟩ := (Finset.mem_filter.mp hy).2
    have h0 := C.hitag hX
    have h1 := (C.apex he).1
    have h2 : i ≠ K-1 := by
      rintro rfl
      exact C.highLast hY hY' ⟨_,he⟩
    have hi := C.lim he
    rcases hY with h | h <;>
      have := C.avoid h (j := i) ⟨x,he⟩ <;> split_ifs <;> omega
  have tb : T.card ≤ 2^(n-3) := by
    apply C.interval T 5 _ (by omega) (by omega)
    intro x hx y hy i he
    obtain ⟨hX,hX'⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hY,_⟩ := (Finset.mem_filter.mp hy).2
    have h0 := C.lowtag hX
    have h1 := (C.apex he).1
    have h2 : i ≠ 4 := by
      rintro rfl
      exact C.lowFour hX hX' ⟨_,he⟩
    have hi := C.lim he
    have := C.tag x
    rcases hY with h | h <;>
      have := C.avoid h (j := i) ⟨x,he⟩ <;> split_ifs <;> omega
  have ub : U.card ≤ 2^(n-2) := by
    by_cases h : ∃ a, C.A a
    · have hL (x : X) (hx : x ∈ U) : ¬ C.Low x := by
        intro l
        by_cases b : C.B x
        · exact both ⟨h, x, b⟩
        · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right S
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,b⟩))
      apply C.interval U 3 _ (by omega) (by omega)
      intro x hx y _ i he
      have hi := C.lim he
      have i0 : i ≠ 0 := by rintro rfl; exact hL x hx (Or.inl ⟨y,he⟩)
      have i1 : i ≠ 1 := by rintro rfl; exact hL x hx (Or.inr ⟨y,he⟩)
      have i2 : i ≠ 2 := by
        rintro rfl
        have ht : C.t x = 0 := by have := (C.apex he).1; have := C.tag x; omega
        have na : ¬ C.A x := fun ha => (C.untag ha.2) ht
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left T
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨y,he⟩, na⟩))
      split_ifs <;> omega
    · apply C.interval U 4 _ (by omega) (by omega)
      intro x hx y _ i he
      have hi := C.lim he
      have he' : ¬ C.High x := fun q => (Finset.mem_sdiff.mp hx).2
        (Finset.mem_union_left T (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, q, fun a => h ⟨x,a⟩⟩))
      have i2 : i ≠ 2 := by rintro rfl; exact he' (Or.inl ⟨y,he⟩)
      have i3 : i ≠ 3 := by rintro rfl; exact he' (Or.inr ⟨y,he⟩)
      have i1 : i ≠ 1 := by
        rintro rfl
        have nb : ¬ C.B x := by
          intro hb
          have := C.tagB hb
          have := (C.apex he).1
          omega
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right S
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨y,he⟩, nb⟩))
      split_ifs <;> omega
  have cover : S ∪ T ∪ U = Finset.univ := by
    ext x
    simp [U]
  have := Finset.card_union_le S T
  have card := Finset.card_union_le (S ∪ T) U
  rw [cover, Finset.card_univ] at card
  rw [show n-2 = n-3+1 by omega, pow_succ] at ub
  rw [show n-1 = n-3+2 by omega, pow_add]
  omega

end SendovFour.Chart

open Sendov504

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R3.H1 := by
  intro n K N hn hk0 P d S _ hd hop ht _ hS _ _ _ _ v hv hsat hsize
  have hk : 7 ≤ K := by omega
  have hang (x : Fin N) (hx : x ∈ P) (y : Fin N) (hy : y ∈ P) (z : Fin N) (hz : z ∈ P)
      (hyx : y ≠ x) (hzx : z ≠ x) :
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K) := by
    by_cases hyz : y = z
    · subst z
      omega
    have hturn := ht y hy x hx z hz hyx (Ne.symm hzx) hyz
    have hbounds : 2 ≤ (d x z+2*K-d y x)%(2*K) ∧ (d x z+2*K-d y x)%(2*K)+2 ≤ 2*K := by
      rcases hturn with hh | hh
      · exact ⟨hh.1, by have h : (d x z+2*K-d y x)%(2*K) ≤ K := hh.2.1; omega⟩
      · exact ⟨le_trans (by omega : 2 ≤ K) hh.1, hh.2.1⟩
    exact angleOfTurn (hd x hx z hz) (hd y hy x hx) (hop x hx y hy (Ne.symm hyx))
      hbounds.1 hbounds.2
  rcases SendovShape.starShape hn hk0 P d S hd hang hS v hv hsat hsize with
    htwo | ⟨c,hc,hr⟩ | ⟨c,hc,D,hl,hu,ho,t,he,hr⟩
  · let Q := P.erase v
    let R := Q.image (d v)
    let w (x : Fin N) := 2 ^ (S x).card
    have hm : ∀ i ∈ Q, d v i ∈ R := fun i hi => Finset.mem_image_of_mem (d v) hi
    have small (a : ℕ) (ha : a ∈ R) :
        ∑ x ∈ Q.filter (fun x => d v x = a), w x ≤ 2 * 2^(n-3) := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hzn,hzp⟩ := Finset.mem_erase.mp hz
      have hz' := hop z hzp v hv hzn
      apply localCaps (by omega) hk0 P d S hd hop hang hS _
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        (d z v) (hd z hzp v hv) 0 (by omega)
      intro x hx
      obtain ⟨hQ, he⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxn,hxp⟩ := Finset.mem_erase.mp hQ
      have := hop x hxp v hv hxn
      have hdx := hd x hxp v hv
      have hdz := hd z hzp v hv
      refine ⟨v, hv, Ne.symm hxn, ?_⟩
      rw [show d x v + 2*K - d z v = 2*K by omega, Nat.mod_self]
    change Q.sum w ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to hm w]
    calc
      _ ≤ ∑ _a ∈ R, 2 * 2^(n-3) := Finset.sum_le_sum small
      _ ≤ 2 * (2 * 2^(n-3)) := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ htwo
      _ = _ := by rw [show n-1 = n-3+2 by omega, pow_add]; omega
  · obtain ⟨X, iX, he, ⟨C⟩⟩ := SendovFour.buildChart hn hk0 P d S hd hop ht hS v hv c hc hr
    rw [← he]
    exact C.cap (by omega) hk0
  · exact SendovThree.threeCenter hn hk0 P d S hd hop hang hS v hv c hc D hl hu ho t he hr
