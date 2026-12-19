import OMAReductions.R_arxiv_2608_04760_R1_H4_R1

/-!
# Reduction arxiv-2608.04760.R1.H4.R1.H4.R1

Credit: @gityosnax

Step H4 of arxiv-2608.04760.R1.H4.R1: the case `l ≥ 2k - 2`, `a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture for
every `k ≥ 14`, given the bounds of the other three regimes and this case for `8 ≤ k ≤ 13`. Proved here: the least
counterexample argument (strong induction on `k`): peeling and reflection reduce a counterexample to one generated
from both ends with the endpoint inequalities in both orientations; the residual analysis then leaves the small
seeds, excluded by step H1, or a crossing in both orientations (Lemma 44, proved here) that produces a prefix with
exactly `3p - 7` sums; step H2 identifies that prefix, and the middle-run bound (Lemma 35) gives the contradiction.

* H1: the seed exclusions (Theorems 32 and 34);
* H2: the boundary equality classification (Theorem 43).

Written proof: Theorem 45 of the accompanying notes.
-/

namespace OMA.R_arxiv_2608_04760_R1_H4_R1_H4_R1

/-- The seed exclusions (Theorems 32 and 34), given the third regime: a set of size `k ≥ 14` in the large-diameter case `a_{k-2} ≥ 2k - 4`,
with H4 for all sizes `8 ≤ n < k`, generated from both ends (every element other than `0` and the two least
positive ones is a sum of two distinct positive elements, and the same for the reflection `l - A`), whose
seed is `(1, 2)` or `(1, 3)` at either end, or whose prefix is `0, 2, 3, 5, 7, 8, 9`, has `|2^A| ≥ 3k - 7`. -/
def H1 : Prop :=
  (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) →
  ∀ (k : ℕ), 14 ≤ k →
    (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
      X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset X).card) →
    ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
      (∀ u v, u < v → v < k → a u < a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
      2 * (k - 2) ≤ a (k - 2) →
      ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
        (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ OMA.S_arxiv_2608_04760.restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
        z ∈ OMA.S_arxiv_2608_04760.restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
      3 * k - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card

/-- The boundary equality classification (Theorem 43): a primitive prefix `P` of size `p ≥ 9`, generated from the
left, with largest element `2p - 4` or `2p - 3`, containing `2p - 6` and `2p - 5`, second seed at least 6
(or 8 when the first is 1), and exactly `3p - 7` restricted sums, is `{0, 1} ∪ [p - 1, 2p - 4]`. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
    (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
    x ∈ P → y ∈ P → 0 < x → x < y → (∀ z ∈ P, 0 < z → x ≤ z) → (∀ z ∈ P, 0 < z → z ≠ x → y ≤ z) →
    ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
    (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ OMA.S_arxiv_2608_04760.restrictedSumset (P.erase 0)) →
    P.gcd id = 1 → (OMA.S_arxiv_2608_04760.restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4)

/-! ## The crossing in both orientations (Lemma 44) -/

namespace CrossingPart

namespace H4Basic

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

lemma generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩

lemma generated_third (A : Finset ℕ) (x y z : ℕ) (_hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0))
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y) : z=x+y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> omega

lemma generated_fourth (A : Finset ℕ) (x y z : ℕ) (hx : 0 < x) (hxy : x < y)
    (hz : z ∈ restrictedSumset (A.erase 0)) (hzlarge : x+y < z)
    (hprefix : ∀ a ∈ A, 0 < a → a < z → a=x ∨ a=y ∨ a=x+y) :
    z=2*x+y ∨ z=x+2*y := by
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A hz
  have ha' := hprefix a ha ha0 (by omega)
  have hb' := hprefix b hb (by omega) hbz
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> omega

lemma generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

lemma generated_prefix (A : Finset ℕ) (x y t : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A.filter (fun a => a ≤ t), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.filter (fun a => a ≤ t)).erase 0) := by
  intro a ha ha0 hax hay
  obtain ⟨haA,hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a haA ha0 hax hay)
  exact mem_restricted.mpr ⟨b,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩,
    c,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hc,by omega⟩⟩,by omega,he⟩

lemma generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)

lemma generated_prefix_gcd (A : Finset ℕ) (x y t : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxt : x ≤ t) (hyt : y ≤ t)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    (A.filter (fun a => a ≤ t)).gcd id = A.gcd id := by
  rw [generated_gcd A x y hx hy hgen]
  exact generated_gcd _ x y (Finset.mem_filter.mpr ⟨hx,hxt⟩)
    (Finset.mem_filter.mpr ⟨hy,hyt⟩) (generated_prefix A x y t hgen)

lemma normalized_reflected_gcd (T : Finset ℕ) (t l : ℕ) (ht : t ∈ T) (hl : l ∈ T)
    (hb : ∀ a ∈ T, t ≤ a ∧ a ≤ l) :
    (T.image (fun a => a-t)).gcd id = (T.image (fun a => l-a)).gcd id := by
  have htl := (hb t ht).2
  have h0 : 0 ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨t,ht,by omega⟩
  have hL : l-t ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨l,hl,rfl⟩
  have hbound : ∀ a ∈ T.image (fun a => a-t), a ≤ l-t := by
    intro a ha
    obtain ⟨b,hbT,rfl⟩ := Finset.mem_image.mp ha
    have := hb b hbT
    omega
  have he : (T.image (fun a => a-t)).image (fun a => l-t-a) = T.image (fun a => l-a) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    dsimp
    have := hb a ha
    omega
  have hh := reflect_gcd _ (l-t) h0 hL hbound
  rw [he] at hh
  exact hh.symm

lemma generated_suffix_gcd (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id = 1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hxt : x ≤ l-t) (hyt : y ≤ l-t)
    (hgen : ∀ a ∈ A.image (fun a => l-a), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.image (fun a => l-a)).erase 0)) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id = 1 := by
  have htl := hb t ht
  rw [normalized_reflected_gcd _ t l (Finset.mem_filter.mpr ⟨ht,by omega⟩)
    (Finset.mem_filter.mpr ⟨hl,htl⟩) (by
      intro a ha
      obtain ⟨ha,hlo⟩ := Finset.mem_filter.mp ha
      exact ⟨hlo,hb a ha⟩)]
  have he : (A.filter (fun a => t ≤ a)).image (fun a => l-a) =
      (A.image (fun a => l-a)).filter (fun a => a ≤ l-t) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b,⟨hbA,hbt⟩,rfl⟩
      exact ⟨⟨b,hbA,rfl⟩,by omega⟩
    · rintro ⟨⟨b,hbA,rfl⟩,hbt⟩
      have := hb b hbA
      exact ⟨b,⟨hbA,by omega⟩,rfl⟩
  rw [he, generated_prefix_gcd _ x y (l-t) hx hy hxt hyt hgen,
    reflect_gcd A l h0 hl hb, hg]

lemma sorted_image_card (a : ℕ → ℕ) (k : ℕ) (S : Finset ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hS : ∀ i ∈ S, i < k) :
    (S.image a).card=S.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with hh | hh | hh
  · have := ha i j hh (hS j hj); omega
  · exact hh
  · have := ha j i hh (hS i hi); omega

lemma sorted_reflection (a : ℕ → ℕ) (k l : ℕ) :
    ((Finset.range k).image a).image (fun x => l-x) =
      (Finset.range k).image (fun i => l-a (k-1-i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-i)=i := by omega
    rw [he]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨a (k-1-i),Finset.mem_image.mpr
      ⟨k-1-i,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩

lemma sorted_reflection_strict (a : ℕ → ℕ) (k l : ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hb : ∀ i, i < k → a i ≤ l) :
    ∀ i j, i < j → j < k → l-a (k-1-i) < l-a (k-1-j) := by
  intro i j hij hj
  have hh := ha (k-1-j) (k-1-i) (by omega) (by omega)
  have hh' := hb (k-1-i) (by omega)
  omega


end H4Basic

namespace H2Proof

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic

lemma sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ Finset.Icc 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨habA, hne⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply Finset.mem_Icc.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

lemma missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ Finset.Icc 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := Finset.mem_Icc.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [Nat.zero_add, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [Nat.zero_add] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R1.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)

lemma gap_count (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := Finset.range (l + 1) \ A
    R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
      l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := Finset.range (l + 1) \ A
  let L := H.filter (fun b => b ∉ R)
  let U := H.filter (fun b => l + b ∉ R)
  let M := Finset.Icc 1 (2 * l - 1) \ R
  have hH (b : ℕ) (hb : b ∈ H) : 0 < b ∧ b < l := by
    obtain ⟨hbI, hbA⟩ := Finset.mem_sdiff.mp hb
    have hbnd := Finset.mem_range.mp hbI
    have hb0 : b ≠ 0 := fun he => hbA (he ▸ h0)
    have hbl : b ≠ l := fun he => hbA (he ▸ hl)
    omega
  have heM : M = L ∪ U.image (fun b => l + b) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsI, hsR⟩ := Finset.mem_sdiff.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsR
      by_cases hsl : s < l
      · simp only [if_pos hsl] at hi
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, hsR⟩
      · simp only [if_neg hsl] at hi
        apply Finset.mem_union_right
        have he : l + (s - l) = s := by omega
        refine Finset.mem_image.mpr ⟨s - l, ?_, he⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by omega), hi.2.2⟩, by rwa [he]⟩
    · intro hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨hsH, hsR⟩ := Finset.mem_filter.mp hs
        have hi := hH s hsH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hsR⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hbH, hbR⟩ := Finset.mem_filter.mp hb
        have hi := hH b hbH
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hbR⟩
  have hd : Disjoint L (U.image (fun b => l + b)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hi := hH s (Finset.mem_filter.mp hs).1
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ht
    omega
  have hcM : M.card = L.card + U.card := by
    rw [heM, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (add_right_injective l)]
  have heW : H.filter (fun b => b ∉ R ∧ l + b ∉ R) = L ∩ U := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_inter]
    tauto
  have heD : H.filter (fun b => b ∈ R ∧ l + b ∈ R) = H \ (L ∪ U) := by
    ext b
    simp only [L, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : L ∪ U ⊆ H := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have hcD := Finset.card_sdiff_add_card_eq_card hsub
  have hcLU := Finset.card_union_add_card_inter L U
  have hcH := Finset.card_sdiff_add_card_eq_card (show A ⊆ Finset.range (l + 1) from
    fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (hA a ha)))
  change H.card + A.card = (Finset.range (l + 1)).card at hcH
  rw [Finset.card_range] at hcH
  have hcR := Finset.card_sdiff_add_card_eq_card (sumset_subset A l hA)
  change M.card + R.card = (Finset.Icc 1 (2 * l - 1)).card at hcR
  rw [Nat.card_Icc] at hcR
  change R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
    l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card
  rw [heW, heD]
  omega


end H2Proof

namespace H4Boundary

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H2Proof

lemma interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p ≤ t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (Finset.Icc p (t - p)).card ≤ 2 * (C ∩ Finset.Icc p (t - p)).card) :
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ Finset.Icc p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := Finset.Icc p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p ≤ x ∧ x ≤ t - p := by
    obtain ⟨hxC, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxC, Finset.mem_Icc.mp hxI⟩
  have hF : F.card = E.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · exact (Finset.mem_inter.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyb := hE y hy
      exact Finset.mem_Icc.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, Finset.mem_singleton]
    omega
  have hcap : (E ∩ F).card ≤ (t + 1) % 2 := by
    have hh := Finset.card_le_card hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, Finset.card_singleton] at hh
      omega
    · rw [if_neg ht, Finset.card_empty] at hh
      omega
  have huc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  change I.card ≤ 2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine Finset.mem_image.mpr ⟨t - x,
        Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases Finset.mem_union.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x ≠ t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

lemma interval_capacity (X : Finset ℕ) (a t : ℕ) (ha : 2*a ≤ t)
    (hm : t ∉ restrictedSumset X) :
    2*(X ∩ Finset.Icc a (t-a)).card ≤ t-2*a+1+(t+1)%2 := by
  by_cases hd : (Finset.Icc a (t-a)).card ≤ 2*(X ∩ Finset.Icc a (t-a)).card
  · exact (interval_reflection X a t ha hm hd).2.le
  · rw [Nat.card_Icc] at hd
    omega

lemma split_at_hole (X : Finset ℕ) (d w : ℕ) (hb : ∀ x ∈ X, x ≤ d)
    (hw : w ≤ d) (hwX : w ∉ X) :
    (X ∩ Finset.Icc 0 w).card + (X ∩ Finset.Icc w d).card = X.card := by
  have hu : (X ∩ Finset.Icc 0 w) ∪ (X ∩ Finset.Icc w d) = X := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
    constructor
    · tauto
    · intro hx
      by_cases hxw : x ≤ w
      · exact Or.inl ⟨hx, Nat.zero_le _, hxw⟩
      · exact Or.inr ⟨hx, by omega, hb x hx⟩
  have hd : Disjoint (X ∩ Finset.Icc 0 w) (X ∩ Finset.Icc w d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hxX, hxI⟩ := Finset.mem_inter.mp hx
    obtain ⟨_, hyI⟩ := Finset.mem_inter.mp hy
    have hxw := (Finset.mem_Icc.mp hxI).2
    have hwx := (Finset.mem_Icc.mp hyI).1
    have he : x = w := by omega
    exact hwX (he ▸ hxX)
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma boundary_saturation (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card ∨ d+3=2*X.card)
    (hb : ∀ x ∈ X, x ≤ d) (hw : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    (d%2=0 → w%2=0) ∧
    (∀ x, x ≤ w → (x ∈ X ∨ w-x ∈ X) ∧
      (x ∈ X ∧ w-x ∈ X ↔ 2*x=w)) ∧
    (∀ x, w ≤ x → x ≤ d → (x ∈ X ∨ d+w-x ∈ X) ∧
      (x ∈ X ∧ d+w-x ∈ X ↔ 2*x=d+w)) ∧
    2*(X ∩ Finset.Icc 0 w).card=w+1+(w+1)%2 ∧
    2*(X ∩ Finset.Icc w d).card=d-w+1+(d+w+1)%2 := by
  have hL := interval_capacity X 0 w (by omega) hm
  have hU := interval_capacity X w (d+w) (by omega) hm'
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hL hU
  have hsum := split_at_hole X d w hb hw hwX
  have hpar : d%2=0 → w%2=0 := by omega
  have hl : (Finset.Icc 0 w).card ≤ 2*(X ∩ Finset.Icc 0 w).card := by
    rw [Nat.card_Icc]; omega
  have hu : (Finset.Icc w (d+w-w)).card ≤ 2*(X ∩ Finset.Icc w (d+w-w)).card := by
    simp only [Nat.add_sub_cancel]
    rw [Nat.card_Icc]; omega
  have hrl := interval_reflection X 0 w (by omega) hm hl
  have hru := interval_reflection X w (d+w) (by omega) hm' hu
  simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_sub_cancel] at hrl hru
  refine ⟨hpar, fun x hx => hrl.1 x (by omega) hx, hru.1, hrl.2, ?_⟩
  omega

lemma even_lower_neighbor (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hw : 0 < w) (hwd : w ≤ d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X) :
    w%2=0 ∧ w-1 ∈ restrictedSumset X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb hwd hwX hm hm'
  have hp := hs.1 (by omega)
  refine ⟨hp, ?_⟩
  by_contra hn
  have hc := interval_capacity X 0 (w-1) (by omega) hn
  have he : X ∩ Finset.Icc 0 (w-1) = X ∩ Finset.Icc 0 w := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hzero, hxw⟩
      exact ⟨hx, hzero, by omega⟩
    · rintro ⟨hx, _, hxw⟩
      have : x ≠ w := fun h => hwX (h ▸ hx)
      exact ⟨hx, by omega, by omega⟩
  simp only [Nat.sub_zero, Nat.mul_zero] at hc
  rw [he] at hc
  have := hs.2.2.2.1
  omega

lemma even_upper_block (X : Finset ℕ) (d w : ℕ)
    (hd : d+4=2*X.card) (hb : ∀ x ∈ X, x ≤ d)
    (hwd : w < d) (hwX : w ∉ X)
    (hm : w ∉ restrictedSumset X) (hm' : d+w ∉ restrictedSumset X)
    (hneigh : w-1 ∉ X) :
    d+w-1 ∉ restrictedSumset X ↔ Finset.Icc ((d+w)/2) d ⊆ X := by
  have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
  have hp := hs.1 (by omega)
  have hmid : (d+w)/2 ∈ X := by
    have h := hs.2.2.1 ((d+w)/2) (by omega) (by omega)
    exact (h.2.mpr (by omega)).1
  constructor
  · intro hmiss z hz
    obtain ⟨hzlo, hzhi⟩ := Finset.mem_Icc.mp hz
    by_contra hzX
    let S := (Finset.Icc ((d+w)/2) z) \ X
    have hSn : S.Nonempty := ⟨z, Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hzlo, le_rfl⟩, hzX⟩⟩
    let t := S.min' hSn
    have htS := S.min'_mem hSn
    obtain ⟨htI, htX⟩ := Finset.mem_sdiff.mp htS
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp htI
    have htne : t ≠ (d+w)/2 := fun he => htX (by change t ∈ X; rw [he]; exact hmid)
    have hprev : t-1 ∈ X := by
      by_contra hprev
      have hh : t-1 ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr (by omega), hprev⟩
      have := S.min'_le (t-1) hh
      change t ≤ t-1 at this
      omega
    have hpartner : d+w-t ∈ X := (hs.2.2.1 t (by omega) (by omega)).1.resolve_left htX
    have hsum := add_mem_restrictedSumset hprev hpartner (by omega : t-1 ≠ d+w-t)
    apply hmiss
    convert hsum using 1 <;> omega
  · intro hfull hrepr
    obtain ⟨a, ha, b, hbX, hab, he⟩ := mem_restricted.mp hrepr
    have had := hb a ha
    have hbd := hb b hbX
    have low (x : ℕ) (hx : x ∈ X) (hxl : w-1 ≤ x) : (d+w)/2 ≤ x := by
      by_contra hn
      have hxw : w ≤ x := by
        have : x ≠ w-1 := fun he => hneigh (he ▸ hx)
        omega
      have hy := hfull (show d+w-x ∈ Finset.Icc ((d+w)/2) d from
        Finset.mem_Icc.mpr (by omega))
      have hfix := (hs.2.2.1 x hxw (hb x hx)).2.mp ⟨hx, hy⟩
      omega
    have hla := low a ha (by omega)
    have hlb := low b hbX (by omega)
    omega

lemma strict_even_boundary (X : Finset ℕ) (d : ℕ)
    (hn : 4 ≤ X.card) (hd : d+4=2*X.card)
    (h0 : 0 ∈ X) (h1 : 1 ∈ X) (h2 : 2 ∈ X) (hdX : d ∈ X)
    (hgap : d-1 ∉ X) (hb : ∀ x ∈ X, x ≤ d) :
    3*X.card-6 ≤ (restrictedSumset X).card := by
  classical
  let R := restrictedSumset X
  let H := Finset.range (d+1) \ X
  let W := H.filter (fun w => w ∉ R ∧ d+w ∉ R)
  let D := H.filter (fun w => w ∈ R ∧ d+w ∈ R)
  have hc := H2Proof.gap_count X d (by omega) h0 hdX hb
  change R.card+W.card+2=d+X.card+D.card at hc
  have hmap : ∀ w ∈ W, w-1 ∈ D := by
    intro w hw
    obtain ⟨hwH, hm, hm'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwI, hwX⟩ := Finset.mem_sdiff.mp hwH
    have hi := Finset.mem_range.mp hwI
    have hw0 : w ≠ 0 := fun he => hwX (he ▸ h0)
    have hwd : w ≠ d := fun he => hwX (he ▸ hdX)
    have hw2 : w ≠ 2 := fun he => hwX (he ▸ h2)
    have hs := boundary_saturation X d w (Or.inl hd) hb (by omega) hwX hm hm'
    have hp := hs.1 (by omega)
    have hw4 : 4 ≤ w := by omega
    have hpred : w-1 ∉ X := by
      intro hh
      have hf := (hs.2.1 1 (by omega)).2.mp ⟨h1, hh⟩
      omega
    have hlo := (even_lower_neighbor X d w hd hb (by omega) (by omega) hwX hm hm').2
    have hhi : d+w-1 ∈ R := by
      by_contra hnot
      have hfull := (even_upper_block X d w hd hb (by omega) hwX hm hm' hpred).mp hnot
      exact hgap (hfull (Finset.mem_Icc.mpr (by omega)))
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by omega), hpred⟩, hlo, by simpa [Nat.add_sub_assoc (by omega : 1 ≤ w)] using hhi⟩
  have hle : W.card ≤ D.card := Finset.card_le_card_of_injOn (fun w => w-1) hmap (by
    intro u hu v hv he
    have hp (w : ℕ) (hw : w ∈ W) : 0 < w := by
      have hh := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
      by_contra hn
      have : w=0 := by omega
      exact hh (this ▸ h0)
    have := hp u hu
    have := hp v hv
    change u-1=v-1 at he
    omega)
  change 3*X.card-6 ≤ R.card
  omega


end H4Boundary

namespace H4Induction

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H2Proof H4Boundary

lemma usable_induction (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega


end H4Induction

namespace H4Overlap

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H2Proof H4Boundary H4Induction

lemma restricted_overlap (A : Finset ℕ) (u v : ℕ) :
    restrictedSumset (A.filter (fun a => a ≤ v)) ∩
      restrictedSumset (A.filter (fun a => u ≤ a)) =
      restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsP,hsQ⟩ := Finset.mem_inter.mp hs
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsP
    obtain ⟨c,hc,d,hd,hcd,he'⟩ := mem_restricted_lt.mp hsQ
    obtain ⟨haA,hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA,hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA,huc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdA,hud⟩ := Finset.mem_filter.mp hd
    by_cases hua : u ≤ a
    · exact mem_restricted_lt.mpr ⟨a,Finset.mem_filter.mpr ⟨haA,hua,hav⟩,
        b,Finset.mem_filter.mpr ⟨hbA,by omega,hbv⟩,hab,he⟩
    · have hdv : d ≤ v := by omega
      exact mem_restricted_lt.mpr ⟨c,Finset.mem_filter.mpr ⟨hcA,huc,by omega⟩,
        d,Finset.mem_filter.mpr ⟨hdA,hud,hdv⟩,hcd,he'⟩
  · intro hs
    apply Finset.mem_inter.mpr
    constructor
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hv⟩
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hu⟩

lemma overlap_count (A : Finset ℕ) (u v : ℕ) :
    (restrictedSumset (A.filter (fun a => a ≤ v))).card +
      (restrictedSumset (A.filter (fun a => u ≤ a))).card ≤
      (restrictedSumset A).card + (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card := by
  have hsub : restrictedSumset (A.filter (fun a => a ≤ v)) ∪
      restrictedSumset (A.filter (fun a => u ≤ a)) ⊆ restrictedSumset A :=
    Finset.union_subset (restricted_mono (Finset.filter_subset _ _))
      (restricted_mono (Finset.filter_subset _ _))
  have hh := Finset.card_le_card hsub
  have he := Finset.card_union_add_card_inter
    (restrictedSumset (A.filter (fun a => a ≤ v)))
    (restrictedSumset (A.filter (fun a => u ≤ a)))
  rw [restricted_overlap] at he
  omega


end H4Overlap

namespace H4Crossing

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H2Proof H4Boundary H4Induction H4Overlap

lemma sorted_gap (a : ℕ → ℕ) (k : ℕ)
    (ha : ∀ i j, i<j → j<k → a i<a j) {i j : ℕ} (hij : i ≤ j) (hj : j<k) :
    a i+(j-i) ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ht := ha j (j+1) (by omega) hj
    have hh := ih (by omega)
    omega

lemma sorted_initial_forms (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0)
    (hgen : ∀ x ∈ (Finset.range k).image a, x ≠ 0 → x ≠ a 1 → x ≠ a 2 →
      x ∈ restrictedSumset (((Finset.range k).image a).erase 0)) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have hp (i : ℕ) (hi : 0 < i) (hik : i < k) : 0<a i := by
    have := ha 0 i hi hik
    omega
  have hg (i : ℕ) (hi : 3 ≤ i) (hik : i < k) :
      a i ∈ restrictedSumset (((Finset.range k).image a).erase 0) := by
    exact hgen _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩)
      (by have := hp i (by omega) hik; omega)
      (by have := ha 1 i (by omega) hik; omega)
      (by have := ha 2 i (by omega) hik; omega)
  have hbefore (r x : ℕ) (hr : r < k) (hx : x ∈ (Finset.range k).image a)
      (hx0 : 0<x) (hxr : x<a r) : ∃ i, 1 ≤ i ∧ i < r ∧ a i=x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; simp [he, h0] at hx0
    have hir : i < r := by
      by_contra hn
      rcases eq_or_lt_of_le (by omega : r ≤ i) with he | he
      · rw [he] at hxr; omega
      · have := ha r i he hik; omega
    exact ⟨i, by omega, hir, rfl⟩
  have h3 : a 3=a 1+a 2 := generated_third _ _ _ _ (hp 1 (by omega) (by omega))
    (ha 1 2 (by omega) (by omega)) (hg 3 (by omega) (by omega)) (by
      intro x hx hx0 hx3
      obtain ⟨i, hi, hi3, rfl⟩ := hbefore 3 x (by omega) hx hx0 hx3
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl | rfl <;> tauto)
  refine ⟨h3, generated_fourth _ _ _ _ (hp 1 (by omega) (by omega))
    (ha 1 2 (by omega) (by omega)) (hg 4 (by omega) (by omega))
    (by have := ha 3 4 (by omega) (by omega); omega) ?_⟩
  intro x hx hx0 hx4
  obtain ⟨i, hi, hi4, rfl⟩ := hbefore 4 x (by omega) hx hx0 hx4
  have : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl | rfl | rfl <;> simp [h3]

lemma crossing_index (a : ℕ → ℕ) (k K : ℕ) (hK : 10 ≤ K) (hKk : K<k)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h6 : 12 ≤ a 6) (hdense : a K+4 ≤ 2*K) :
    ∃ j, 6 ≤ j ∧ j+4 ≤ K ∧ a j=2*j ∧ a (j+1)=2*j+1 ∧
      (a (j+2)=2*j+2 ∨ a (j+2)=2*j+3) := by
  let S := (Finset.Icc 6 K).filter (fun i => 2*i ≤ a i)
  have hS : S.Nonempty := ⟨6, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h6⟩⟩
  let j := S.max' hS
  have hjS := S.max'_mem hS
  obtain ⟨hjI, hjbig⟩ := Finset.mem_filter.mp hjS
  obtain ⟨hj6, hjK⟩ := Finset.mem_Icc.mp hjI
  change 6 ≤ j at hj6
  change j ≤ K at hjK
  change 2*j ≤ a j at hjbig
  have hgap := sorted_gap a k ha hjK hKk
  have hj4 : j+4 ≤ K := by omega
  have hnext (i : ℕ) (hji : j < i) (hiK : i ≤ K) : a i<2*i := by
    by_contra hn
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩
    have hh := S.le_max' i hiS
    change i ≤ j at hh
    omega
  have hn1 := hnext (j+1) (by omega) (by omega)
  have hn2 := hnext (j+2) (by omega) (by omega)
  have ht1 := ha j (j+1) (by omega) (by omega)
  have ht2 := ha (j+1) (j+2) (by omega) (by omega)
  exact ⟨j, hj6, hj4, by omega, by omega, by omega⟩

lemma sorted_interval (A : Finset ℕ) (a : ℕ → ℕ) (k i j : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (hij : i ≤ j) (hjk : j<k) :
    A.filter (fun x => a i ≤ x ∧ x ≤ a j) = (Finset.Icc i j).image a := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hlo, hhi⟩
    rw [hA] at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hrk := Finset.mem_range.mp hr
    have hir : i ≤ r := by
      by_contra hn
      have := ha r i (by omega) (by omega)
      omega
    have hrj : r ≤ j := by
      by_contra hn
      have := ha j r (by omega) hrk
      omega
    exact ⟨r, ⟨hir, hrj⟩, rfl⟩
  · rintro ⟨r, ⟨hir, hrj⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hA]
      exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
    · rcases eq_or_lt_of_le hir with rfl | hh
      · exact le_rfl
      · exact (ha i r hh (by omega)).le
    · rcases eq_or_lt_of_le hrj with rfl | hh
      · exact le_rfl
      · exact (ha r j hh hjk).le

lemma sorted_prefix (A : Finset ℕ) (a : ℕ → ℕ) (k j : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0) (hj : j<k) :
    A.filter (fun x => x ≤ a j) = (Finset.range (j+1)).image a := by
  have h := sorted_interval A a k 0 j hA ha (by omega) hj
  have he : Finset.Icc 0 j=Finset.range (j+1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  simpa [h0, he] using h

lemma sorted_suffix_card (A : Finset ℕ) (a : ℕ → ℕ) (k i : ℕ)
    (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i<j → j<k → a i<a j) (hi : i < k) :
    (A.filter (fun x => a i ≤ x)).card=k-i := by
  have hmax : ∀ x ∈ A, x ≤ a (k-1) := by
    intro x hx
    rw [hA] at hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hrk := Finset.mem_range.mp hr
    by_cases he : r=k-1
    · rw [he]
    · exact (ha r (k-1) (by omega) (by omega)).le
  have he : A.filter (fun x => a i ≤ x)=A.filter (fun x => a i ≤ x ∧ x ≤ a (k-1)) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2, hmax x h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [he, sorted_interval A a k i (k-1) hA ha (by omega) (by omega),
    sorted_image_card a k _ ha (by intro r hr; have := Finset.mem_Icc.mp hr; omega), Nat.card_Icc]
  omega

lemma restricted_card_three (u v w : ℕ) :
    (restrictedSumset ({u,v,w} : Finset ℕ)).card ≤ 3 := by
  have hs : restrictedSumset ({u,v,w} : Finset ℕ) ⊆ {u+v,u+w,v+w} := by
    intro z hz
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega
  exact (Finset.card_le_card hs).trans (by
    have h1 := Finset.card_insert_le (u+v) ({u+w,v+w} : Finset ℕ)
    have h2 := Finset.card_le_two (a := u+w) (b := v+w)
    omega)

lemma restricted_card_four (u v w z : ℕ) :
    (restrictedSumset ({u,v,w,z} : Finset ℕ)).card ≤ 6 := by
  have hs : restrictedSumset ({u,v,w,z} : Finset ℕ) ⊆ {u+v,u+w,u+z,v+w,v+z,w+z} := by
    intro t ht
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  exact (Finset.card_le_card hs).trans (by
    calc
      _ ≤ 1+({u+w,u+z,v+w,v+z,w+z} : Finset ℕ).card := by simpa [Nat.add_comm] using Finset.card_insert_le (u+v) ({u+w,u+z,v+w,v+z,w+z} : Finset ℕ)
      _ ≤ 1+(1+({u+z,v+w,v+z,w+z} : Finset ℕ).card) := by have := Finset.card_insert_le (u+w) ({u+z,v+w,v+z,w+z} : Finset ℕ); omega
      _ ≤ 6 := by
        have h1 := Finset.card_insert_le (u+z) ({v+w,v+z,w+z} : Finset ℕ)
        have h2 := Finset.card_insert_le (v+w) ({v+z,w+z} : Finset ℕ)
        have h3 := Finset.card_le_two (a := v+z) (b := w+z)
        omega)

lemma opposite_dense_index (A : Finset ℕ) (a : ℕ → ℕ) (k l x y : ℕ)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hx : x=l-a (k-2)) (hy : y=l-a (k-3))
    (hgen : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ x → z ≠ y →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (htail : l-y+10 ≤ 2*k ∨ l-x-y+12 ≤ 2*k) :
    ∃ K, (K=k-3 ∨ K=k-4) ∧ 10 ≤ K ∧ K < k ∧ a K+4 ≤ 2*K := by
  have hbound (i : ℕ) (hi : i < k) : a i ≤ l := by
    by_cases he : i=k-1
    · simpa [he] using hl.le
    · have := ha i (k-1) (by omega) (by omega); omega
  let b := fun i => l-a (k-1-i)
  have hb : ∀ i j, i < j → j < k → b i < b j := sorted_reflection_strict a k l ha hbound
  have hb0 : b 0=0 := by simp [b, hl]
  have hb1 : b 1=x := by dsimp [b]; rw [show k-1-1=k-2 by omega]; omega
  have hb2 : b 2=y := by dsimp [b]; rw [show k-1-2=k-3 by omega]; omega
  have hbA : (Finset.range k).image b=A.image (fun t => l-t) := by
    rw [hA, sorted_reflection]
  have hbgen : ∀ z ∈ (Finset.range k).image b, z ≠ 0 → z ≠ b 1 → z ≠ b 2 →
      z ∈ restrictedSumset (((Finset.range k).image b).erase 0) := by
    simpa only [hbA, hb1, hb2] using hgen
  have hb3 := (sorted_initial_forms b k (by omega) hb hb0 hbgen).1
  rw [hb1, hb2] at hb3
  have hthird : l-a (k-4)=x+y := by
    simpa only [b, show k-1-3=k-4 by omega] using hb3
  rcases htail with ht | ht
  · refine ⟨k-3, Or.inl rfl, by omega, by omega, ?_⟩
    have := hbound (k-3) (by omega)
    omega
  · refine ⟨k-4, Or.inr rfl, by omega, by omega, ?_⟩
    have := hbound (k-4) (by omega)
    omega

lemma singleton_boundary_odd (P : Finset ℕ) (p d : ℕ) (hp : 9 ≤ p)
    (hcard : P.card=p) (h0 : 0 ∈ P) (hd : d ∈ P) (hb : ∀ z ∈ P, z ≤ d)
    (h1 : 1 ∉ P) (hlast : 2*p-6 ∈ P ∧ 2*p-5 ∈ P)
    (hdiam : d=2*p-4 ∨ d=2*p-3) (heq : (restrictedSumset P).card=3*p-7) :
    d=2*p-3 := by
  rcases hdiam with hde | hdo
  · exfalso
    let X := P.image (fun z => d-z)
    have hXcard : X.card=P.card := reflect_card P d hb
    have hXb : ∀ z ∈ X, z ≤ d := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      omega
    have hX0 : 0 ∈ X := Finset.mem_image.mpr ⟨d, hd, by omega⟩
    have hX1 : 1 ∈ X := Finset.mem_image.mpr ⟨2*p-5, hlast.2, by omega⟩
    have hX2 : 2 ∈ X := Finset.mem_image.mpr ⟨2*p-6, hlast.1, by omega⟩
    have hXd : d ∈ X := Finset.mem_image.mpr ⟨0, h0, by omega⟩
    have hXgap : d-1 ∉ X := by
      intro hx
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
      have := hb z hz
      have : z=1 := by omega
      exact h1 (this ▸ hz)
    have hstrict := strict_even_boundary X d (by omega) (by omega) hX0 hX1 hX2 hXd hXgap hXb
    have hrc := reflect_sum_card P d hb
    change (restrictedSumset X).card=(restrictedSumset P).card at hrc
    omega
  · exact hdo

lemma crossing_equality (A : Finset ℕ) (a : ℕ → ℕ) (k l j : ℕ)
    (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card ≤ 3*k-8)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hj : 6 ≤ j) (hjk : j+7 ≤ k) (hc0 : a j=2*j) (hc1 : a (j+1)=2*j+1)
    (hc2 : a (j+2)=2*j+2 ∨ a (j+2)=2*j+3) :
    let P := A.filter (fun z => z ≤ a (j+2))
    P.card=j+3 ∧ P.gcd id=1 ∧
    (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
    (restrictedSumset P).card=3*(j+3)-7 := by
  classical
  let P := A.filter (fun z => z ≤ a (j+2))
  have hmem (i : ℕ) (hi : i < k) : a i ∈ A := by
    rw [hA]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have h0A : 0 ∈ A := by simpa [h0] using hmem 0 (by omega)
  have hlA : l ∈ A := by simpa [hl] using hmem (k-1) (by omega)
  have hbound : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    by_cases he : i=k-1
    · simpa [he] using hl.le
    · have := ha i (k-1) (by omega) (by omega); omega
  have hPc : P.card=j+3 := by
    dsimp [P]
    rw [sorted_prefix A a k (j+2) hA ha h0 (by omega),
      sorted_image_card a k _ ha (by intro i hi; have := Finset.mem_range.mp hi; omega), Finset.card_range]
  have hPg : P.gcd id=1 := by
    rw [generated_prefix_gcd A (a 1) (a 2) (a (j+2)) (hmem 1 (by omega)) (hmem 2 (by omega))
      (ha 1 (j+2) (by omega) (by omega)).le (ha 2 (j+2) (by omega) (by omega)).le hgen, hg]
  have hP0 : 0 ∈ P := Finset.mem_filter.mpr ⟨h0A, Nat.zero_le _⟩
  have hPd : a (j+2) ∈ P := Finset.mem_filter.mpr ⟨hmem (j+2) (by omega), le_rfl⟩
  have hPb : ∀ z ∈ P, z ≤ a (j+2) := fun z hz => (Finset.mem_filter.mp hz).2
  have hPlow := hH2 P (a (j+2)) (by omega) hP0 hPd hPb hPg (by omega) (by omega)
  have hPgen := generated_prefix A (a 1) (a 2) (a (j+2)) hgen
  refine ⟨hPc, hPg, hPgen, ?_⟩
  change (restrictedSumset P).card=3*(j+3)-7
  suffices hupper : (restrictedSumset P).card ≤ 3*(j+3)-7 by omega
  by_contra hn
  have hstrong : 3*(j+3)-6 ≤ (restrictedSumset P).card := by omega
  let i := if k-j=7 then j-1 else j
  have hi : i=j ∨ i=j-1 ∧ k-j=7 := by dsimp [i]; split_ifs <;> omega
  have hik : i < k := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hji : i ≤ j := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hi2 : 2 ≤ i := by rcases hi with hi | ⟨hi, _⟩ <;> omega
  have hq8 : 8 ≤ k-i := by dsimp [i]; split_ifs <;> omega
  have hqk : k-i < k := by omega
  let Q := A.filter (fun z => a i ≤ z)
  let T := Q.image (fun z => z-a i)
  have hQc : Q.card=k-i := sorted_suffix_card A a k i hA ha hik
  have hQmin : ∀ z ∈ Q, a i ≤ z := fun z hz => (Finset.mem_filter.mp hz).2
  have hTc : T.card=Q.card := normalize_card Q (a i) hQmin
  have hQT : (restrictedSumset T).card=(restrictedSumset Q).card := normalize_sum_card Q (a i) hQmin
  have hTi : 0 ∈ T := Finset.mem_image.mpr ⟨a i, Finset.mem_filter.mpr ⟨hmem i hik, le_rfl⟩, by omega⟩
  have hTd : l-a i ∈ T := Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hlA, hbound _ (hmem i hik)⟩, rfl⟩
  have hTb : ∀ z ∈ T, z ≤ l-a i := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have hb := hbound t (Finset.mem_filter.mp ht).1
    omega
  have hRg : T.gcd id=1 := generated_suffix_gcd A l (a i) (l-a (k-2)) (l-a (k-3))
    h0A hlA (hmem i hik) hbound hg
    (Finset.mem_image.mpr ⟨a (k-2), hmem _ (by omega), rfl⟩)
    (Finset.mem_image.mpr ⟨a (k-3), hmem _ (by omega), rfl⟩)
    (by have := ha i (k-2) (by omega) (by omega); omega)
    (by have := ha i (k-3) (by omega) (by omega); omega) hgenR
  have hTdiam : 2*T.card ≤ l-a i+5 := by
    rw [hTc, hQc]
    rcases hi with he | ⟨he, hq⟩
    · rw [he, hc0]; omega
    · have hprev := ha (j-1) j (by omega) (by omega)
      rw [he]; omega
  have hQlow : 3*(k-i)-7 ≤ (restrictedSumset Q).card := by
    have hh := usable_induction k hH1 hH2 hH3 SmallerH4 T (l-a i)
      (by omega) (by omega) hTi hTd hTb hRg hTdiam
    omega
  let I := A.filter (fun z => a i ≤ z ∧ z ≤ a (j+2))
  have hIe : I=(Finset.Icc i (j+2)).image a := sorted_interval A a k i (j+2) hA ha (by omega) (by omega)
  have hIbound : (restrictedSumset I).card ≤ 3*(j+3-i)-6 := by
    rcases hi with he | ⟨he, hq⟩
    · have heI : I={a j,a (j+1),a (j+2)} := by
        rw [hIe, he]
        ext z
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨r, ⟨hr1,hr2⟩, rfl⟩
          have : r=j ∨ r=j+1 ∨ r=j+2 := by omega
          rcases this with rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨j, by omega, rfl⟩
          · exact ⟨j+1, by omega, rfl⟩
          · exact ⟨j+2, by omega, rfl⟩
      rw [heI]
      have := restricted_card_three (a j) (a (j+1)) (a (j+2))
      omega
    · have heI : I={a (j-1),a j,a (j+1),a (j+2)} := by
        rw [hIe, he]
        ext z
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨r, ⟨hr1,hr2⟩, rfl⟩
          have : r=j-1 ∨ r=j ∨ r=j+1 ∨ r=j+2 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨j-1, by omega, rfl⟩
          · exact ⟨j, by omega, rfl⟩
          · exact ⟨j+1, by omega, rfl⟩
          · exact ⟨j+2, by omega, rfl⟩
      rw [heI]
      have := restricted_card_four (a (j-1)) (a j) (a (j+1)) (a (j+2))
      omega
  have hover := overlap_count A (a i) (a (j+2))
  change (restrictedSumset P).card+(restrictedSumset Q).card ≤
    (restrictedSumset A).card+(restrictedSumset I).card at hover
  omega

lemma two_orientation_crossing (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ)
    (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (hk : 14 ≤ k) (hA : A=(Finset.range k).image a)
    (ha : ∀ i j, i < j → j < k → a i < a j) (h0 : a 0=0) (hl : a (k-1)=l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card ≤ 3*k-8)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hy : 6 ≤ a 2) (hseed : a 1=1 → 8 ≤ a 2)
    (htail : l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) :
    ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3) := by
  classical
  have hfirst : 0 < a 1 := by have := ha 0 1 (by omega) (by omega); omega
  have hforms := sorted_initial_forms a k (by omega) ha h0 (by simpa only [← hA] using hgen)
  have h4 : 10 ≤ a 4 := by
    by_cases hx : a 1=1
    · have := hseed hx
      rcases hforms.2 with h | h <;> omega
    · rcases hforms.2 with h | h <;> omega
  have h6 : 12 ≤ a 6 := by
    have := sorted_gap a k ha (show 4 ≤ 6 by omega) (by omega)
    omega
  obtain ⟨K, hK, hK10, hKk, hdense⟩ := opposite_dense_index A a k l
    (l-a (k-2)) (l-a (k-3)) hk hA ha h0 hl rfl rfl hgenR htail
  obtain ⟨j, hj6, hjK, hj0, hj1, hj2⟩ := crossing_index a k K hK10 hKk ha h6 hdense
  have hjk : j+7 ≤ k := by rcases hK with h | h <;> omega
  obtain ⟨hPc, hPg, hPgen, hPeq⟩ := crossing_equality A a k l j hH1 hH2 hH3 SmallerH4
    hk hA ha h0 hl hg hdiam hbad hgen hgenR hj6 hjk hj0 hj1 hj2
  refine ⟨K, j, j+3, hK, hj6, hjK, rfl, by omega, by omega, ?_⟩
  let P := A.filter (fun z => z ≤ a (j+2))
  change P=(Finset.range (j+3)).image a ∧ _
  refine ⟨?_, hPc, hPg, hPgen, by omega, by omega, by omega, hPeq, ?_⟩
  · exact sorted_prefix A a k (j+2) hA ha h0 (by omega)
  · intro hsingleton
    have hmem (i : ℕ) (hi : i < k) : a i ∈ A := by
      rw [hA]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hxne : a 1 ≠ 1 := fun he => hsingleton (he ▸ hmem 1 (by omega))
    refine ⟨by omega, ?_⟩
    apply singleton_boundary_odd P (j+3) (a (j+2)) (by omega) hPc
      (Finset.mem_filter.mpr ⟨by simpa [h0] using hmem 0 (by omega), Nat.zero_le _⟩)
      (Finset.mem_filter.mpr ⟨hmem (j+2) (by omega), le_rfl⟩)
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun hz => hsingleton (Finset.mem_filter.mp hz).1) ?_ (by omega) hPeq
    constructor
    · have hmemj : a j ∈ P := Finset.mem_filter.mpr
        ⟨hmem j (by omega), (ha j (j+2) (by omega) (by omega)).le⟩
      convert hmemj using 1 <;> omega
    · have hmemj : a (j+1) ∈ P := Finset.mem_filter.mpr
        ⟨hmem (j+1) (by omega), (ha (j+1) (j+2) (by omega) (by omega)).le⟩
      convert hmemj using 1 <;> omega

end H4Crossing

end CrossingPart

/-! ## The least counterexample argument (Theorem 45 for `k ≥ 14`) -/

namespace MainPart

namespace H4Basic

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R1

private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  aesop

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

-- Increasing-pair list implementation, with duplicate sums removed by toFinset.
private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      t + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, Finset.card_image_of_injective _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [Nat.add_sub_of_le (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact Finset.mem_image.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      l-b, Finset.mem_image.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hdl := Finset.gcd_dvd hlR (f := id)
    have hda := Finset.gcd_dvd haR (f := id)
    have hh := Nat.dvd_sub hdl hda
    simpa only [id_eq, Nat.sub_sub_self (hA a ha)] using hh
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.dvd_sub (Finset.gcd_dvd hl (f := id)) (Finset.gcd_dvd hb (f := id))

-- Lemma 2.
private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases Finset.mem_insert.mp ha with hat | haA
    · subst a
      have hbA := (Finset.mem_insert.mp hb).resolve_left hn.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hbA,rfl⟩)
    · rcases Finset.mem_insert.mp hb with hbt | hbA
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,haA,by omega⟩)
      · exact Finset.mem_union_left _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact restricted_mono (Finset.subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact add_mem_restrictedSumset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem ha)
        (fun he => ht (he ▸ ha))

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase ht] at he
  rw [he]
  exact Finset.union_sdiff_self_eq_union.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun s hs ht => (Finset.mem_sdiff.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [Nat.zero_add, Finset.image_id'] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := Finset.card_le_card (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [Finset.card_pair hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := Finset.card_pair hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨ha0,ha⟩,hh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := Finset.mem_sdiff.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (Finset.mem_of_mem_erase haP)
        (Finset.ne_of_mem_erase haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

private lemma reflect_erase (A : Finset ℕ) (l t : ℕ) (hA : ∀ a ∈ A, a ≤ l) (ht : t ≤ l) :
    (A.image (fun a => l-a)).erase (l-t) = (A.erase t).image (fun a => l-a) := by
  ext s
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne,a,ha,rfl⟩
    exact ⟨a,⟨by intro hh; subst a; exact hne rfl,ha⟩,rfl⟩
  · rintro ⟨a,⟨hne,ha⟩,rfl⟩
    refine ⟨?_,a,ha,rfl⟩
    have := hA a ha
    omega

private lemma reflection_exposure (A : Finset ℕ) (l : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hc := left_count _ h0R
  have hd := endpoint_count A l hl
  have he := reflect_erase A l l hA (by omega)
  simp only [Nat.sub_self] at he
  have hcs : (restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      (restrictedSumset (A.erase l)).card := by
    rw [he, reflect_sum_card (A.erase l) l (fun a ha => hA a (Finset.mem_of_mem_erase ha))]
  rw [hcs, reflect_sum_card A l hA] at hc
  omega

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x :=
    Finset.gcd_dvd (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := Finset.mem_erase.mpr ⟨ha0,ha⟩
        have hh := Nat.dvd_add h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, Nat.add_sub_of_le hm] using hh)
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply Finset.disjoint_left.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [Nat.add_mod x x d, Nat.add_mod a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [Nat.add_mod] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [Nat.mod_eq_sub_mod hr, Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := Finset.card_erase_of_mem h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h0] at he
    simpa only [Nat.zero_add, Finset.image_id'] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis]
  omega

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := Finset.dvd_gcd_iff.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact Finset.gcd_dvd (Finset.mem_erase.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := Nat.eq_one_of_dvd_one hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp ht
    have haD : d ∣ a := Finset.gcd_dvd ha (f := id)
    have hbD : d ∣ b := Finset.gcd_dvd hb (f := id)
    have hcD : d ∣ c := Finset.gcd_dvd hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact Nat.dvd_add haD hbD
    exact hnd (by simpa using Nat.dvd_sub hsD hcD)
  have hc : Q.card = A.card-1 := Finset.card_erase_of_mem hl
  have hu := restricted_insert Q l (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_right_injective l)]
  omega

-- Lemma 4. The permitted H3 dependency is explicit.
private lemma reflection_h3 (hH3 : OMA.R_arxiv_2608_04760_R1.H3) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := Finset.mem_image.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

-- Lemma 6. Positivity makes every generating pair strictly earlier.
private lemma generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := Finset.ne_of_mem_erase ha
  exact ⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,by omega,hab,by omega,he⟩

private lemma generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

private lemma generated_prefix (A : Finset ℕ) (x y t : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A.filter (fun a => a ≤ t), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.filter (fun a => a ≤ t)).erase 0) := by
  intro a ha ha0 hax hay
  obtain ⟨haA,hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a haA ha0 hax hay)
  exact mem_restricted.mpr ⟨b,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩,
    c,Finset.mem_erase.mpr ⟨by omega,Finset.mem_filter.mpr ⟨hc,by omega⟩⟩,by omega,he⟩

private lemma generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Finset.gcd_dvd hx (f := id)) (Finset.gcd_dvd hy (f := id))
  · apply Finset.dvd_gcd_iff.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)

private lemma generated_prefix_gcd (A : Finset ℕ) (x y t : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxt : x ≤ t) (hyt : y ≤ t)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    (A.filter (fun a => a ≤ t)).gcd id = A.gcd id := by
  rw [generated_gcd A x y hx hy hgen]
  exact generated_gcd _ x y (Finset.mem_filter.mpr ⟨hx,hxt⟩)
    (Finset.mem_filter.mpr ⟨hy,hyt⟩) (generated_prefix A x y t hgen)

private lemma generated_deletion_gcd (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ A) (hthird : x+y ∈ A) (hseed : Nat.gcd x y = 1) :
    ((A.erase 0).image (fun a => a-x)).gcd id = 1 := by
  apply Nat.eq_one_of_dvd_one
  let d := ((A.erase 0).image (fun a => a-x)).gcd id
  have hdy : d ∣ y := by
    have hm : x+y-x ∈ (A.erase 0).image (fun a => a-x) :=
      Finset.mem_image.mpr ⟨x+y,Finset.mem_erase.mpr ⟨by omega,hthird⟩,rfl⟩
    simpa using (Finset.gcd_dvd hm (f := id))
  have hdiff : d ∣ y-x := Finset.gcd_dvd
    (Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hy⟩,rfl⟩) (f := id)
  have hdx : d ∣ x := by
    have hh := Nat.dvd_sub hdy hdiff
    simpa [Nat.sub_sub_self (Nat.le_of_lt hxy)] using hh
  have hh := Nat.dvd_gcd hdx hdy
  rwa [hseed] at hh

private lemma normalized_reflected_gcd (T : Finset ℕ) (t l : ℕ) (ht : t ∈ T) (hl : l ∈ T)
    (hb : ∀ a ∈ T, t ≤ a ∧ a ≤ l) :
    (T.image (fun a => a-t)).gcd id = (T.image (fun a => l-a)).gcd id := by
  have htl := (hb t ht).2
  have h0 : 0 ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨t,ht,by omega⟩
  have hL : l-t ∈ T.image (fun a => a-t) := Finset.mem_image.mpr ⟨l,hl,rfl⟩
  have hbound : ∀ a ∈ T.image (fun a => a-t), a ≤ l-t := by
    intro a ha
    obtain ⟨b,hbT,rfl⟩ := Finset.mem_image.mp ha
    have := hb b hbT
    omega
  have he : (T.image (fun a => a-t)).image (fun a => l-t-a) = T.image (fun a => l-a) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    dsimp
    have := hb a ha
    omega
  have hh := reflect_gcd _ (l-t) h0 hL hbound
  rw [he] at hh
  exact hh.symm

private lemma generated_suffix_gcd (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id = 1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hxt : x ≤ l-t) (hyt : y ≤ l-t)
    (hgen : ∀ a ∈ A.image (fun a => l-a), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.image (fun a => l-a)).erase 0)) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id = 1 := by
  have htl := hb t ht
  rw [normalized_reflected_gcd _ t l (Finset.mem_filter.mpr ⟨ht,by omega⟩)
    (Finset.mem_filter.mpr ⟨hl,htl⟩) (by
      intro a ha
      obtain ⟨ha,hlo⟩ := Finset.mem_filter.mp ha
      exact ⟨hlo,hb a ha⟩)]
  have he : (A.filter (fun a => t ≤ a)).image (fun a => l-a) =
      (A.image (fun a => l-a)).filter (fun a => a ≤ l-t) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨b,⟨hbA,hbt⟩,rfl⟩
      exact ⟨⟨b,hbA,rfl⟩,by omega⟩
    · rintro ⟨⟨b,hbA,rfl⟩,hbt⟩
      have := hb b hbA
      exact ⟨b,⟨hbA,by omega⟩,rfl⟩
  rw [he, generated_prefix_gcd _ x y (l-t) hx hy hxt hyt hgen,
    reflect_gcd A l h0 hl hb, hg]

-- Lemma 5.
private lemma sorted_image_card (a : ℕ → ℕ) (k : ℕ) (S : Finset ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hS : ∀ i ∈ S, i < k) :
    (S.image a).card=S.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with hh | hh | hh
  · have := ha i j hh (hS j hj); omega
  · exact hh
  · have := ha j i hh (hS i hi); omega

private lemma sorted_reflection (a : ℕ → ℕ) (k l : ℕ) :
    ((Finset.range k).image a).image (fun x => l-x) =
      (Finset.range k).image (fun i => l-a (k-1-i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by omega),?_⟩
    have he : k-1-(k-1-i)=i := by omega
    rw [he]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨a (k-1-i),Finset.mem_image.mpr
      ⟨k-1-i,Finset.mem_range.mpr (by omega),rfl⟩,rfl⟩

private lemma sorted_reflection_strict (a : ℕ → ℕ) (k l : ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hb : ∀ i, i < k → a i ≤ l) :
    ∀ i j, i < j → j < k → l-a (k-1-i) < l-a (k-1-j) := by
  intro i j hij hj
  have hh := ha (k-1-j) (k-1-i) (by omega) (by omega)
  have hh' := hb (k-1-i) (by omega)
  omega

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs <;> subst s
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := Finset.card_le_card (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := Finset.card_pair (by omega)
  omega

private lemma second_deletion_identity (A : Finset ℕ) (x y : ℕ) (hxy : x ≤ y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (((A.erase 0).image (fun a => a-x)).erase 0).image (fun b => b-(y-x)) =
      ((A.erase 0).erase x).image (fun a => a-y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
    have hb0 := Finset.ne_of_mem_erase hb
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hb)
    have hax := hmin a ha
    have han : a ≠ x := by omega
    have hay := hnext a ha han
    exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr ⟨han,ha⟩,by omega⟩
  · intro hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    have han := Finset.ne_of_mem_erase ha
    have haP := Finset.mem_of_mem_erase ha
    have hax := hmin a haP
    have hay := hnext a haP han
    exact Finset.mem_image.mpr ⟨a-x,Finset.mem_erase.mpr
      ⟨by omega,Finset.mem_image.mpr ⟨a,haP,rfl⟩⟩,by omega⟩

private lemma suffix_gcd_of_right_exposure (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l) (hg : A.gcd id=1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hx0 : 0 < x) (hxy : x < y) (hyt : y ≤ l-t)
    (hmin : ∀ a ∈ (A.image (fun a => l-a)).erase 0, x ≤ a)
    (hnext : ∀ a ∈ (A.image (fun a => l-a)).erase 0, a ≠ x → y ≤ a)
    (he : ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id=1 := by
  have hleft : ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card=2 := by
    rw [reflection_exposure A l hl hb,he]
  have hgen := (left_generated_iff (A.image (fun a => l-a)) x y hx hy hx0 hxy hmin hnext).mp hleft
  exact generated_suffix_gcd A l t x y h0 hl ht hb hg hx hy (by omega) hyt hgen

end H4Basic

namespace H4Families

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic

private lemma progression_injective (x y : ℕ) (hy : 0 < y) :
    Function.Injective (fun i : ℕ => x+i*y) := by
  intro i j he
  dsimp at he
  exact Nat.eq_of_mul_eq_mul_right hy (by omega)

private lemma progression_residue (x y i : ℕ) : (x+i*y)%y=x%y := by
  simp [Nat.add_mod]

private lemma distinct_index_sum (m t : ℕ) (ht : 1 ≤ t) (htm : t+1 ≤ 2*m) :
    ∃ i ≤ m, ∃ j ≤ m, i ≠ j ∧ i+j=t := by
  by_cases h : t ≤ m
  · exact ⟨0,by omega,t,h,by omega,by omega⟩
  · exact ⟨t-m,by omega,m,by omega,by omega,by omega⟩

private lemma restricted_progression (m x y : ℕ) (hy : 0 < y) :
    restrictedSumset ((Finset.range (m+1)).image (fun i => x+i*y)) =
      (Finset.Icc 1 (2*m-1)).image (fun t => 2*x+t*y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hi := Finset.mem_range.mp hi
    have hj := Finset.mem_range.mp hj
    have hij : i ≠ j := fun hh => hn (congrArg (fun t => x+t*y) hh)
    exact Finset.mem_image.mpr ⟨i+j,Finset.mem_Icc.mpr (by omega),by nlinarith [he]⟩
  · intro hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ht1,htm⟩ := Finset.mem_Icc.mp ht
    obtain ⟨i,hi,j,hj,hij,he⟩ := distinct_index_sum m t ht1 (by omega)
    exact mem_restricted.mpr
      ⟨x+i*y,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
       x+j*y,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,
       fun hh => hij (progression_injective x y hy hh),by nlinarith [he]⟩

private lemma progression_step_union (m x y : ℕ) :
    (Finset.range (m+1)).image (fun i => x+i*y) ∪
      ((Finset.range (m+1)).image (fun i => x+i*y)).image (fun a => y+a) =
      (Finset.range (m+2)).image (fun i => x+i*y) := by
  ext s
  constructor
  · intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),by ring⟩
  · intro hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    have hi := Finset.mem_range.mp hi
    by_cases h : i ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · have he : i=m+1 := by omega
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨x+m*y,Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
      rw [he]
      ring

private lemma restricted_two_insert (P : Finset ℕ) (x y : ℕ)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : x ≠ y) :
    restrictedSumset (insert x (insert y P)) =
      (restrictedSumset P ∪ P.image (fun a => x+a)) ∪
      (P.image (fun a => y+a) ∪ {x+y}) := by
  rw [restricted_insert _ x (by simp [hx,hxy]),restricted_insert _ y hy,Finset.image_insert]
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

-- Lemma 7, parameterized by the last progression index m=k-3.
private lemma family_one (m x y : ℕ) (hm : 2 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))).card=m+3 ∧
    (restrictedSumset (insert 0 (insert y
      ((Finset.range (m+1)).image (fun i => x+i*y))))).card=3*m+2 := by
  let P := (Finset.range (m+1)).image (fun i => x+i*y)
  let T := (Finset.range (m+2)).image (fun i => x+i*y)
  let U := (Finset.Icc 1 (2*m-1)).image (fun i => 2*x+i*y)
  have hy : 0 < y := by omega
  have h0P : 0 ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    omega
  have hyP : y ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have he' := congrArg (fun a => a%y) he
    rw [progression_residue, Nat.mod_self, Nat.mod_eq_of_lt hxy] at he'
    omega
  have hPcard : P.card=m+1 := by
    rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
  constructor
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,h0P⟩),Finset.card_insert_of_notMem hyP,hPcard]
  · have hset : restrictedSumset (insert 0 (insert y P)) = (T ∪ U) ∪ {y} := by
      rw [restricted_two_insert P 0 y h0P hyP (by omega), restricted_progression m x y hy]
      have he := progression_step_union m x y
      change P ∪ P.image (fun a => y+a) = T at he
      simp only [Nat.zero_add,Finset.image_id']
      rw [← he]
      ext s
      simp only [Finset.mem_union,Finset.mem_singleton]
      tauto
    have hdTU : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,progression_residue] at he'
      have hxmod := Nat.mod_eq_of_lt hxy
      rw [hxmod] at he'
      by_cases hh : 2*x < y
      · rw [Nat.mod_eq_of_lt hh] at he'; omega
      · have hle : y ≤ 2*x := by omega
        rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (by omega)] at he'
        omega
    have hyT : y ∉ T := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,Nat.mod_self,Nat.mod_eq_of_lt hxy] at he'
      omega
    have hyU : y ∉ U := by
      intro hh
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
      have hi := (Finset.mem_Icc.mp hi).1
      nlinarith
    have hd : Disjoint (T ∪ U) {y} := by
      simp only [Finset.disjoint_singleton_right,Finset.mem_union]
      tauto
    change (restrictedSumset (insert 0 (insert y P))).card=3*m+2
    rw [hset,Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hdTU]
    have hT : T.card=m+2 := by
      rw [Finset.card_image_of_injective _ (progression_injective x y hy),Finset.card_range]
    have hU : U.card=2*m-1 := by
      rw [Finset.card_image_of_injective _ (progression_injective (2*x) y hy),Nat.card_Icc]
      omega
    rw [hT,hU,Finset.card_singleton]
    omega

private lemma double_residue_ne (x y : ℕ) (hx : 0 < x) (hxy : x < y) : (2*x)%y ≠ x := by
  intro he
  by_cases hh : 2*x < y
  · rw [Nat.mod_eq_of_lt hh] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : y ≤ 2*x),Nat.mod_eq_of_lt (by omega)] at he
    omega

private lemma residue_representation (a x y : ℕ) (he : a%y=x) : a=x+(a/y)*y := by
  have hh := Nat.mod_add_div a y
  rw [he] at hh
  nlinarith

private lemma regular_predecessor (A : Finset ℕ) (x y i : ℕ) (hx : 0 < x) (hxy : x < y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x)
    (hi : x+(i+1)*y ∈ A) : x+i*y ∈ A := by
  have hy : 0 < y := by omega
  have hiy : x+(i+1)*y ≠ y := by nlinarith
  obtain ⟨a,ha,b,hb,ha0,hab,hbt,he⟩ := generated_pair_earlier A
    (hgen _ hi (by nlinarith) (by nlinarith) hiy)
  by_cases hay : a=y
  · have hb' : b=x+i*y := by nlinarith [he]
    exact hb' ▸ hb
  by_cases hby : b=y
  · have ha' : a=x+i*y := by nlinarith [he]
    exact ha' ▸ ha
  have ham := hregular a ha (by omega) hay
  have hbm := hregular b hb (by omega) hby
  have hh := congrArg (fun a => a%y) he
  rw [Nat.add_mod a b y,ham,hbm,progression_residue,Nat.mod_eq_of_lt hxy] at hh
  have hdouble : (2*x)%y=x := by
    have he : 2*x=x+x := by omega
    rwa [he]
  exact False.elim (double_residue_ne x y hx hxy hdouble)

private lemma regular_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hyA : y ∈ A) (hfourth : x+2*y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x) :
    ∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y))) := by
  have hne : A.Nonempty := ⟨0,h0⟩
  let l := A.max' hne
  have hl : l ∈ A := Finset.max'_mem _ hne
  have hbound : ∀ a ∈ A, a ≤ l := fun a ha => Finset.le_max' _ a ha
  have hlarge := hbound (x+2*y) hfourth
  have hlreg := hregular l hl (by omega) (by omega)
  let m := l/y
  have hlrep : l=x+m*y := residue_representation l x y hlreg
  have hm : 2 ≤ m := by nlinarith
  have hdown : ∀ j, j ≤ m → x+(m-j)*y ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using (hlrep ▸ hl)
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have he : m-j=(m-(j+1))+1 := by omega
      rw [he] at hh
      exact regular_predecessor A x y (m-(j+1)) hx hxy hgen hregular hh
  refine ⟨m,hm,?_⟩
  ext a
  constructor
  · intro ha
    by_cases ha0 : a=0
    · exact Finset.mem_insert.mpr (Or.inl ha0)
    by_cases hay : a=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hay))
    have har := residue_representation a x y (hregular a ha ha0 hay)
    have hal := hbound a ha
    have hi : a/y ≤ m := by nlinarith
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨a/y,Finset.mem_range.mpr (by omega),har.symm⟩))
  · intro ha
    rcases Finset.mem_insert.mp ha with ha0 | ha
    · simpa [ha0] using h0
    rcases Finset.mem_insert.mp ha with hay | ha
    · simpa [hay] using hyA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hi := Finset.mem_range.mp hi
    have hh := hdown (m-i) (by omega)
    simpa only [Nat.sub_sub_self (by omega : i ≤ m)] using hh

private lemma coprime_not_double (x y : ℕ) (hcop : Nat.gcd x y=1) (hne : x ≠ 1 ∨ y ≠ 2) : y ≠ 2*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (by rw [he]; exact dvd_mul_left x 2)
  rw [hcop] at hd
  have hx : x=1 := Nat.eq_one_of_dvd_one hd
  rcases hne with h | h <;> omega

-- Lemma 8, stated through the first five values of the normalized set.
private lemma four_exposed_or_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (hne : x ≠ 1 ∨ y ≠ 2) :
    (∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((Finset.range (m+1)).image (fun i => x+i*y)))) ∨
    4 ≤ (((A.erase 0).image (fun a => a-x)).erase 0 \
      restrictedSumset (((A.erase 0).image (fun a => a-x)).erase 0)).card := by
  have hy : 0 < y := by omega
  have hcop : Nat.gcd x y=1 := by rw [← generated_gcd A x y hxA hyA hgen,hg]
  have hnd := coprime_not_double x y hcop hne
  by_cases hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x
  · exact Or.inl (regular_family A x y hx hxy h0 hyA hfourth hgen hregular)
  right
  push Not at hregular
  obtain ⟨w,hw,hw0,hwy,hwm⟩ := hregular
  let D := A.filter (fun a => a ≠ 0 ∧ a ≠ y ∧ a%y ≠ x)
  have hD : D.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw0,hwy,hwm⟩⟩
  let z := D.min' hD
  have hzD : z ∈ D := Finset.min'_mem _ hD
  obtain ⟨hzA,hz0,hzy,hzm⟩ := Finset.mem_filter.mp hzD
  have hzx : z ≠ x := by intro he; exact hzm (by rw [he,Nat.mod_eq_of_lt hxy])
  have hreg (a : ℕ) (ha : a ∈ A) (haz : a < z) (ha0 : a ≠ 0) (hay : a ≠ y) : a%y=x := by
    by_contra hh
    have hd : a ∈ D := Finset.mem_filter.mpr ⟨ha,ha0,hay,hh⟩
    have hh := Finset.min'_le _ a hd
    change z ≤ a at hh
    omega
  have hzbig : x+2*y < z := by
    by_contra hn
    have hzle : z ≤ x+2*y := by omega
    by_cases he : z=x+2*y
    · exact hzm (by rw [he,progression_residue,Nat.mod_eq_of_lt hxy])
    · rcases hprefix z hzA (by omega) with hh | hh | hh | hh
      · exact hz0 hh
      · exact hzx hh
      · exact hzy hh
      · exact hzm (by rw [hh]; simpa using (progression_residue x y 1).trans (Nat.mod_eq_of_lt hxy))
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A (hgen z hzA hz0 hzx hzy)
  have hay : a ≠ y := by
    intro hh
    have hby : b ≠ y := by omega
    have hbm := hreg b hb hbz (by omega) hby
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,hbm]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have hby : b ≠ y := by
    intro hh
    have ham := hreg a ha (by omega) (by omega) (by omega)
    have hzm' : z%y=x := by rw [← he,hh,Nat.add_mod,Nat.mod_self,ham]; simp [Nat.mod_eq_of_lt hxy]
    exact hzm hzm'
  have har := residue_representation a x y (hreg a ha (by omega) (by omega) hay)
  have hbr := residue_representation b x y (hreg b hb hbz (by omega) hby)
  have hzrep : z-x=x+(a/y+b/y)*y := by
    have hh : z=2*x+(a/y+b/y)*y := by nlinarith [he]
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hminA (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : x ≤ c := by
    by_cases ht : c < x+2*y
    · rcases hprefix c hc ht with hh | hh | hh | hh <;> omega
    · omega
  have hBmem (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : c-x ∈ B :=
    Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hc0,hc⟩,rfl⟩
  have hpB : y-x ∈ B := hBmem y hyA (by omega)
  have hqB : y ∈ B := by simpa using hBmem (x+y) hthird (by omega)
  have hrB : 2*y ∈ B := by simpa using hBmem (x+2*y) hfourth (by omega)
  have hsB : z-x ∈ B := hBmem z hzA hz0
  have hBsmall (c : ℕ) (hc : c ∈ B.erase 0) (hct : c < 2*y) : c=y-x ∨ c=y := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    have hdt : d < x+2*y := by omega
    rcases hprefix d hdA hdt with hh | hh | hh | hh <;> omega
  have hBmin (c : ℕ) (hc : c ∈ B.erase 0) : y-x ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hBnext (c : ℕ) (hc : c ∈ B.erase 0) (hne : c ≠ y-x) : y ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hpq := two_left_exposed B (y-x) y hpB hqB (by omega) (by omega) hBmin hBnext
  have hr : 2*y ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hcP : c ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hc⟩
    have hdP : d ∈ B.erase 0 := Finset.mem_erase.mpr ⟨by omega,hd⟩
    have hc' := hBsmall c hcP (by omega)
    have hd' := hBsmall d hdP hdt
    rcases hc' with hh | hh <;> rcases hd' with hh' | hh' <;> omega
  have hres (c : ℕ) (hc : c ∈ B.erase 0) (hcz : c < z-x) : c=y-x ∨ c%y=0 := by
    have hc0 := Finset.ne_of_mem_erase hc
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hdA := Finset.mem_of_mem_erase hd
    have hdx := hminA d hdA (Finset.ne_of_mem_erase hd)
    by_cases hdy : d=y
    · left; omega
    right
    have hdreg := hreg d hdA (by omega) (Finset.ne_of_mem_erase hd) hdy
    have hdrep := residue_representation d x y hdreg
    have hcE : c=(d/y)*y := by omega
    rw [hcE,Nat.mul_mod,Nat.mod_self]
    simp
  have hs : z-x ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hc' := hres c (Finset.mem_erase.mpr ⟨by omega,hc⟩) (by omega)
    have hd' := hres d (Finset.mem_erase.mpr ⟨by omega,hd⟩) hdt
    have hzmod : (z-x)%y=x := by rw [hzrep,progression_residue,Nat.mod_eq_of_lt hxy]
    have hm := congrArg (fun a => a%y) he
    rw [Nat.add_mod,hzmod] at hm
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
    · omega
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.add_zero,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd',Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      simp only [Nat.zero_add,Nat.mod_eq_of_lt (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd'] at hm
      simp at hm
      omega
  have hsub : ({y-x,y,2*y,z-x} : Finset ℕ) ⊆ B.erase 0 \ restrictedSumset (B.erase 0) := by
    intro s hs'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs'
    rcases hs' with hs' | hs' | hs' | hs' <;> subst s
    · exact hpq (by simp)
    · exact hpq (by simp)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hrB⟩,hr⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by omega,hsB⟩,hs⟩
  have hfour : ({y-x,y,2*y,z-x} : Finset ℕ).card=4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),Finset.card_singleton]
  have hh := Finset.card_le_card hsub
  change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card
  omega

end H4Families

namespace H4Induction

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic

-- Lemma 10. No statement at cardinality seven is assumed or obtained.
private lemma usable_induction (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := Finset.gcd_dvd ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

-- Lemma 11, with the first positive and penultimate elements identified by bounds.
private lemma peeling (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (Finset.mem_erase.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := Finset.mem_image.mp ha
    have := hb b (Finset.mem_of_mem_erase hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [Finset.card_erase_of_mem hl,hc]
  have hQ0 : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega

-- Lemma 12, the gcd branch as a reusable two-deletion count.
private lemma second_deletion_gcd (A B : Finset ℕ) (x k : ℕ)
    (hk : 6 ≤ k) (hc : A.card=k) (hBc : B.card=k-1)
    (h0 : 0 ∈ B) (hx : x ∈ B.erase 0) (hmin : ∀ a ∈ B.erase 0, x ≤ a)
    (hg : B.gcd id=1) (hd : 1 < ((B.erase 0).image (fun a => a-x)).gcd id)
    (hcount : (restrictedSumset A).card=(restrictedSumset B).card+2) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := left_gcd_bound B x (by omega) h0 hx hmin hg hd
  omega

-- Lemma 12, the diameter branch after the four exposed sums are supplied.
private lemma four_new_sums (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A C : Finset ℕ) (d : ℕ) (hk : 10 ≤ k) (hc : C.card=k-2)
    (h0 : 0 ∈ C) (hd : d ∈ C) (hb : ∀ a ∈ C, a ≤ d) (hg : C.gcd id=1)
    (hdiam : 2*k ≤ d+9) (hnew : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 C d
    (by omega) (by omega) h0 hd hb hg (by omega)
  omega

-- Lemma 12, gcd branch with only the weaker k ≥ 6 size condition.
private lemma second_gcd_peeling (A : Finset ℕ) (x y k : ℕ) (hk : 6 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A) (hthird : x+y ∈ A)
    (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hCg : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id) :
    3*k-7 ≤ (restrictedSumset A).card := by
  let B := (A.erase 0).image (fun a => a-x)
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,Finset.card_erase_of_mem h0,hc]
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBy : y-x ∈ B.erase 0 := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_image.mpr ⟨y,Finset.mem_erase.mpr ⟨by omega,hyA⟩,rfl⟩⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hb
    have hbn : b ≠ x := by omega
    have hby := hnext b hb hbn
    omega
  have hBg : B.gcd id=1 := generated_deletion_gcd A x y hx hxy hyA hthird
    (by rw [← generated_gcd A x y hxA hyA hgen,hg])
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hBd : 1 < ((B.erase 0).image (fun a => a-(y-x))).gcd id := by
    change 1 < ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x))).gcd id
    rw [hidentity]
    exact hCg
  have hcount : (restrictedSumset A).card=(restrictedSumset B).card+2 := by
    rw [normalized_left_count A x h0 hmin,he]
  exact second_deletion_gcd A B (y-x) k hk hc hBc hB0 hBy hBmin hBg hBd hcount

-- Lemma 12 in full, with C displayed inline and the exceptional family handled exactly.
private lemma four_new_branch (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2)
    (hbranch : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hmin : ∀ a ∈ A.erase 0, x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a := by
    intro a ha han
    have ha0 := Finset.ne_of_mem_erase ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (Finset.mem_of_mem_erase ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hgen := (left_generated_iff A x y hxA hyA hx hxy hmin hnext).mp he
  rcases hbranch with hgC | hdiam
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  let B := (A.erase 0).image (fun a => a-x)
  let C := ((A.erase 0).erase x).image (fun a => a-y)
  by_cases hgC : 1 < C.gcd id
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  rcases H4Families.four_exposed_or_family A x y hx hxy h0 hxA hyA hthird hfourth hprefix hgen hg hne with hfamily | hnew
  · obtain ⟨m,hm,hA⟩ := hfamily
    have hh := H4Families.family_one m x y hm hx hxy
    rw [← hA] at hh
    omega
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hyP : y ∈ (A.erase 0).erase x := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hyA⟩⟩
  have hCmin : ∀ a ∈ (A.erase 0).erase x, y ≤ a :=
    fun a ha => hnext a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
  have hCc : C.card=k-2 := by
    rw [normalize_card _ _ hCmin,Finset.card_erase_of_mem hxP,Finset.card_erase_of_mem h0,hc]
    omega
  have hlbig := hb (x+2*y) hfourth
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨y,hyP,by omega⟩
  have hCL : l-y ∈ C := Finset.mem_image.mpr
    ⟨l,Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,hl⟩⟩,rfl⟩
  have hCb : ∀ a ∈ C, a ≤ l-y := by
    intro a ha
    obtain ⟨b,hbC,rfl⟩ := Finset.mem_image.mp ha
    have hbA := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbC)
    have hh := hb b hbA
    omega
  have hCgpos := gcd_pos_of_pos_mem C (l-y) hCL (by omega)
  have hCg1 : C.gcd id=1 := by omega
  have hB0 : 0 ∈ B := Finset.mem_image.mpr ⟨x,hxP,by omega⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    obtain ⟨b,hbP,he⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
    have hbx := hmin b hbP
    have hbn : b ≠ x := by omega
    have hby := hnext b hbP hbn
    omega
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hcountA := normalized_left_count A x h0 hmin
  rw [he] at hcountA
  have hcountB := normalized_left_count B (y-x) hB0 hBmin
  change (restrictedSumset B).card =
    (restrictedSumset ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x)))).card + _ at hcountB
  rw [hidentity] at hcountB
  have htotal : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card := by
    change (restrictedSumset A).card=(restrictedSumset B).card+2 at hcountA
    change (restrictedSumset B).card=(restrictedSumset C).card+_ at hcountB
    change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card at hnew
    omega
  exact four_new_sums k hH1 hH2 hH3 SmallerH4 A C (l-y) hk hCc hC0 hCL hCb hCg1 hdiam htotal

end H4Induction

namespace H4Overlap

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

-- Lemma 26, with prefix and suffix cutoffs in value coordinates.
private lemma restricted_overlap (A : Finset ℕ) (u v : ℕ) :
    restrictedSumset (A.filter (fun a => a ≤ v)) ∩
      restrictedSumset (A.filter (fun a => u ≤ a)) =
      restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsP,hsQ⟩ := Finset.mem_inter.mp hs
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsP
    obtain ⟨c,hc,d,hd,hcd,he'⟩ := mem_restricted_lt.mp hsQ
    obtain ⟨haA,hav⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA,hbv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hcA,huc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hdA,hud⟩ := Finset.mem_filter.mp hd
    by_cases hua : u ≤ a
    · exact mem_restricted_lt.mpr ⟨a,Finset.mem_filter.mpr ⟨haA,hua,hav⟩,
        b,Finset.mem_filter.mpr ⟨hbA,by omega,hbv⟩,hab,he⟩
    · have hdv : d ≤ v := by omega
      exact mem_restricted_lt.mpr ⟨c,Finset.mem_filter.mpr ⟨hcA,huc,by omega⟩,
        d,Finset.mem_filter.mpr ⟨hdA,hud,hdv⟩,hcd,he'⟩
  · intro hs
    apply Finset.mem_inter.mpr
    constructor
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hv⟩
    · apply restricted_mono (fun a ha => ?_) hs
      obtain ⟨ha,hu,hv⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha,hu⟩

private lemma overlap_count (A : Finset ℕ) (u v : ℕ) :
    (restrictedSumset (A.filter (fun a => a ≤ v))).card +
      (restrictedSumset (A.filter (fun a => u ≤ a))).card ≤
      (restrictedSumset A).card + (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card := by
  have hsub : restrictedSumset (A.filter (fun a => a ≤ v)) ∪
      restrictedSumset (A.filter (fun a => u ≤ a)) ⊆ restrictedSumset A :=
    Finset.union_subset (restricted_mono (Finset.filter_subset _ _))
      (restricted_mono (Finset.filter_subset _ _))
  have hh := Finset.card_le_card hsub
  have he := Finset.card_union_add_card_inter
    (restrictedSumset (A.filter (fun a => a ≤ v)))
    (restrictedSumset (A.filter (fun a => u ≤ a)))
  rw [restricted_overlap] at he
  omega

private lemma four_consecutive_sums (u : ℕ) :
    (restrictedSumset (Finset.Icc u (u+3))).card=5 := by
  have he : Finset.Icc u (u+3) = ({0,1,2,3} : Finset ℕ).image (fun a => u+a) := by
    ext a
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro ha
      have hh : a=u ∨ a=u+1 ∨ a=u+2 ∨ a=u+3 := by omega
      rcases hh with hh | hh | hh | hh
      · exact ⟨0,by simp,by omega⟩
      · exact ⟨1,by simp,by omega⟩
      · exact ⟨2,by simp,by omega⟩
      · exact ⟨3,by simp,by omega⟩
    · rintro ⟨b,hb,rfl⟩
      rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [he,translate_card]
  decide

private lemma run_prefix (A : Finset ℕ) (b m r : ℕ) (hb : 2 ≤ b) (hr : r < m)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1) :
    A.filter (fun a => a ≤ b+r) = insert 0 (insert 1 (Finset.Icc b (b+r))) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_Icc]
  constructor
  · rintro ⟨ha,hat⟩
    by_cases h : a < b
    · rcases hsmall a ha h with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ⟨by omega,hat⟩)
  · rintro (ha | ha | ha)
    · subst a; exact ⟨h0,by omega⟩
    · subst a; exact ⟨h1,by omega⟩
    · exact ⟨hrun (Finset.mem_Icc.mpr (by omega)),ha.2⟩

private lemma run_prefix_card (A : Finset ℕ) (b m r : ℕ) (hb : 2 ≤ b) (hr : r < m)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1) :
    (A.filter (fun a => a ≤ b+r)).card=r+3 := by
  rw [run_prefix A b m r hb hr h0 h1 hrun hsmall,
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_Icc]; omega),Nat.card_Icc]
  omega

private lemma filter_partition_card (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (A.filter p).card+(A.filter (fun a => ¬ p a)).card=A.card := by
  have he : A.filter p ∪ A.filter (fun a => ¬ p a)=A := by
    ext a
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hd : Disjoint (A.filter p) (A.filter (fun a => ¬ p a)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  rw [← Finset.card_union_of_disjoint hd,he]

private lemma outer_middle_run (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l b m delta : ℕ) (hc : A.card=k)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hl : l ∈ A) (hbound : ∀ a ∈ A, a ≤ l)
    (hb : 8 ≤ b) (hroom : m+6 ≤ k) (hdelta : l+2=2*k+delta)
    (hrun : Finset.Icc b (b+m-1) ⊆ A)
    (hsmall : ∀ a ∈ A, a < b → a=0 ∨ a=1)
    (hlong : max 6 (b-delta-3) ≤ m) : 3*k-7 ≤ (restrictedSumset A).card := by
  let j := max 7 (b-delta-2)
  let i := j-3
  let u := b+i-2
  let v := b+j-2
  have hj : 7 ≤ j ∧ j ≤ m+1 ∧ j ≤ b+1 ∧ b ≤ delta+j+2 := by
    dsimp [j]
    omega
  have hi : 4 ≤ i ∧ i+3=j := by dsimp [i]; omega
  have huv : u+3=v := by dsimp [u,v]; omega
  have hu : b ≤ u ∧ u+3 ≤ b+m-1 := by dsimp [u]; omega
  have hv : b ≤ v ∧ v ≤ b+m-1 := by omega
  let P := A.filter (fun a => a ≤ v)
  let Q := A.filter (fun a => u ≤ a)
  let C := Q.image (fun a => a-u)
  have hPc : P.card=j+1 := by
    have hh := run_prefix_card A b m (j-2) (by omega) (by omega) h0 h1 hrun hsmall
    have he : b+(j-2)=v := by dsimp [v]; omega
    rw [he] at hh
    change (A.filter (fun a => a ≤ v)).card=j+1
    omega
  have hBefore : (A.filter (fun a => a < u)).card=i := by
    have hh := run_prefix_card A b m (i-3) (by omega) (by omega) h0 h1 hrun hsmall
    have hiu : b+(i-3)+1=u := by change b+(i-3)+1=b+i-2; omega
    have he : A.filter (fun a => a < u) = A.filter (fun a => a ≤ b+(i-3)) := by
      ext a
      simp only [Finset.mem_filter, ← hiu, Nat.lt_succ_iff]
    rw [he]
    omega
  have hQc : Q.card=k-i := by
    have hh := filter_partition_card A ( fun a => a < u)
    have he : A.filter (fun a => ¬ a < u) = Q := by
      change A.filter (fun a => ¬ a < u) = A.filter (fun a => u ≤ a)
      ext a; simp only [Finset.mem_filter, not_lt]
    rw [he,hBefore,hc] at hh
    omega
  have hCmin : ∀ a ∈ Q, u ≤ a := fun a ha => (Finset.mem_filter.mp ha).2
  have hCc : C.card=k-i := by rw [normalize_card Q u hCmin,hQc]
  have huA : u ∈ A := hrun (Finset.mem_Icc.mpr (by omega))
  have hvA : v ∈ A := hrun (Finset.mem_Icc.mpr hv)
  have hu1A : u+1 ∈ A := hrun (Finset.mem_Icc.mpr (by omega))
  have hul : u ≤ l := hbound u huA
  have hP0 : 0 ∈ P := Finset.mem_filter.mpr ⟨h0,by omega⟩
  have hPv : v ∈ P := Finset.mem_filter.mpr ⟨hvA,by omega⟩
  have hP1 : 1 ∈ P := Finset.mem_filter.mpr ⟨h1,by omega⟩
  have hPg : P.gcd id=1 := Nat.eq_one_of_dvd_one (Finset.gcd_dvd hP1 (f := id))
  have hC0 : 0 ∈ C := Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨huA,by omega⟩,by omega⟩
  have hCL : l-u ∈ C := Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hul⟩,rfl⟩
  have hC1 : 1 ∈ C := Finset.mem_image.mpr ⟨u+1,Finset.mem_filter.mpr ⟨hu1A,by omega⟩,by omega⟩
  have hCg : C.gcd id=1 := Nat.eq_one_of_dvd_one (Finset.gcd_dvd hC1 (f := id))
  have hCb : ∀ a ∈ C, a ≤ l-u := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have hh := hbound z (Finset.mem_filter.mp hz).1
    omega
  have hPsum := usable_induction k hH1 hH2 hH3 SmallerH4 P v
    (by omega) (by omega) hP0 hPv (fun a ha => (Finset.mem_filter.mp ha).2) hPg (by dsimp [v]; omega)
  have hCsum := usable_induction k hH1 hH2 hH3 SmallerH4 C (l-u)
    (by omega) (by omega) hC0 hCL hCb hCg (by dsimp [u]; omega)
  have hnorm : (restrictedSumset C).card=(restrictedSumset Q).card := normalize_sum_card Q u hCmin
  have hI : A.filter (fun a => u ≤ a ∧ a ≤ v) = Finset.Icc u (u+3) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨ha,haU,haV⟩; omega
    · intro ha
      exact ⟨hrun (Finset.mem_Icc.mpr (by omega)),by omega⟩
  have hIsum : (restrictedSumset (A.filter (fun a => u ≤ a ∧ a ≤ v))).card=5 := by
    rw [hI,four_consecutive_sums]
  have hcount := overlap_count A u v
  change (restrictedSumset P).card+(restrictedSumset Q).card ≤ _ at hcount
  omega

end H4Overlap

namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

private lemma counterexample_endpoints (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y u v : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2) (hsecond : 2*k ≤ v+4)
    (hxA : x ∈ A) (hyA : y ∈ A) (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (huA : u ∈ A.erase l) (hvA : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hprev : ∀ a ∈ A.erase l, a ≠ v → a ≤ u)
    (hbad : (restrictedSumset A).card < 3*k-7) :
    2*k ≤ l-x+4 ∧
    ((A.erase 0).image (fun a => a-x)).gcd id=1 ∧
    (A.erase l).gcd id=1 ∧
    (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 ∧
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 := by
  have hxP : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨by omega,hxA⟩
  have hp := peeling k hH1 hH2 hH3 SmallerH4 A l x v hk hc h0 hl hb hg hdiam
    hxP hmin hvA hmax hsecond
  have hn : ¬ (l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) := by
    intro h
    have := hp h
    omega
  have hlower := left_exposure_ge_two A x y hxA hyA hx hxy hmin hnext
  have hupper := right_exposure_ge_two A l u v huA hvA huv hvl hmax hprev
  have hyl := hb y hyA
  have hBpos := gcd_pos_of_pos_mem ((A.erase 0).image (fun a => a-x)) (l-x)
    (Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨by omega,hl⟩,rfl⟩) (by omega)
  have hQpos := gcd_pos_of_pos_mem (A.erase l) v hvA (by omega)
  omega

private lemma counterexample_fourth (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2) (hbad : (restrictedSumset A).card < 3*k-7) :
    (((A.erase 0).erase x).image (fun a => a-y)).gcd id=1 ∧ l-y ≤ 2*k-10 := by
  have hn : ¬ (1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) := by
    intro h
    have hh := four_new_branch k hH1 hH2 hH3 SmallerH4 A l x y hk hc h0 hl hb hx hxy
      hxA hyA hthird hfourth hprefix hg he hne h
    omega
  have hpos := gcd_pos_of_pos_mem (((A.erase 0).erase x).image (fun a => a-y)) x
    (Finset.mem_image.mpr ⟨x+y,Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_erase.mpr ⟨by omega,hthird⟩⟩,by omega⟩) hx
  omega

private lemma coprime_not_triple (x y : ℕ) (hcop : Nat.gcd x y=1)
    (hne : x ≠ 1 ∨ y ≠ 3) : y ≠ 3*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := Nat.dvd_gcd dvd_rfl (by rw [he]; exact dvd_mul_left x 3)
  rw [hcop] at hd
  have hx : x=1 := Nat.eq_one_of_dvd_one hd
  rcases hne with h | h <;> omega

private lemma coprime_three_two (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hcop : Nat.gcd x y=1) (he : 3*x=2*y) : x=2 ∧ y=3 := by
  have hd : x ∣ 2*y := by rw [← he]; exact dvd_mul_left x 3
  have hd2 : x ∣ 2 := (show Nat.Coprime x y from hcop).dvd_of_dvd_mul_right hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

set_option maxHeartbeats 2000000 in
private lemma three_generation_first_seven (a : ℕ → ℕ) (k x y : ℕ) (hk : 7 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hcop : Nat.gcd x y=1)
    (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5) (h56 : a 5<a 6)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) :
    a 5=x+2*y ∧ (a 6=2*(x+y) ∨ (x=2 ∧ y=3 ∧ a 6=9)) := by
  have hn2 := H4Families.coprime_not_double x y hcop hne2
  have hn3 := coprime_not_triple x y hcop hne3
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    clear hb5
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5 : a 5=x+2*y ∨ a 5=2*(x+y) := by omega
  clear hb5 ha5
  have hc6 : a 6=3*x+y ∨ a 6=a 5+x ∨ a 6=a 5+2*x := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hC 6 (by omega) (by omega)
    clear h5
    have hpU : p ≤ 4 := by omega
    have hqL : 4 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have hb6 : a 6=2*y ∨ a 6=x+2*y ∨ a 6=a 5+y-x ∨
      a 6=2*x+2*y ∨ a 6=a 5+y ∨ a 6=a 5+x+y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 6 (by omega) (by omega)
    clear h5 hc6
    have hpU : p ≤ 4 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5' : a 5=x+2*y := by omega
  refine ⟨h5',?_⟩
  by_cases h6 : a 6=2*(x+y)
  · exact Or.inl h6
  · have he : 3*x=2*y := by omega
    have hseed := coprime_three_two x y hx hxy hcop he
    exact Or.inr ⟨hseed.1,hseed.2,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma regular_step_7 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0 < x) (hxy : x < y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q)
    (h7k : 7<k) : a 7=3*(x+y) := by
  have hlt := hstrict 6 7 (by omega) h7k
  have hsA : a 7=1*x+1*y ∨ a 7=1*x+2*y ∨ a 7=1*x+3*y ∨ a 7=2*x+1*y ∨ a 7=2*x+2*y ∨ a 7=2*x+3*y ∨ a 7=3*x+1*y ∨ a 7=3*x+2*y ∨ a 7=3*x+3*y ∨ a 7=3*x+4*y ∨ a 7=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 7 (by omega) h7k
    have hpU : p ≤ 5 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega)))))))))))
  have hsB : a 7+x=1*x+2*y ∨ a 7+x=1*x+3*y ∨ a 7+x=2*x+2*y ∨ a 7+x=2*x+3*y ∨ a 7+x=3*x+2*y ∨ a 7+x=3*x+3*y ∨ a 7+x=3*x+4*y ∨ a 7+x=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 7 (by omega) h7k
    clear hsA
    have hpU : p ≤ 5 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega))))))))
  have hsC : a 7+y=2*x+3*y ∨ a 7+y=3*x+2*y ∨ a 7+y=3*x+3*y ∨ a 7+y=3*x+4*y ∨ a 7+y=4*x+3*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hC 7 (by omega) h7k
    clear hsA hsB
    have hpU : p ≤ 5 := by omega
    have hqL : 4 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4,h5,h6] at he
    all_goals first | (exfalso; omega) | (first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; first | (left; omega) | (right; omega)))))
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · clear hsB hsC
    omega
  · clear hsB
    omega
  · clear hsB
    omega
  · clear hsC
    omega
  · clear hsB hsC
    omega
  · clear hsB
    omega
  · clear hsC
    omega
  · clear hsC
    omega
  · clear hsB hsC
    omega
  · clear hsC
    omega
  · clear hsC
    omega

private lemma three_exposed (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v) :
    ({t+u,t+v,t+w} : Finset ℕ) ⊆ X.image (fun a => t+a) \ restrictedSumset X := by
  have hnot (s : ℕ) (hs : s=t+u ∨ s=t+v ∨ s=t+w) : s ∉ restrictedSumset X := by
    intro hsum
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsum
    have haU := hmin a ha
    have hbV := hnext b hb (by omega)
    by_cases hbEq : b=v
    · have haEq : a=u := by
        by_contra hn
        have := hnext a ha hn
        omega
      subst a
      subst b
      rcases hs with h | h | h <;> omega
    · have hbW := hthird b hb (by omega) hbEq
      rcases hs with h | h | h <;> omega
  intro s hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  refine Finset.mem_sdiff.mpr ⟨?_,hnot s hs⟩
  rcases hs with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
  · exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
  · exact Finset.mem_image.mpr ⟨w,hw,rfl⟩

private lemma three_exposed_generation (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v)
    (hcard : (X.image (fun a => t+a) \ restrictedSumset X).card ≤ 3) :
    (X.image (fun a => t+a) \ restrictedSumset X).card=3 ∧
    ∀ s ∈ X, s ≠ u → s ≠ v → s ≠ w → t+s ∈ restrictedSumset X := by
  have hsub := three_exposed X t u v w htu huv hvw hu hv hw hmin hnext hthird hne
  have hthree : ({t+u,t+v,t+w} : Finset ℕ).card=3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),Finset.card_singleton]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨by rw [← heq,hthree],?_⟩
  intro s hs hsu hsv hsw
  by_contra hn
  have hm : t+s ∈ X.image (fun a => t+a) \ restrictedSumset X :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨s,hs,rfl⟩,hn⟩
  rw [← heq] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  omega

private lemma indexed_le (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) {i j : ℕ} (hi : i<k) (hj : j<k) :
    a i ≤ a j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hn
    have := hs j i (by omega) hi
    omega
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (hs i j h hj).le
    · exact le_rfl

private lemma indexed_tail (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((Finset.range k).image a).filter (fun z => a t ≤ z) = (Finset.Ico t k).image a := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hle⟩
    exact ⟨i,⟨(indexed_le a k hs ht hi).mp hle,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,(indexed_le a k hs ht hi).mpr hti⟩

private lemma indexed_tail_card (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) :
    ((Finset.Ico t k).image a).card=k-t := by
  rw [Finset.card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj he
  have hi := Finset.mem_Ico.mp hi
  have hj := Finset.mem_Ico.mp hj
  have h1 := (indexed_le a k hs hi.2 hj.2).mp he.le
  have h2 := (indexed_le a k hs hj.2 hi.2).mp he.ge
  omega

private lemma indexed_tail_erase (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((Finset.Ico t k).image a).erase (a t) = (Finset.Ico (t+1) k).image a := by
  ext z
  simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_Ico]
  constructor
  · rintro ⟨hn,⟨i,⟨hti,hi⟩,rfl⟩⟩
    have hne : i ≠ t := fun he => hn (congrArg a he)
    exact ⟨i,⟨by omega,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨(hs t i (by omega) hi).ne',⟨i,⟨by omega,hi⟩,rfl⟩⟩

private lemma indexed_tail_count (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    (restrictedSumset ((Finset.Ico t k).image a)).card =
    (restrictedSumset ((Finset.Ico (t+1) k).image a)).card +
    (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card := by
  have h := endpoint_count ((Finset.Ico t k).image a) (a t)
    (Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨le_rfl,ht⟩,rfl⟩)
  rw [indexed_tail_erase a k t hs ht,Finset.image_image] at h
  exact h

private lemma indexed_tail_bound (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) (htk : t+8 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : (((Finset.Ico t k).image a).image (fun z => z-a t)).gcd id=1)
    (hd : 2*(k-t) ≤ a (k-1)-a t+5) :
    3*(k-t)-7 ≤ (restrictedSumset ((Finset.Ico t k).image a)).card := by
  let T := (Finset.Ico t k).image a
  let N := T.image (fun z => z-a t)
  have hmin : ∀ z ∈ T, a t ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    exact (indexed_le a k hs (by omega) hi.2).mpr hi.1
  have hc : N.card=k-t := by rw [normalize_card T (a t) hmin]; exact indexed_tail_card a k t hs
  have h0 : 0 ∈ N := Finset.mem_image.mpr
    ⟨a t,Finset.mem_image.mpr ⟨t,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,rfl⟩,by omega⟩
  have hl : a (k-1)-a t ∈ N := Finset.mem_image.mpr
    ⟨a (k-1),Finset.mem_image.mpr ⟨k-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩,rfl⟩
  have hb : ∀ z ∈ N, z ≤ a (k-1)-a t := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_Ico.mp hi
    have hh := (indexed_le a k hs hi.2 (by omega)).mpr (show i ≤ k-1 by omega)
    omega
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 N (a (k-1)-a t)
    (by omega) (by omega) h0 hl hb hg (by omega)
  rw [normalize_sum_card T (a t) hmin,hc] at hh
  exact hh

set_option maxHeartbeats 1000000 in
private lemma indexed_three_generation (a : ℕ → ℕ) (k t : ℕ) (htk : t+3<k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hne : a t+a (t+3) ≠ a (t+1)+a (t+2))
    (he : (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card ≤ 3) :
    (((Finset.Ico (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((Finset.Ico (t+1) k).image a)).card=3 ∧
    ∀ s, t+4 ≤ s → s<k → ∃ p q, t<p ∧ p<q ∧ q<s ∧ a s+a t=a p+a q := by
  let X := (Finset.Ico (t+1) k).image a
  have hm (i : ℕ) (hi : t+1 ≤ i) (hik : i<k) : a i ∈ X :=
    Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨hi,hik⟩,rfl⟩
  have hlower (r : ℕ) (hr : r<k) (hrX : ∀ i, t+1 ≤ i → i<k → r ≤ i) :
      ∀ z ∈ X, a r ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    exact (indexed_le a k hs hr hi.2).mpr (hrX i hi.1 hi.2)
  have hmin := hlower (t+1) (by omega) (by omega)
  have hnext : ∀ z ∈ X, z ≠ a (t+1) → a (t+2) ≤ z := by
    intro z hz hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    have hni : i ≠ t+1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi.2).mpr (by omega)
  have hthird : ∀ z ∈ X, z ≠ a (t+1) → z ≠ a (t+2) → a (t+3) ≤ z := by
    intro z hz hn1 hn2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    have hni1 : i ≠ t+1 := fun hh => hn1 (congrArg a hh)
    have hni2 : i ≠ t+2 := fun hh => hn2 (congrArg a hh)
    exact (indexed_le a k hs htk hi.2).mpr (by omega)
  have he' : (X.image (fun z => a t+z) \ restrictedSumset X).card ≤ 3 := by
    simpa only [X,Finset.image_image,Function.comp_def] using he
  obtain ⟨hc,hg⟩ := three_exposed_generation X (a t) (a (t+1)) (a (t+2)) (a (t+3))
    (hs t (t+1) (by omega) (by omega)) (hs (t+1) (t+2) (by omega) (by omega))
    (hs (t+2) (t+3) (by omega) htk)
    (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega)) (hm _ (by omega) htk)
    hmin hnext hthird hne he'
  refine ⟨by simpa only [X,Finset.image_image,Function.comp_def] using hc,?_⟩
  intro s hst hsk
  have hz := hg (a s) (hm s (by omega) hsk)
    (hs (t+1) s (by omega) hsk).ne' (hs (t+2) s (by omega) hsk).ne'
    (hs (t+3) s (by omega) hsk).ne'
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  have hp := Finset.mem_Ico.mp hp
  have hq := Finset.mem_Ico.mp hq
  have htp := hs t p (by omega) hp.2
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq.2 hp.2).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk hq.2).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,by omega,hpq,hqs,by omega⟩

set_option maxHeartbeats 1000000 in
private lemma fifth_choices (a : ℕ → ℕ) (k x y : ℕ) (hk : 6 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) :
    a 5=x+2*y ∨ a 5=2*(x+y) := by
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    clear hb5
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  omega

private lemma three_generation_conditions (a : ℕ → ℕ) (k x y : ℕ) (hk : 8 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hbad : (restrictedSumset ((Finset.Ico 1 k).image a)).card+2 < 3*k-7)
    (hbound2 : 3*(k-2)-7 ≤ (restrictedSumset ((Finset.Ico 2 k).image a)).card)
    (hbound3 : 3*(k-3)-7 ≤ (restrictedSumset ((Finset.Ico 3 k).image a)).card) :
    (∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) ∧
    (∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) ∧
    (((Finset.Ico 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((Finset.Ico 2 k).image a)).card=3 ∧
    (((Finset.Ico 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((Finset.Ico 3 k).image a)).card=3 := by
  have hc1 := indexed_tail_count a k 1 hs (by omega)
  norm_num only at hc1
  have he1 : (((Finset.Ico 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((Finset.Ico 2 k).image a)).card ≤ 3 := by omega
  have hn1 : a 1+a 4 ≠ a 2+a 3 := by rw [h1,h2,h3,h4]; omega
  obtain ⟨hcB,hgB⟩ := indexed_three_generation a k 1 (by omega) hs hn1 he1
  have hgB' : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q := by
    simpa only [h1] using hgB
  have h5 := fifth_choices a k x y (by omega) hx hxy hn3 h1 h2 h3 h4
    (hs 4 5 (by omega) (by omega)) hA hgB'
  have hn2' : a 2+a 5 ≠ a 3+a 4 := by rw [h2,h3,h4]; omega
  norm_num only at hcB
  have hc2 := indexed_tail_count a k 2 hs (by omega)
  norm_num only at hc2
  have he2 : (((Finset.Ico 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((Finset.Ico 3 k).image a)).card ≤ 3 := by omega
  obtain ⟨hcC,hgC⟩ := indexed_three_generation a k 2 (by omega) hs hn2' he2
  refine ⟨hgB',?_,hcB,hcC⟩
  simpa only [h2] using hgC

private lemma enumerate (A : Finset ℕ) (k l : ℕ) (hk : 0<k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ z ∈ A, z ≤ l) :
    ∃ a : ℕ → ℕ, (∀ i j, i<j → j<k → a i<a j) ∧
      (Finset.range k).image a=A ∧ a 0=0 ∧ a (k-1)=l := by
  let e := A.orderEmbOfFin hc
  let a := fun i : ℕ => if h : i<k then e ⟨i,h⟩ else 0
  have hs : ∀ i j, i<j → j<k → a i<a j := by
    intro i j hij hj
    have hi : i<k := by omega
    dsimp only [a]
    rw [dif_pos hi,dif_pos hj]
    exact e.strictMono hij
  have he : (Finset.range k).image a=A := by
    ext z
    simp only [Finset.mem_image,Finset.mem_range]
    have hm : z ∈ A ↔ ∃ i : Fin k, e i=z := (Set.ext_iff.mp (A.range_orderEmbOfFin hc) z).symm
    constructor
    · rintro ⟨i,hi,rfl⟩
      apply hm.mpr
      exact ⟨⟨i,hi⟩,by dsimp [a]; rw [dif_pos hi]⟩
    · intro hz
      obtain ⟨i,hi⟩ := hm.mp hz
      exact ⟨i.val,i.isLt,by simpa [a,i.isLt] using hi⟩
  have hz : a 0=0 := by
    have hz := h0
    rw [← he] at hz
    obtain ⟨i,hi,hi0⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hh := (indexed_le a k hs hk hi).mpr (Nat.zero_le i)
    omega
  have ht : a (k-1)=l := by
    have hl' := hl
    rw [← he] at hl'
    obtain ⟨i,hi,hil⟩ := Finset.mem_image.mp hl'
    have hi := Finset.mem_range.mp hi
    have hle := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-1 by omega)
    have hmem : a (k-1) ∈ A := by rw [← he]; exact Finset.mem_image.mpr ⟨k-1,by simp; omega,rfl⟩
    have htop := hb _ hmem
    omega
  exact ⟨a,hs,he,hz,ht⟩

private lemma indexed_generation (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (he : (((Finset.range k).image a).erase 0 \
      restrictedSumset (((Finset.range k).image a).erase 0)).card=2) :
    ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q := by
  let A := (Finset.range k).image a
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hpos : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have h12 := hs 1 2 (by omega) (by omega)
  have hg := (left_generated_iff A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega))
    hpos h12 hmin hnext).mp he
  intro s hsk hsk'
  have hs0 := hs 0 s (by omega) hsk'
  have hs1 := hs 1 s (by omega) hsk'
  have hs2 := hs 2 s (by omega) hsk'
  have hh := hg (a s) (hm s hsk') (by omega) (by omega) (by omega)
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hh
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hu)
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hv)
  have hp := Finset.mem_range.mp hp
  have hq := Finset.mem_range.mp hq
  have hpn := Finset.ne_of_mem_erase hu
  have hp0 : 0<p := by
    by_contra hn
    have hpz : p=0 := by omega
    rw [hpz,h0] at hpn
    exact hpn rfl
  have hppos : 0<a p := by have := hs 0 p hp0 hp; omega
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq hp).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk' hq).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,hp0,hpq,hqs,heq.symm⟩

private lemma indexed_initial (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have h3 : a 3=a 1+a 2 := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 3 (by omega) (by omega)
    have hp1 : p=1 := by omega
    have hq2 : q=2 := by omega
    simpa only [hp1,hq2] using he
  refine ⟨h3,?_⟩
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 4 (by omega) (by omega)
  have h34 := hs 3 4 (by omega) (by omega)
  have hpU : p ≤ 2 := by omega
  have hqL : 2 ≤ q := by omega
  interval_cases p <;> interval_cases q <;> omega

private lemma indexed_tail_primitive (a : ℕ → ℕ) (k t : ℕ) (hk : 4 ≤ k) (ht : t+3 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0)
    (hg : ((Finset.range k).image a).gcd id=1)
    (he : ((((Finset.range k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((Finset.range k).image a).erase (a (k-1)))).card=2) :
    (((Finset.Ico t k).image a).image (fun z => z-a t)).gcd id=1 := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  let x := l-a (k-2)
  let y := l-a (k-3)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact (indexed_le a k hs (Finset.mem_range.mp hi) (by omega)).mpr (by have := Finset.mem_range.mp hi; omega)
  have hR (i : ℕ) (hi : i<k) : l-a i ∈ A.image (fun z => l-z) :=
    Finset.mem_image.mpr ⟨a i,hm i hi,rfl⟩
  have hx0 : 0<x := by have hh := hs (k-2) (k-1) (by omega) (by omega); dsimp [x,l]; omega
  have hxy : x<y := by
    have hh := hs (k-3) (k-2) (by omega) (by omega)
    have hb' := hb _ (hm (k-2) (by omega))
    dsimp [x,y]
    omega
  have hyt : y ≤ l-a t := by
    have hh := (indexed_le a k hs (by omega) (by omega)).mpr (show t ≤ k-3 by omega)
    dsimp [y]
    omega
  have hmin : ∀ z ∈ (A.image (fun z => l-z)).erase 0, x ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (Nat.sub_self _)
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-2 by omega)
    dsimp [x]
    omega
  have hnext : ∀ z ∈ (A.image (fun z => l-z)).erase 0, z ≠ x → y ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (Nat.sub_self _)
    have hni1 : i ≠ k-2 := by intro hi; subst i; exact hn1 rfl
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-3 by omega)
    dsimp [y]
    omega
  have hh := suffix_gcd_of_right_exposure A l (a t) x y
    (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega)) (hm t (by omega)) hb hg
    (hR (k-2) (by omega)) (hR (k-3) (by omega)) hx0 hxy hyt hmin hnext he
  change ((((Finset.range k).image a).filter (fun z => a t ≤ z)).image (fun z => z-a t)).gcd id=1 at hh
  rwa [indexed_tail a k t hs (by omega)] at hh

private lemma indexed_counterexample_endpoints (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 9 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7) :
    2*k ≤ a (k-1)-a 1+4 ∧
    (((Finset.range k).image a).erase 0 \ restrictedSumset (((Finset.range k).image a).erase 0)).card=2 ∧
    ((((Finset.range k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((Finset.range k).image a).erase (a (k-1)))).card=2 := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hmax : ∀ z ∈ A.erase l, z ≤ a (k-2) := by
    intro z hz
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hprev : ∀ z ∈ A.erase l, z ≠ a (k-2) → z ≤ a (k-3) := by
    intro z hz hn1
    have hn := Finset.ne_of_mem_erase hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    have hni1 : i ≠ k-2 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have huv := hs (k-3) (k-2) (by omega) (by omega)
  have hvl := hs (k-2) (k-1) (by omega) (by omega)
  have hul := hs (k-3) (k-1) (by omega) (by omega)
  have hu : a (k-3) ∈ A.erase l := Finset.mem_erase.mpr ⟨hul.ne,hm (k-3) (by omega)⟩
  have hv : a (k-2) ∈ A.erase l := Finset.mem_erase.mpr ⟨hvl.ne,hm (k-2) (by omega)⟩
  obtain ⟨hr,_,_,heL,heR⟩ := counterexample_endpoints k hH1 hH2 hH3 SmallerH4 A l
    (a 1) (a 2) (a (k-3)) (a (k-2)) hk hc (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega))
    hb hg hd hsecond (hm 1 (by omega)) (hm 2 (by omega)) hx (hs 1 2 (by omega) (by omega))
    hmin hnext hu hv huv hvl hmax hprev hbad
  exact ⟨hr,heL,heR⟩

private lemma indexed_generation_value (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    ∀ z ∈ (Finset.range k).image a, z ≠ 0 → z ≠ a 1 → z ≠ a 2 →
      z ∈ restrictedSumset (((Finset.range k).image a).erase 0) := by
  intro z hz hn0 hn1 hn2
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have hi := Finset.mem_range.mp hi
  have hi0 : i ≠ 0 := by intro h; rw [h,h0] at hn0; exact hn0 rfl
  have hi1 : i ≠ 1 := fun h => hn1 (congrArg a h)
  have hi2 : i ≠ 2 := fun h => hn2 (congrArg a h)
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg i (by omega) hi
  have hm (j : ℕ) (hj : 0<j) (hjk : j<k) : a j ∈ ((Finset.range k).image a).erase 0 := by
    have hpos : 0<a j := by have := hs 0 j hj hjk; omega
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjk,rfl⟩⟩
  exact mem_restricted.mpr ⟨a p,hm p hp (by omega),a q,hm q (by omega) (by omega),
    (hs p q hpq (by omega)).ne,he.symm⟩

end H4Residual

namespace H4Main
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction H4Residual

private lemma residue_pair_x (x y u v : ℕ) (hx : 0  <  x) (hxy : x  <  y)
    (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (hu : u % (x+y)=0 ∨ u % (x+y)=x ∨ u % (x+y)=y)
    (hv : v % (x+y)=0 ∨ v % (x+y)=x ∨ v % (x+y)=y)
    (hxx : ¬ (u % (x+y)=x ∧ v % (x+y)=x)) :
    (u+v) % (x+y) ≠ (x+x) % (x+y) := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have mxx : (x+x) % (x+y)=x+x := Nat.mod_eq_of_lt (by omega)
  have myy : (y+y) % (x+y)=y-x := by
    have he : y+y=(y-x)+(x+y) := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have myx : (y+x) % (x+y)=0 := by rw [Nat.add_comm y x,Nat.mod_self]
  rw [Nat.add_mod, mxx]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals simp only [hu,hv,Nat.zero_mod,zero_add,add_zero,mx,my,Nat.mod_self,myy,myx] <;> omega

private lemma residue_pair_y (x y u v : ℕ) (hx : 0  <  x) (hxy : x  <  y)
    (hn2 : y ≠ 2*x)
    (hu : u % (x+y)=0 ∨ u % (x+y)=x ∨ u % (x+y)=y)
    (hv : v % (x+y)=0 ∨ v % (x+y)=x ∨ v % (x+y)=y)
    (hxx : ¬ (u % (x+y)=x ∧ v % (x+y)=x))
    (hyy : ¬ (u % (x+y)=y ∧ v % (x+y)=y)) :
    (u+v) % (x+y) ≠ (y+y) % (x+y) := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have myy : (y+y) % (x+y)=y-x := by
    have he : y+y=(y-x)+(x+y) := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have myx : (y+x) % (x+y)=0 := by rw [Nat.add_comm y x,Nat.mod_self]
  rw [Nat.add_mod, myy]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals simp only [hu,hv,Nat.zero_mod,zero_add,add_zero,mx,my,Nat.mod_self,myx] <;> omega

private lemma regular_tail_mod (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y)) (h7 : a 7=3*(x+y))
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q) :
    ∀ s, 6 ≤ s → s < k → a s % (x+y)=0 := by
  have mx : x % (x+y)=x := Nat.mod_eq_of_lt (by omega)
  have my : y % (x+y)=y := Nat.mod_eq_of_lt (by omega)
  have m4 : a 4 % (x+y)=x := by
    rw [h4,show 2*x+y=x+(x+y) by omega,Nat.add_mod_right,mx]
  have m5 : a 5 % (x+y)=y := by
    rw [h5,show x+2*y=y+(x+y) by omega,Nat.add_mod_right,my]
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs6 hsk
    by_cases hs8 : s < 8
    · interval_cases s <;> simp only [h6,h7,Nat.mul_mod_left]
    have hlarge : 3*(x+y) < a s := by have := hs 7 s (by omega) hsk; omega
    have hr (i : ℕ) (hi : 0 < i) (his : i < s) :
        a i % (x+y)=0 ∨ (a i % (x+y)=x ∧ (i=1 ∨ i=4)) ∨
          (a i % (x+y)=y ∧ (i=2 ∨ i=5)) := by
      by_cases hi6 : i < 6
      · have hiE : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
        rcases hiE with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨by rw [h1,mx],Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨by rw [h2,my],Or.inl rfl⟩)
        · exact Or.inl (by rw [h3,Nat.mod_self])
        · exact Or.inr (Or.inl ⟨m4,Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨m5,Or.inr rfl⟩)
      · exact Or.inl (ih i his (by omega) (by omega))
    have hres (i : ℕ) (hi : 0 < i) (his : i < s) :
        a i % (x+y)=0 ∨ a i % (x+y)=x ∨ a i % (x+y)=y := by
      rcases hr i hi his with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hsr : a s % (x+y)=0 ∨ a s % (x+y)=x ∨ a s % (x+y)=y := by
      obtain ⟨p,q,hp,hpq,hq,he⟩ := hA s (by omega) hsk
      have rp := hr p hp (by omega)
      have rq := hr q (by omega) hq
      by_cases hp0 : a p % (x+y)=0
      · rw [he,Nat.add_mod,hp0,zero_add,Nat.mod_mod]
        exact hres q (by omega) hq
      by_cases hq0 : a q % (x+y)=0
      · rw [he,Nat.add_mod,hq0,add_zero,Nat.mod_mod]
        exact hres p hp (by omega)
      have hpE : p=1 ∨ p=2 ∨ p=4 ∨ p=5 := by omega
      have hqE : q=1 ∨ q=2 ∨ q=4 ∨ q=5 := by omega
      rcases hpE with rfl | rfl | rfl | rfl <;>
        rcases hqE with rfl | rfl | rfl | rfl <;> simp only [h1,h2,h4,h5] at he <;> omega
    rcases hsr with h | h | h
    · exact h
    · obtain ⟨p,q,hp,hpq,hq,he⟩ := hB s (by omega) hsk
      have hxx : ¬ (a p % (x+y)=x ∧ a q % (x+y)=x) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hn := residue_pair_x x y (a p) (a q) hx hxy hn2 hn3
        (hres p (by omega) (by omega)) (hres q (by omega) hq) hxx
      have heq : (a p+a q) % (x+y)=(x+x) % (x+y) := by
        rw [← he,Nat.add_mod,h,mx]
      exact False.elim (hn heq)
    · obtain ⟨p,q,hp,hpq,hq,he⟩ := hC s (by omega) hsk
      have hxx : ¬ (a p % (x+y)=x ∧ a q % (x+y)=x) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hyy : ¬ (a p % (x+y)=y ∧ a q % (x+y)=y) := by
        have rp := hr p (by omega) (by omega)
        have rq := hr q (by omega) hq
        omega
      have hn := residue_pair_y x y (a p) (a q) hx hxy hn2
        (hres p (by omega) (by omega)) (hres q (by omega) hq) hxx hyy
      have heq : (a p+a q) % (x+y)=(y+y) % (x+y) := by
        rw [← he,Nat.add_mod,h,my]
      exact False.elim (hn heq)

private lemma triple_exception (a : ℕ → ℕ) (k x y : ℕ)
    (hk : 9 ≤ k) (hx : 0  <  x) (hxy : x < y)
    (hcop : Nat.gcd x y=1) (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (hprimitive : (((Finset.Ico 6 k).image a).image (fun z => z-a 6)).gcd id=1) :
    x=2 ∧ y=3 ∧ a 5=8 ∧ a 6=9 := by
  obtain ⟨h5,h6 | ⟨hx2,hy3,ha6⟩⟩ := three_generation_first_seven a k x y (by omega)
    hx hxy hcop hne2 hne3 h1 h2 h3 h4 (hs 4 5 (by omega) (by omega))
    (hs 5 6 (by omega) (by omega)) hA hB hC
  · have hn2 := H4Families.coprime_not_double x y hcop hne2
    have hn3 := coprime_not_triple x y hcop hne3
    have h7 := regular_step_7 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 hs hA hB hC (by omega)
    have hr := regular_tail_mod a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 h7 hs hA hB hC
    have hd : x+y ∣ (((Finset.Ico 6 k).image a).image (fun z => z-a 6)).gcd id := by
      apply Finset.dvd_gcd
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      have hi := Finset.mem_Ico.mp hi
      exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero (hr i hi.1 hi.2))
        (by rw [h6]; exact dvd_mul_left (x+y) 2)
    rw [hprimitive] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  · exact ⟨hx2,hy3,by omega,ha6⟩

private lemma oriented_residual (k : ℕ) (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (SmallerH4 : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 12 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card  <  3*k-7) :
    (∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q) ∧
    Nat.gcd (a 1) (a 2)=1 ∧ a 3=a 1+a 2 ∧
    (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) ∧
    (a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10) ∧
    (a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12) := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hA0 : 0 ∈ A := h0 ▸ hm 0 (by omega)
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  obtain ⟨_,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 SmallerH4 a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation a k (by omega) h0 hs heL
  have hgenV := indexed_generation_value a k (by omega) h0 hs hgen
  have hcop : Nat.gcd (a 1) (a 2)=1 := by
    rw [← generated_gcd A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega)) hgenV]
    exact hg
  obtain ⟨hthird,hfourth⟩ := indexed_initial a k (by omega) hs hgen
  refine ⟨hgen,hcop,hthird,hfourth,?_,?_⟩
  · intro h4 hne
    have hprefix : ∀ z ∈ A, z < a 1+2*a 2 → z=0 ∨ z=a 1 ∨ z=a 2 ∨ z=a 1+a 2 := by
      intro z hz hz4
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have hi := Finset.mem_range.mp hi
      have hi4 : i < 4 := by
        by_contra hn
        have := (indexed_le a k hs (by omega) hi).mpr (show 4 ≤ i by omega)
        omega
      interval_cases i <;> omega
    exact (counterexample_fourth k hH1 hH2 hH3 SmallerH4 A l (a 1) (a 2) (by omega) hc
      hA0 (hm (k-1) (by omega)) hb hx hxy (hm 1 (by omega)) (hm 2 (by omega))
      (hthird ▸ hm 3 (by omega)) (h4 ▸ hm 4 (by omega)) hprefix hg heL hne hbad).2
  · intro h4 hne2 hne3
    by_cases hshort2 : a (k-1)-a 2 ≤ 2*k-10
    · exact Or.inr (Or.inl hshort2)
    by_cases hshort3 : a (k-1)-a 1-a 2 ≤ 2*k-12
    · exact Or.inr (Or.inr hshort3)
    have hbound2 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 2 (by omega) (by omega) hs
      (indexed_tail_primitive a k 2 (by omega) (by omega) hs h0 hg heR) (by omega)
    have hbound3 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 3 (by omega) (by omega) hs
      (indexed_tail_primitive a k 3 (by omega) (by omega) hs h0 hg heR) (by rw [hthird]; omega)
    have herase : A.erase 0=(Finset.Ico 1 k).image a := by
      simpa only [Nat.Ico_zero_eq_range,h0] using indexed_tail_erase a k 0 hs (by omega)
    have hcount := left_count A hA0
    rw [heL,herase] at hcount
    have hbad1 : (restrictedSumset ((Finset.Ico 1 k).image a)).card+2  <  3*k-7 := by
      have hh : (restrictedSumset A).card  <  3*k-7 := hbad
      rwa [hcount] at hh
    have hn2 := H4Families.coprime_not_double (a 1) (a 2) hcop hne2
    have hn3 := coprime_not_triple (a 1) (a 2) hcop hne3
    obtain ⟨hB,hC,_,_⟩ := three_generation_conditions a k (a 1) (a 2) (by omega) hx hxy hn2 hn3
      rfl rfl hthird h4 hs hgen hbad1 hbound2 hbound3
    exact Or.inl (triple_exception a k (a 1) (a 2) (by omega) hx hxy hcop hne2 hne3
      rfl rfl hthird h4 hs hgen hB hC
      (indexed_tail_primitive a k 6 (by omega) (by omega) hs h0 hg heR))

end H4Main
namespace H4Main
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction H4Residual

section Assembly
variable
    (hSeeds : ∀ (k : ℕ), 14 ≤ k →
      (∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
        X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (restrictedSumset X).card) →
      ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
        (∀ u v, u  <  v → v  <  k → a u  <  a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
        2 * (k - 2) ≤ a (k - 2) →
        ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
          (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
        (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
        (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
          z ∈ restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
        3 * k - 7 ≤ (restrictedSumset A).card)
    (hBoundary : ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
      (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
      x ∈ P → y ∈ P → 0  <  x → x  <  y → (∀ z ∈ P, 0  <  z → x ≤ z) → (∀ z ∈ P, 0  <  z → z ≠ x → y ≤ z) →
      ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
      (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0)) →
      P.gcd id = 1 → (restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4))
    (hCrossing : ∀ (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ),
      (∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card) →
      (14 ≤ k) →
      (A=(Finset.range k).image a) →
      (∀ i j, i  <  j → j  <  k → a i  <  a j) →
      (a 0=0) →
      (a (k-1)=l) →
      (A.gcd id=1) →
      (2*k ≤ l+2) →
      ((restrictedSumset A).card ≤ 3*k-8) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0)) →
      (6 ≤ a 2) →
      (a 1=1 → 8 ≤ a 2) →
      (l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) →
      ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3))
    (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)

include hSeeds hH1 hH2 hH3 in
private lemma orientation (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (k14 : 14 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card  <  3*k-7) :
    (∀ z ∈ (Finset.range k).image a, z ≠ 0 → z ≠ a 1 → z ≠ a 2 →
      z ∈ restrictedSumset (((Finset.range k).image a).erase 0)) ∧
    (∀ z ∈ ((Finset.range k).image a).image (fun x => a (k-1)-x),
      z ≠ 0 → z ≠ a (k-1)-a (k-2) → z ≠ a (k-1)-a (k-3) →
      z ∈ restrictedSumset ((((Finset.range k).image a).image (fun x => a (k-1)-x)).erase 0)) ∧
    (a (k-1)-a 2+10 ≤ 2*k ∨ a (k-1)-a 1-a 2+12 ≤ 2*k) ∧
    6 ≤ a 2 ∧ (a 1=1 → 8 ≤ a 2) := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  obtain ⟨hr,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation_value a k (by omega) h0 hs
    (indexed_generation a k (by omega) h0 hs heL)
  let b := fun i => l-a (k-1-i)
  have hbs : ∀ i j, i < j → j < k → b i < b j :=
    sorted_reflection_strict a k l hs (fun i hi => hb _ (hm i hi))
  have hb0 : b 0=0 := by dsimp [b,l]; simp
  have hb1 : b 1=l-a (k-2) := by dsimp [b]; congr 2 <;> omega
  have hb2 : b 2=l-a (k-3) := by dsimp [b]; congr 2 <;> omega
  have hB : A.image (fun x => l-x)=(Finset.range k).image b := sorted_reflection a k l
  have hBe : (((Finset.range k).image b).erase 0 \
      restrictedSumset (((Finset.range k).image b).erase 0)).card=2 := by
    rw [← hB,reflection_exposure A l (hm (k-1) (by omega)) hb]
    exact heR
  have hgenB := indexed_generation_value b k (by omega) hb0 hbs
    (indexed_generation b k (by omega) hb0 hbs hBe)
  have hgenR : ∀ z ∈ A.image (fun x => l-x), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun x => l-x)).erase 0) := by
    simpa only [hB,hb1,hb2] using hgenB
  have hsmall : ¬ (a 1=1 ∧ (a 2=2 ∨ a 2=3)) := by
    intro hn
    have hh := hSeeds k k14 ih A a l hc rfl hs h0 rfl hg hd (by omega)
      (Or.inl hn) hgen hgenR
    exact (Nat.not_le_of_lt hbad) hh
  have hexception : ¬ (a 1=2 ∧ a 2=3 ∧ a 3=5 ∧ a 4=7 ∧ a 5=8 ∧ a 6=9) := by
    intro hn
    have hh := hSeeds k k14 ih A a l hc rfl hs h0 rfl hg hd (by omega)
      (Or.inr (Or.inr hn)) hgen hgenR
    exact (Nat.not_le_of_lt hbad) hh
  obtain ⟨_,_,h3,h4,hupper,hlower⟩ := oriented_residual k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  have hne2 : a 1 ≠ 1 ∨ a 2 ≠ 2 := by omega
  have hne3 : a 1 ≠ 1 ∨ a 2 ≠ 3 := by omega
  have htail : l-a 2+10 ≤ 2*k ∨ l-a 1-a 2+12 ≤ 2*k := by
    rcases h4 with h4 | h4
    · rcases hlower h4 hne2 hne3 with hh | hh | hh
      · exact False.elim (hexception ⟨hh.1,hh.2.1,by omega,by omega,hh.2.2.1,hh.2.2.2⟩)
      · left; dsimp [l]; omega
      · right; dsimp [l]; omega
    · have := hupper h4 hne2
      left; dsimp [l]; omega
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  refine ⟨hgen,hgenR,htail,?_,?_⟩
  · change 2*k ≤ l+2 at hd
    rcases htail with htail | htail <;> omega
  · intro hx1
    change 2*k ≤ l+2 at hd
    rcases htail with htail | htail <;> omega

include hBoundary hCrossing hH1 hH2 hH3 in
private lemma canonical_contradiction (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n  <  k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ) (hk : 14 ≤ k) (hc : A.card=k)
    (hA : A=(Finset.range k).image a) (hs : ∀ i j, i < j → j < k → a i < a j)
    (h0 : a 0=0) (hl : a (k-1)=l) (hg : A.gcd id=1) (hd : 2*k ≤ l+2)
    (hbad : (restrictedSumset A).card  <  3*k-7)
    (hgen : ∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0))
    (hgenR : ∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0))
    (hy : 6 ≤ a 2) (hseed : a 1=1 → 8 ≤ a 2)
    (htail : l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) : False := by
  obtain ⟨K,j,p,hK,hj6,hjK,hp,hp9,hpk,hP⟩ := hCrossing A a k l ih hk hA hs h0 hl hg hd
    (by omega) hgen hgenR hy hseed htail
  let P := A.filter (fun z => z ≤ a (j+2))
  change P=(Finset.range (j+3)).image a ∧ _ at hP
  obtain ⟨hPA,hPc,hPg,hPgen,haj,haj1,haj2,hPeq,_⟩ := hP
  have hjk : j+3  <  k := by omega
  have hm (i : ℕ) (hi : i  <  k) : a i ∈ A := by
    rw [hA]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hPm (i : ℕ) (hi : i  <  j+3) : a i ∈ P := by
    rw [hPA]; exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hP0 : 0 ∈ P := h0 ▸ hPm 0 (by omega)
  have hPb : ∀ z ∈ P, z ≤ a (j+2) := fun z hz => (Finset.mem_filter.mp hz).2
  have hbefore : ∀ z ∈ P, z ≠ a (j+2) → z ≤ 2*p-5 := by
    intro z hz hn
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ j+2 := fun he => hn (congrArg a he)
    have hh := (indexed_le a k hs (by omega) (by omega)).mpr (show i ≤ j+1 by omega)
    omega
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have hmin : ∀ z ∈ P, 0  <  z → a 1 ≤ z := by
    intro z hz hz0
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; rw [he,h0] at hz0; omega
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hnext : ∀ z ∈ P, 0  <  z → z ≠ a 1 → a 2 ≤ z := by
    intro z hz hz0 hn
    rw [hPA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by intro he; rw [he,h0] at hz0; omega
    have hi1 : i ≠ 1 := fun he => hn (congrArg a he)
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hcanonical := hBoundary P p (a (j+2)) (a 1) (a 2) hp9 hPc hP0
    (hPm (j+2) (by omega)) hPb haj2
    ⟨haj ▸ hPm j (by omega),haj1 ▸ hPm (j+1) (by omega)⟩ hbefore
    (hPm 1 (by omega)) (hPm 2 (by omega)) hx hxy hmin hnext
    (by by_cases hx1 : a 1=1; exact Or.inr ⟨hx1,hseed hx1⟩; exact Or.inl ⟨by omega,hy⟩)
    hPgen hPg hPeq
  have h1P : 1 ∈ P := by rw [hcanonical]; simp
  have h1A : 1 ∈ A := (Finset.mem_filter.mp h1P).1
  have hrun : Finset.Icc (p-1) (p-1+(p-2)-1) ⊆ A := by
    intro z hz
    have hzI : z ∈ Finset.Icc (p-1) (2*p-4) := by
      have hz := Finset.mem_Icc.mp hz
      exact Finset.mem_Icc.mpr (by omega)
    have hzP : z ∈ P := by rw [hcanonical]; exact Finset.mem_union_right _ hzI
    exact (Finset.mem_filter.mp hzP).1
  have hsmall : ∀ z ∈ A, z  <  p-1 → z=0 ∨ z=1 := by
    intro z hz hzlt
    have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hz,by rcases haj2 with h | h <;> omega⟩
    rw [hcanonical] at hzP
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc] at hzP
    omega
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    rw [hA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-1 by omega)
    omega
  have hh := H4Overlap.outer_middle_run k hH1 hH2 hH3 ih A l (p-1) (p-2) (l+2-2*k)
    hc (h0 ▸ hm 0 (by omega)) h1A (hl ▸ hm (k-1) (by omega)) hb
    (by omega) (by omega) (by omega) hrun hsmall (by omega)
  omega

include hSeeds hBoundary hCrossing hH1 hH2 hH3 in
private lemma indexed_step (k : ℕ)
    (ih : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) → 3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 14 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i < j → j < k → a i < a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4) :
    3*k-7 ≤ (restrictedSumset ((Finset.range k).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7 := by omega
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i < k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  obtain ⟨hleft,hgen,hgenR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 ih a
    (by omega) h0 hs hg hd hsecond hbad
  let b := fun i => l-a (k-1-i)
  have hbs : ∀ i j, i < j → j < k → b i < b j :=
    sorted_reflection_strict a k l hs (fun i hi => hb _ (hm i hi))
  have hb0 : b 0=0 := by dsimp [b,l]; simp
  have hbl : b (k-1)=l := by dsimp [b]; simp only [Nat.sub_self,h0,Nat.sub_zero]
  have hb1 : b 1=l-a (k-2) := by dsimp [b]; congr 2 <;> omega
  have hb2 : b 2=l-a (k-3) := by dsimp [b]; congr 2 <;> omega
  have hbsecond : b (k-2)=l-a 1 := by dsimp [b]; congr 2 <;> omega
  have hB : A.image (fun x => l-x)=(Finset.range k).image b := sorted_reflection a k l
  have hbg : ((Finset.range k).image b).gcd id=1 := by
    rw [← hB,reflect_gcd A l (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega)) hb]
    exact hg
  have hbd : 2*k ≤ b (k-1)+2 := by rw [hbl]; exact hd
  have hbsecond' : 2*k ≤ b (k-2)+4 := by rw [hbsecond]; exact hleft
  have hbbad : (restrictedSumset ((Finset.range k).image b)).card < 3*k-7 := by
    rw [← hB,reflect_sum_card A l hb]
    exact hbad
  obtain ⟨hL,hR,_,hy,hseed⟩ := orientation hSeeds hH1 hH2 hH3 k ih a hk h0 hs hg hd hsecond hbad
  obtain ⟨_,_,htail,_,_⟩ := orientation hSeeds hH1 hH2 hH3 k ih b hk hb0 hbs hbg hbd hbsecond' hbbad
  rw [hbl,hb1,hb2] at htail
  exact canonical_contradiction hBoundary hCrossing hH1 hH2 hH3 k ih A a l hk hc rfl hs h0 rfl hg hd
    hbad hL hR hy hseed htail

end Assembly
end H4Main

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

theorem h4_from_fourteen
    (hSeeds : ∀ (k : ℕ), 14 ≤ k →
      (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ), X.card = n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) →
        X.gcd id = 1 → 2 * n ≤ d + 2 → (∃ a ∈ X, a ≠ d ∧ 2 * n ≤ a + 4) → 3 * n - 7 ≤ (restrictedSumset X).card) →
      ∀ (A : Finset ℕ) (a : ℕ → ℕ) (l : ℕ), A.card = k → A = (Finset.range k).image a →
        (∀ u v, u < v → v < k → a u < a v) → a 0 = 0 → a (k - 1) = l → A.gcd id = 1 → 2 * k ≤ l + 2 →
        2 * (k - 2) ≤ a (k - 2) →
        ((a 1 = 1 ∧ (a 2 = 2 ∨ a 2 = 3)) ∨ (l - a (k - 2) = 1 ∧ (l - a (k - 3) = 2 ∨ l - a (k - 3) = 3)) ∨
          (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 8 ∧ a 6 = 9)) →
        (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
        (∀ z ∈ A.image (fun x => l - x), z ≠ 0 → z ≠ l - a (k - 2) → z ≠ l - a (k - 3) →
          z ∈ restrictedSumset ((A.image (fun x => l - x)).erase 0)) →
        3 * k - 7 ≤ (restrictedSumset A).card)
    (hBoundary : ∀ (P : Finset ℕ) (p d x y : ℕ), 9 ≤ p → P.card = p → 0 ∈ P → d ∈ P → (∀ z ∈ P, z ≤ d) →
      (d = 2 * p - 4 ∨ d = 2 * p - 3) → (2 * p - 6 ∈ P ∧ 2 * p - 5 ∈ P) → (∀ z ∈ P, z ≠ d → z ≤ 2 * p - 5) →
      x ∈ P → y ∈ P → 0 < x → x < y → (∀ z ∈ P, 0 < z → x ≤ z) → (∀ z ∈ P, 0 < z → z ≠ x → y ≤ z) →
      ((2 ≤ x ∧ 6 ≤ y) ∨ (x = 1 ∧ 8 ≤ y)) →
      (∀ z ∈ P, z ≠ 0 → z ≠ x → z ≠ y → z ∈ restrictedSumset (P.erase 0)) →
      P.gcd id = 1 → (restrictedSumset P).card = 3 * p - 7 → P = {0, 1} ∪ Finset.Icc (p - 1) (2 * p - 4))
    (hCrossing : ∀ (A : Finset ℕ) (a : ℕ → ℕ) (k l : ℕ),
      (∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card) →
      (14 ≤ k) →
      (A=(Finset.range k).image a) →
      (∀ i j, i < j → j < k → a i < a j) →
      (a 0=0) →
      (a (k-1)=l) →
      (A.gcd id=1) →
      (2*k ≤ l+2) →
      ((restrictedSumset A).card ≤ 3*k-8) →
      (∀ z ∈ A, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (A.erase 0)) →
      (∀ z ∈ A.image (fun t => l-t), z ≠ 0 → z ≠ l-a (k-2) → z ≠ l-a (k-3) →
      z ∈ restrictedSumset ((A.image (fun t => l-t)).erase 0)) →
      (6 ≤ a 2) →
      (a 1=1 → 8 ≤ a 2) →
      (l-(l-a (k-3))+10 ≤ 2*k ∨ l-(l-a (k-2))-(l-a (k-3))+12 ≤ 2*k) →
      ∃ K j p, (K=k-3 ∨ K=k-4) ∧ 6 ≤ j ∧ j+4 ≤ K ∧ p=j+3 ∧
      9 ≤ p ∧ p+4 ≤ k ∧
      let P := A.filter (fun z => z ≤ a (j+2))
      P=(Finset.range (j+3)).image a ∧ P.card=p ∧ P.gcd id=1 ∧
      (∀ z ∈ P, z ≠ 0 → z ≠ a 1 → z ≠ a 2 → z ∈ restrictedSumset (P.erase 0)) ∧
      a j=2*p-6 ∧ a (j+1)=2*p-5 ∧ (a (j+2)=2*p-4 ∨ a (j+2)=2*p-3) ∧
      (restrictedSumset P).card=3*p-7 ∧ (1 ∉ A → 2 ≤ a 1 ∧ a (j+2)=2*p-3))
    (hH1 : OMA.R_arxiv_2608_04760_R1.H1) (hH2 : OMA.R_arxiv_2608_04760_R1.H2) (hH3 : OMA.R_arxiv_2608_04760_R1.H3)
    (hBase : ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), 14 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
      3 * A.card - 7 ≤ (restrictedSumset A).card := by
  have hall : ∀ k, ∀ (A : Finset ℕ) (l : ℕ), A.card=k → 8 ≤ k →
      0 ∈ A → l ∈ A → (∀ z ∈ A, z ≤ l) → A.gcd id=1 →
      2*k ≤ l+2 → (∃ z ∈ A, z ≠ l ∧ 2*k ≤ z+4) →
      3*k-7 ≤ (restrictedSumset A).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A l hc hk h0 hl hb hg hd hsecond
      by_cases hk13 : k ≤ 13
      · have hh := hBase A l (by omega) (by omega) h0 hl hb hg (by omega) (by simpa only [hc] using hsecond)
        simpa only [hc] using hh
      have hk14 : 14 ≤ k := by omega
      have smaller : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
          X.card=n → 0 ∈ X → d ∈ X → (∀ z ∈ X, z ≤ d) → X.gcd id=1 →
          2*n ≤ d+2 → (∃ z ∈ X, z ≠ d ∧ 2*n ≤ z+4) →
          3*n-7 ≤ (restrictedSumset X).card := by
        intro n hn hnk X d hX
        exact ih n hnk X d hX hn
      obtain ⟨a,hs,hA,ha0,hal⟩ := H4Residual.enumerate A k l (by omega) hc h0 hl hb
      have hpen : 2*k ≤ a (k-2)+4 := by
        obtain ⟨z,hz,hzn,hzlarge⟩ := hsecond
        rw [← hA] at hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        have hi := Finset.mem_range.mp hi
        have hin : i ≠ k-1 := by intro he; apply hzn; rw [he,hal]
        have hh := (H4Residual.indexed_le a k hs hi (by omega)).mpr (show i ≤ k-2 by omega)
        omega
      have hh := H4Main.indexed_step hSeeds hBoundary hCrossing hH1 hH2 hH3 k smaller a hk14 ha0 hs
        (by rwa [hA]) (by rwa [hal]) hpen
      rwa [hA] at hh
  intro A l hk h0 hl hb hg hd hsecond
  exact hall A.card A l rfl (by omega) h0 hl hb hg hd hsecond

end MainPart

/-! ## Assembly -/

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R1_H4_R1.H4 := by
  intro hS hB g0 hbase
  obtain ⟨g1, g2, g3⟩ := g0
  exact MainPart.h4_from_fourteen (hS g3) hB
    (fun A a k l S hk hA ha h0 hl hg hd hbad hgen hgenR hy hseed htail =>
      CrossingPart.H4Crossing.two_orientation_crossing A a k l g1 g2 g3 S hk hA ha h0 hl hg hd hbad hgen hgenR hy
        hseed htail)
    g1 g2 g3 hbase

end OMA.R_arxiv_2608_04760_R1_H4_R1_H4_R1
