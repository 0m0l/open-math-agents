import OMAReductions.R_arxiv_2608_04760_R1_H4_R1

/-!
# Reduction arxiv-2608.04760.R1.H4.R1.H3.R1

Credit: @gityosnax

Step H3 of arxiv-2608.04760.R1.H4.R1: the case `l ≥ 2k - 2`, `a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture for
`k = 12, 13`, given the bounds of the other three regimes and this case for `8 ≤ k ≤ 11`. Proved here: the residual
analysis of a least counterexample (peeling, reflection, generation from both ends, the seed and endpoint
conditions), which leaves a set described by its increasing enumeration `a` and that of its reflection. The two
steps are the finite reconstruction certificates for that residual class:

* H1: `k = 12`, at least 29 restricted sums;
* H2: `k = 13`, at least 32 restricted sums.

Written proof: Lemmas 18-27 and Proposition 28 of the accompanying notes.
-/

namespace OMA.R_arxiv_2608_04760_R1_H4_R1_H3_R1

/-- The residual class at `k = 12`: an increasing `a` with `a 0 = 0` and diameter at least 22, generated from both
ends, with the seed and endpoint conditions in both orientations, has at least 29 restricted sums. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 12).image a)).card

/-- The residual class at `k = 13`: an increasing `a` with `a 0 = 0` and diameter at least 24, generated from both
ends, with the seed and endpoint conditions in both orientations, has at least 32 restricted sums. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 13).image a)).card

/-! ## The residual analysis and the bridges -/

namespace AssemblyPart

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

-- Lemma 4. The permitted regime dependency is explicit.
private lemma reflection_h3 (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (A : Finset ℕ) (l x : ℕ)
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
private lemma mixed_sum_card (X Y : Finset ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card+Y.card-1 ≤ ((X.product Y).image (fun p => p.1+p.2)).card := by
  let u := X.max' hX
  let v := Y.min' hY
  have hu : u ∈ X := Finset.max'_mem _ hX
  have hv : v ∈ Y := Finset.min'_mem _ hY
  have hdis : Disjoint (X.image (fun a => a+v)) ((Y.erase v).image (fun b => u+b)) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp ht
    have hau := Finset.le_max' _ a ha
    have hvb := Finset.min'_le _ b (Finset.mem_of_mem_erase hb)
    have hbn := Finset.ne_of_mem_erase hb
    dsimp [u,v] at he ⊢
    omega
  have hsub : X.image (fun a => a+v) ∪ (Y.erase v).image (fun b => u+b) ⊆
      (X.product Y).image (fun p => p.1+p.2) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨ha,hv⟩,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨(u,b),Finset.mem_product.mpr ⟨hu,Finset.mem_of_mem_erase hb⟩,rfl⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (add_left_injective v),
    Finset.card_image_of_injective _ (add_right_injective u), Finset.card_erase_of_mem hv] at hh
  have := Finset.card_pos.mpr hY
  omega

private lemma separated_groups (X Y : Finset ℕ) (u v l : ℕ)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hbX : ∀ a ∈ X, a ≤ u) (hbY : ∀ b ∈ Y, v ≤ b ∧ b ≤ l)
    (hgap : 2*u < v) (hgap' : u+l < 2*v) :
    3*(X ∪ Y).card-7 ≤ (restrictedSumset (X ∪ Y)).card := by
  let M := (X.product Y).image (fun p => p.1+p.2)
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := hbX a ha
    have := hbY a hb
    omega
  have hM (s : ℕ) (hs : s ∈ M) : v ≤ s ∧ s ≤ u+l := by
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hs
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have := hbX a ha
    have := hbY b hb
    dsimp at he
    omega
  have hRX (s : ℕ) (hs : s ∈ restrictedSumset X) : s ≤ 2*u := by
    obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
    have := hbX a ha
    have := hbX b hb
    omega
  have hRY (s : ℕ) (hs : s ∈ restrictedSumset Y) : 2*v ≤ s := by
    obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
    have := hbY a ha
    have := hbY b hb
    omega
  have hd1 : Disjoint (restrictedSumset X) M := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have := hRX s hs
    have := hM s ht
    omega
  have hd2 : Disjoint (restrictedSumset X ∪ M) (restrictedSumset Y) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    have := hRY s ht
    rcases Finset.mem_union.mp hs with hs | hs
    · have := hRX s hs; omega
    · have := hM s hs; omega
  have hsub : (restrictedSumset X ∪ M) ∪ restrictedSumset Y ⊆ restrictedSumset (X ∪ Y) := by
    apply Finset.union_subset
    · apply Finset.union_subset (restricted_mono Finset.subset_union_left)
      intro s hs
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact add_mem_restrictedSumset (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
        (fun he => Finset.disjoint_left.mp hXY ha (he ▸ hb))
    · exact restricted_mono Finset.subset_union_right
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1] at hc
  have hm := mixed_sum_card X Y (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hx := two_mul_card_sub_three_le X hX
  have hy := two_mul_card_sub_three_le Y hY
  rw [Finset.card_union_of_disjoint hXY]
  change X.card+Y.card-1 ≤ M.card at hm
  omega

-- Reflection of an arbitrary deficient large-diameter input; cardinality minimality is unchanged.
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

private lemma four_insert_sumset (P : Finset ℕ) (a b c d : ℕ)
    (ha : a ∉ P) (hb : b ∉ P) (hc : c ∉ P) (hd : d ∉ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    restrictedSumset (insert a (insert b (insert c (insert d P)))) =
      restrictedSumset P ∪
      (P.image (fun z => a+z) ∪ P.image (fun z => b+z) ∪
        P.image (fun z => c+z) ∪ P.image (fun z => d+z)) ∪
      {a+b,a+c,a+d,b+c,b+d,c+d} := by
  rw [restricted_insert _ a (by simp [ha,hab,hac,had]),
    restricted_insert _ b (by simp [hb,hbc,hbd]),
    restricted_insert _ c (by simp [hc,hcd]),restricted_insert _ d hd]
  simp only [Finset.image_insert]
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

private lemma progression_cross_two (m t d : ℕ) :
    ((Finset.range (m+1)).image (fun i => i*d)).image (fun a => t+a) ∪
      ((Finset.range (m+1)).image (fun i => i*d)).image (fun a => t+d+a) =
      (Finset.range (m+2)).image (fun i => t+i*d) := by
  have he := progression_step_union m t d
  simpa only [Finset.image_image,Function.comp_def,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he

private lemma residue_image_disjoint (S T : Finset ℕ) (x y d : ℕ) (hne : x%d ≠ y%d) :
    Disjoint (S.image (fun i => x+i*d)) (T.image (fun i => y+i*d)) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
  have hh := congrArg (fun a => a%d) he
  rw [progression_residue,progression_residue] at hh
  exact hne hh.symm

-- Lemma 9. The displayed four exceptional elements are inserted into the progression.
private lemma family_two_sumset (m x y : ℕ) (hm : 3 ≤ m) (hx : 0 < x) (hxy : x < y) :
    restrictedSumset (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((Finset.range (m+1)).image (fun i => i*(x+y))))))) =
      ((Finset.Icc 1 (2*m-1)).image (fun i => i*(x+y)) ∪
       (Finset.range (m+2)).image (fun i => x+i*(x+y)) ∪
       (Finset.range (m+2)).image (fun i => y+i*(x+y))) ∪
       {2*x+(x+y),2*y+(x+y)} := by
  let d := x+y
  let P := (Finset.range (m+1)).image (fun i => i*d)
  let T := (Finset.Icc 1 (2*m-1)).image (fun i => i*d)
  let X := (Finset.range (m+2)).image (fun i => x+i*d)
  let Y := (Finset.range (m+2)).image (fun i => y+i*d)
  have hd : 0 < d := by dsimp [d]; omega
  have hxd : x < d := by dsimp [d]; omega
  have hyd : y < d := by dsimp [d]; omega
  have hnot (t : ℕ) (ht : 0 < t%d) : t ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have hh := congrArg (fun a => a%d) he
    simp only [Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod] at hh
    omega
  have hxP : x ∉ P := hnot x (by rwa [Nat.mod_eq_of_lt hxd])
  have hyP : y ∉ P := hnot y (by rw [Nat.mod_eq_of_lt hyd]; omega)
  have hxdP : x+d ∉ P := hnot (x+d) (by simpa [Nat.add_mod,Nat.mod_eq_of_lt hxd] using hx)
  have hydP : y+d ∉ P := hnot (y+d) (by simp [Nat.mod_eq_of_lt hyd]; omega)
  have hR : restrictedSumset P=T := by
    simpa only [Nat.zero_add,Nat.mul_zero] using restricted_progression m 0 d hd
  have hX := progression_cross_two m x d
  have hY := progression_cross_two m y d
  change P.image (fun a => x+a) ∪ P.image (fun a => x+d+a)=X at hX
  change P.image (fun a => y+a) ∪ P.image (fun a => y+d+a)=Y at hY
  have hsing (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) : i*d ∈ T :=
    Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr (by omega),rfl⟩
  have hdT : d ∈ T := by simpa using hsing 1 (by omega) (by omega)
  have h2dT : 2*d ∈ T := hsing 2 (by omega) (by omega)
  have h3dT : 3*d ∈ T := hsing 3 (by omega) (by omega)
  change restrictedSumset (insert x (insert (x+d) (insert y (insert (y+d) P)))) =
    (T ∪ X ∪ Y) ∪ {2*x+d,2*y+d}
  rw [four_insert_sumset P x (x+d) y (y+d) hxP hxdP hyP hydP
    (by omega) (by omega) (by dsimp [d]; omega) (by dsimp [d]; omega) (by omega) (by omega),hR]
  have hgroup : P.image (fun z => x+z) ∪ P.image (fun z => x+d+z) ∪
      P.image (fun z => y+z) ∪ P.image (fun z => y+d+z) = X ∪ Y := by
    rw [← hX,← hY]
    exact Finset.union_assoc _ _ _
  rw [hgroup]
  have h1 : x+(x+d)=2*x+d := by omega
  have h2 : x+y=d := rfl
  have h3 : x+(y+d)=2*d := by dsimp [d]; omega
  have h4 : x+d+y=2*d := by dsimp [d]; omega
  have h5 : x+d+(y+d)=3*d := by dsimp [d]; omega
  have h6 : y+(y+d)=2*y+d := by omega
  rw [h1,h2,h3,h4,h5,h6]
  ext s
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hh
    rcases hh with hh | hh
    · tauto
    · rcases hh with hh | hh | hh | hh | hh | hh
      · tauto
      · subst s; tauto
      · subst s; tauto
      · subst s; tauto
      · subst s; tauto
      · tauto
  · tauto

private lemma family_two (m x y : ℕ) (hm : 3 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((Finset.range (m+1)).image (fun i => i*(x+y))))))).card=m+5 ∧
    (restrictedSumset (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((Finset.range (m+1)).image (fun i => i*(x+y)))))))).card =
      if y=2*x then 4*m+3 else 4*m+5 := by
  let d := x+y
  let P := (Finset.range (m+1)).image (fun i => i*d)
  let T := (Finset.Icc 1 (2*m-1)).image (fun i => i*d)
  let X := (Finset.range (m+2)).image (fun i => x+i*d)
  let Y := (Finset.range (m+2)).image (fun i => y+i*d)
  have hd : 0 < d := by dsimp [d]; omega
  have hxd : x < d := by dsimp [d]; omega
  have hyd : y < d := by dsimp [d]; omega
  have hnot (t : ℕ) (ht : 0 < t%d) : t ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hh
    have hh := congrArg (fun a => a%d) he
    simp only [Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod] at hh
    omega
  have hxP : x ∉ P := hnot x (by rwa [Nat.mod_eq_of_lt hxd])
  have hyP : y ∉ P := hnot y (by rw [Nat.mod_eq_of_lt hyd]; omega)
  have hxdP : x+d ∉ P := hnot (x+d) (by simpa [Nat.add_mod,Nat.mod_eq_of_lt hxd] using hx)
  have hydP : y+d ∉ P := hnot (y+d) (by simp [Nat.mod_eq_of_lt hyd]; omega)
  have hPc : P.card=m+1 := by
    rw [Finset.card_image_of_injective _ (fun a b he => Nat.eq_of_mul_eq_mul_right hd he),Finset.card_range]
  constructor
  · change (insert x (insert (x+d) (insert y (insert (y+d) P)))).card=m+5
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,by omega,by dsimp [d]; omega,hxP⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by dsimp [d]; omega,by omega,hxdP⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,hyP⟩),
      Finset.card_insert_of_notMem hydP,hPc]
  · rw [family_two_sumset m x y hm hx hxy]
    change ((T ∪ X ∪ Y) ∪ {2*x+d,2*y+d}).card = _
    have hTX : Disjoint T X := by
      simpa only [Nat.zero_add] using residue_image_disjoint (Finset.Icc 1 (2*m-1))
        (Finset.range (m+2)) 0 x d (by rw [Nat.zero_mod,Nat.mod_eq_of_lt hxd]; omega)
    have hTY : Disjoint T Y := by
      simpa only [Nat.zero_add] using residue_image_disjoint (Finset.Icc 1 (2*m-1))
        (Finset.range (m+2)) 0 y d (by rw [Nat.zero_mod,Nat.mod_eq_of_lt hyd]; omega)
    have hXY : Disjoint X Y := residue_image_disjoint _ _ x y d
      (by rw [Nat.mod_eq_of_lt hxd,Nat.mod_eq_of_lt hyd]; omega)
    have hTc : T.card=2*m-1 := by
      rw [Finset.card_image_of_injective _ (fun a b he => Nat.eq_of_mul_eq_mul_right hd he),Nat.card_Icc]
      omega
    have hXc : X.card=m+2 := by
      rw [Finset.card_image_of_injective _ (progression_injective x d hd),Finset.card_range]
    have hYc : Y.card=m+2 := by
      rw [Finset.card_image_of_injective _ (progression_injective y d hd),Finset.card_range]
    have hbase : (T ∪ X ∪ Y).card=4*m+3 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hTY,hXY⟩),
        Finset.card_union_of_disjoint hTX,hTc,hXc,hYc]
      omega
    by_cases he : y=2*x
    · rw [if_pos he]
      have hU : ({2*x+d,2*y+d} : Finset ℕ) ⊆ T ∪ X ∪ Y := by
        intro s hs
        simp only [Finset.mem_insert,Finset.mem_singleton] at hs
        rcases hs with hs | hs <;> subst s
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨1,Finset.mem_range.mpr (by omega),by omega⟩
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨2,Finset.mem_range.mpr (by omega),by dsimp [d]; omega⟩
      rw [Finset.union_eq_left.mpr hU,hbase]
    · rw [if_neg he]
      have hmodT (s : ℕ) (hs : s ∈ T) : s%d=0 := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
        simp
      have hmodX (s : ℕ) (hs : s ∈ X) : s%d=x := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
        rw [progression_residue,Nat.mod_eq_of_lt hxd]
      have hmodY (s : ℕ) (hs : s ∈ Y) : s%d=y := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
        rw [progression_residue,Nat.mod_eq_of_lt hyd]
      have hmod1 : (2*x+d)%d=2*x := by
        rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by dsimp [d]; omega)]
      have hmod2 : (2*y+d)%d=y-x := by
        have hh : 2*y+d=(y-x)+2*d := by dsimp [d]; omega
        rw [hh,progression_residue,Nat.mod_eq_of_lt (by dsimp [d]; omega)]
      have hdis : Disjoint (T ∪ X ∪ Y) ({2*x+d,2*y+d} : Finset ℕ) := by
        apply Finset.disjoint_left.mpr
        intro s hs ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with ht | ht <;> subst s
        · rcases Finset.mem_union.mp hs with hs | hs
          · rcases Finset.mem_union.mp hs with hs | hs
            · have := hmodT _ hs; omega
            · have := hmodX _ hs; omega
          · have := hmodY _ hs; omega
        · rcases Finset.mem_union.mp hs with hs | hs
          · rcases Finset.mem_union.mp hs with hs | hs
            · have := hmodT _ hs; omega
            · have := hmodX _ hs; omega
          · have := hmodY _ hs; omega
      rw [Finset.card_union_of_disjoint hdis,hbase,Finset.card_pair (by omega)]

end H4Families
namespace H4Induction

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic

-- Lemma 10. No statement at cardinality seven is assumed or obtained.
private lemma usable_induction (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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
private lemma peeling (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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
private lemma four_new_sums (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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
private lemma four_new_branch (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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
end H4Overlap
namespace H4Residual

open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

-- Lemma 23, exact loss for any deletion.
end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

private lemma counterexample_endpoints (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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

private lemma counterexample_fourth (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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

-- The numerical part of Lemma 27. The no-split condition is needed only at the first gap.
private lemma nonspecial_diameter (k l x y : ℕ) (hk : 12 ≤ k) (hx : 0 < x) (hxy : x < y)
    (hgap : y ≤ 2*x ∨ 2*y ≤ x+l)
    (hbranch : (x+2*y ≤ l ∧ l-y ≤ 2*k-10) ∨
      (2*x+y ≤ l ∧ (l-y ≤ 2*k-10 ∨ l-x-y ≤ 2*k-12))) :
    l ≤ 10*k-60 := by
  rcases hbranch with ⟨hf,ht⟩ | ⟨hf,ht | ht⟩ <;> omega

private lemma generated_fibonacci (a : ℕ → ℕ) (k : ℕ)
    (h1 : a 1 ≤ 2) (h2 : a 2 ≤ 3)
    (hgen : ∀ r, 3 ≤ r → r < k → a r ≤ a (r-1)+a (r-2)) :
    ∀ r, 1 ≤ r → r < k → a r ≤ Nat.fib (r+2) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hrk
    by_cases hr1 : r=1
    · subst r
      exact h1
    by_cases hr2 : r=2
    · subst r
      exact h2
    have hprev := ih (r-1) (by omega) (by omega) (by omega)
    have hprev2 := ih (r-2) (by omega) (by omega) (by omega)
    have hg := hgen r (by omega) hrk
    have he1 : r-1+2=r+1 := by omega
    have he2 : r-2+2=r := by omega
    rw [he1] at hprev
    rw [he2] at hprev2
    rw [Nat.fib_add_two]
    omega

private lemma linear_le_fibonacci (k : ℕ) (hk : 12 ≤ k) : 10*k-60 ≤ Nat.fib (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hm := Nat.fib_mono hk
    have hsmall : 10 ≤ Nat.fib 12 := by decide
    change 10*(k+1)-60 ≤ Nat.fib (k+2)
    rw [Nat.fib_add_two]
    omega

private lemma c12_diameter (a : ℕ → ℕ) (k l : ℕ) (hk : 12 ≤ k) (hl : a (k-1)=l)
    (hgen : ∀ r, 3 ≤ r → r < k → a r ≤ a (r-1)+a (r-2))
    (hseed : (a 1 ≤ 2 ∧ a 2 ≤ 3) ∨ l ≤ 10*k-60) :
    l ≤ Nat.fib (k+1) := by
  rcases hseed with ⟨h1,h2⟩ | hsmall
  · have h := generated_fibonacci a k h1 h2 hgen (k-1) (by omega) (by omega)
    have he : k-1+2=k+1 := by omega
    simpa only [hl,he] using h
  · exact hsmall.trans (linear_le_fibonacci k hk)

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

end H4Residual
namespace H4Residual

private lemma coefficient_generation (C S : List (ℕ × ℕ)) (a : ℕ → ℕ)
    (x y n o z : ℕ)
    (hv : ∀ i, o < i → i < n → ∃ c ∈ C, a i=c.1*x+c.2*y)
    (hs : ∀ i j, i < j → j < n → a i < a j)
    (hz : ∃ p q, o < p ∧ p < q ∧ q < n ∧ z=a p+a q)
    (hc : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → (c.1+d.1,c.2+d.2) ∈ S) :
    z ∈ S.map (fun c => c.1*x+c.2*y) := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hz
  obtain ⟨c,hcC,hep⟩ := hv p hp (by omega)
  obtain ⟨d,hdC,heq⟩ := hv q (by omega) hq
  have hcd : c ≠ d := by
    intro hh
    have hlt := hs p q hpq hq
    subst d
    omega
  refine List.mem_map.mpr ⟨(c.1+d.1,c.2+d.2),hc c hcC d hdC hcd,?_⟩
  dsimp only
  rw [Nat.add_mul,Nat.add_mul]
  omega

set_option maxHeartbeats 2000000 in
private lemma regular_step_7 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h7k : 7 < k) : a 7=3*(x+y) := by
  have hlt := hstrict 6 7 (by omega) h7k
  rw [h6] at hlt
  have hsA : a 7=1*x+1*y ∨ a 7=1*x+2*y ∨ a 7=1*x+3*y ∨ a 7=2*x+1*y ∨ a 7=2*x+2*y ∨ a 7=2*x+3*y ∨ a 7=3*x+1*y ∨ a 7=3*x+2*y ∨ a 7=3*x+3*y ∨ a 7=3*x+4*y ∨ a 7=4*x+3*y := by
    have hv : ∀ i, 0 < i → i < 7 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3)] a x y 7 0 (a 7) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 7 (by omega) h7k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 7+x=1*x+2*y ∨ a 7+x=1*x+3*y ∨ a 7+x=2*x+2*y ∨ a 7+x=2*x+3*y ∨ a 7+x=3*x+2*y ∨ a 7+x=3*x+3*y ∨ a 7+x=3*x+4*y ∨ a 7+x=4*x+3*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 7 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3)] a x y 7 1 (a 7+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 7 (by omega) h7k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 7+y=2*x+3*y ∨ a 7+y=3*x+2*y ∨ a 7+y=3*x+3*y ∨ a 7+y=3*x+4*y ∨ a 7+y=4*x+3*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 7 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2)] [(2,3),(3,2),(3,3),(3,4),(4,3)] a x y 7 2 (a 7+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 7 (by omega) h7k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn3
      linarith only [hh, hc]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn3
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_8 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h8k : 8 < k) : a 8=4*(x+y) := by
  have hlt := hstrict 7 8 (by omega) h8k
  rw [e7] at hlt
  have hsA : a 8=1*x+1*y ∨ a 8=1*x+2*y ∨ a 8=1*x+3*y ∨ a 8=2*x+1*y ∨ a 8=2*x+2*y ∨ a 8=2*x+3*y ∨ a 8=3*x+1*y ∨ a 8=3*x+2*y ∨ a 8=3*x+3*y ∨ a 8=3*x+4*y ∨ a 8=4*x+3*y ∨ a 8=4*x+4*y ∨ a 8=4*x+5*y ∨ a 8=5*x+4*y ∨ a 8=5*x+5*y := by
    have hv : ∀ i, 0 < i → i < 8 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 0 (a 8) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 8 (by omega) h8k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 8+x=1*x+2*y ∨ a 8+x=1*x+3*y ∨ a 8+x=2*x+2*y ∨ a 8+x=2*x+3*y ∨ a 8+x=3*x+2*y ∨ a 8+x=3*x+3*y ∨ a 8+x=3*x+4*y ∨ a 8+x=4*x+3*y ∨ a 8+x=4*x+4*y ∨ a 8+x=4*x+5*y ∨ a 8+x=5*x+4*y ∨ a 8+x=5*x+5*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 8 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 1 (a 8+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 8 (by omega) h8k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 8+y=2*x+3*y ∨ a 8+y=3*x+2*y ∨ a 8+y=3*x+3*y ∨ a 8+y=3*x+4*y ∨ a 8+y=4*x+3*y ∨ a 8+y=4*x+4*y ∨ a 8+y=4*x+5*y ∨ a 8+y=5*x+4*y ∨ a 8+y=5*x+5*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 8 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 2 (a 8+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 8 (by omega) h8k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_9 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h9k : 9 < k) : a 9=5*(x+y) := by
  have hlt := hstrict 8 9 (by omega) h9k
  rw [e8] at hlt
  have hsA : a 9=1*x+1*y ∨ a 9=1*x+2*y ∨ a 9=1*x+3*y ∨ a 9=2*x+1*y ∨ a 9=2*x+2*y ∨ a 9=2*x+3*y ∨ a 9=3*x+1*y ∨ a 9=3*x+2*y ∨ a 9=3*x+3*y ∨ a 9=3*x+4*y ∨ a 9=4*x+3*y ∨ a 9=4*x+4*y ∨ a 9=4*x+5*y ∨ a 9=5*x+4*y ∨ a 9=5*x+5*y ∨ a 9=5*x+6*y ∨ a 9=6*x+5*y ∨ a 9=6*x+6*y ∨ a 9=7*x+7*y := by
    have hv : ∀ i, 0 < i → i < 9 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 0 (a 9) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 9 (by omega) h9k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 9+x=1*x+2*y ∨ a 9+x=1*x+3*y ∨ a 9+x=2*x+2*y ∨ a 9+x=2*x+3*y ∨ a 9+x=3*x+2*y ∨ a 9+x=3*x+3*y ∨ a 9+x=3*x+4*y ∨ a 9+x=4*x+3*y ∨ a 9+x=4*x+4*y ∨ a 9+x=4*x+5*y ∨ a 9+x=5*x+4*y ∨ a 9+x=5*x+5*y ∨ a 9+x=5*x+6*y ∨ a 9+x=6*x+5*y ∨ a 9+x=6*x+6*y ∨ a 9+x=7*x+7*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 9 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 1 (a 9+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 9 (by omega) h9k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 9+y=2*x+3*y ∨ a 9+y=3*x+2*y ∨ a 9+y=3*x+3*y ∨ a 9+y=3*x+4*y ∨ a 9+y=4*x+3*y ∨ a 9+y=4*x+4*y ∨ a 9+y=4*x+5*y ∨ a 9+y=5*x+4*y ∨ a 9+y=5*x+5*y ∨ a 9+y=5*x+6*y ∨ a 9+y=6*x+5*y ∨ a 9+y=6*x+6*y ∨ a 9+y=7*x+7*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 9 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 2 (a 9+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 9 (by omega) h9k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_10 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h10k : 10 < k) : a 10=6*(x+y) := by
  have hlt := hstrict 9 10 (by omega) h10k
  rw [e9] at hlt
  have hsA : a 10=1*x+1*y ∨ a 10=1*x+2*y ∨ a 10=1*x+3*y ∨ a 10=2*x+1*y ∨ a 10=2*x+2*y ∨ a 10=2*x+3*y ∨ a 10=3*x+1*y ∨ a 10=3*x+2*y ∨ a 10=3*x+3*y ∨ a 10=3*x+4*y ∨ a 10=4*x+3*y ∨ a 10=4*x+4*y ∨ a 10=4*x+5*y ∨ a 10=5*x+4*y ∨ a 10=5*x+5*y ∨ a 10=5*x+6*y ∨ a 10=6*x+5*y ∨ a 10=6*x+6*y ∨ a 10=6*x+7*y ∨ a 10=7*x+6*y ∨ a 10=7*x+7*y ∨ a 10=8*x+8*y ∨ a 10=9*x+9*y := by
    have hv : ∀ i, 0 < i → i < 10 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 0 (a 10) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 10 (by omega) h10k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 10+x=1*x+2*y ∨ a 10+x=1*x+3*y ∨ a 10+x=2*x+2*y ∨ a 10+x=2*x+3*y ∨ a 10+x=3*x+2*y ∨ a 10+x=3*x+3*y ∨ a 10+x=3*x+4*y ∨ a 10+x=4*x+3*y ∨ a 10+x=4*x+4*y ∨ a 10+x=4*x+5*y ∨ a 10+x=5*x+4*y ∨ a 10+x=5*x+5*y ∨ a 10+x=5*x+6*y ∨ a 10+x=6*x+5*y ∨ a 10+x=6*x+6*y ∨ a 10+x=6*x+7*y ∨ a 10+x=7*x+6*y ∨ a 10+x=7*x+7*y ∨ a 10+x=8*x+8*y ∨ a 10+x=9*x+9*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 10 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 1 (a 10+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 10 (by omega) h10k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 10+y=2*x+3*y ∨ a 10+y=3*x+2*y ∨ a 10+y=3*x+3*y ∨ a 10+y=3*x+4*y ∨ a 10+y=4*x+3*y ∨ a 10+y=4*x+4*y ∨ a 10+y=4*x+5*y ∨ a 10+y=5*x+4*y ∨ a 10+y=5*x+5*y ∨ a 10+y=5*x+6*y ∨ a 10+y=6*x+5*y ∨ a 10+y=6*x+6*y ∨ a 10+y=6*x+7*y ∨ a 10+y=7*x+6*y ∨ a 10+y=7*x+7*y ∨ a 10+y=8*x+8*y ∨ a 10+y=9*x+9*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 10 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 2 (a 10+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 10 (by omega) h10k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_11 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (e10 : a 10=6*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h11k : 11 < k) : a 11=7*(x+y) := by
  have hlt := hstrict 10 11 (by omega) h11k
  rw [e10] at hlt
  have hsA : a 11=1*x+1*y ∨ a 11=1*x+2*y ∨ a 11=1*x+3*y ∨ a 11=2*x+1*y ∨ a 11=2*x+2*y ∨ a 11=2*x+3*y ∨ a 11=3*x+1*y ∨ a 11=3*x+2*y ∨ a 11=3*x+3*y ∨ a 11=3*x+4*y ∨ a 11=4*x+3*y ∨ a 11=4*x+4*y ∨ a 11=4*x+5*y ∨ a 11=5*x+4*y ∨ a 11=5*x+5*y ∨ a 11=5*x+6*y ∨ a 11=6*x+5*y ∨ a 11=6*x+6*y ∨ a 11=6*x+7*y ∨ a 11=7*x+6*y ∨ a 11=7*x+7*y ∨ a 11=7*x+8*y ∨ a 11=8*x+7*y ∨ a 11=8*x+8*y ∨ a 11=9*x+9*y ∨ a 11=10*x+10*y ∨ a 11=11*x+11*y := by
    have hv : ∀ i, 0 < i → i < 11 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 0 (a 11) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 11 (by omega) h11k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 11+x=1*x+2*y ∨ a 11+x=1*x+3*y ∨ a 11+x=2*x+2*y ∨ a 11+x=2*x+3*y ∨ a 11+x=3*x+2*y ∨ a 11+x=3*x+3*y ∨ a 11+x=3*x+4*y ∨ a 11+x=4*x+3*y ∨ a 11+x=4*x+4*y ∨ a 11+x=4*x+5*y ∨ a 11+x=5*x+4*y ∨ a 11+x=5*x+5*y ∨ a 11+x=5*x+6*y ∨ a 11+x=6*x+5*y ∨ a 11+x=6*x+6*y ∨ a 11+x=6*x+7*y ∨ a 11+x=7*x+6*y ∨ a 11+x=7*x+7*y ∨ a 11+x=7*x+8*y ∨ a 11+x=8*x+7*y ∨ a 11+x=8*x+8*y ∨ a 11+x=9*x+9*y ∨ a 11+x=10*x+10*y ∨ a 11+x=11*x+11*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 11 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 1 (a 11+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 11 (by omega) h11k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 11+y=2*x+3*y ∨ a 11+y=3*x+2*y ∨ a 11+y=3*x+3*y ∨ a 11+y=3*x+4*y ∨ a 11+y=4*x+3*y ∨ a 11+y=4*x+4*y ∨ a 11+y=4*x+5*y ∨ a 11+y=5*x+4*y ∨ a 11+y=5*x+5*y ∨ a 11+y=5*x+6*y ∨ a 11+y=6*x+5*y ∨ a 11+y=6*x+6*y ∨ a 11+y=6*x+7*y ∨ a 11+y=7*x+6*y ∨ a 11+y=7*x+7*y ∨ a 11+y=7*x+8*y ∨ a 11+y=8*x+7*y ∨ a 11+y=8*x+8*y ∨ a 11+y=9*x+9*y ∨ a 11+y=10*x+10*y ∨ a 11+y=11*x+11*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 11 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 2 (a 11+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 11 (by omega) h11k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_12 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (e10 : a 10=6*(x+y))
    (e11 : a 11=7*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h12k : 12 < k) : a 12=8*(x+y) := by
  have hlt := hstrict 11 12 (by omega) h12k
  rw [e11] at hlt
  have hsA : a 12=1*x+1*y ∨ a 12=1*x+2*y ∨ a 12=1*x+3*y ∨ a 12=2*x+1*y ∨ a 12=2*x+2*y ∨ a 12=2*x+3*y ∨ a 12=3*x+1*y ∨ a 12=3*x+2*y ∨ a 12=3*x+3*y ∨ a 12=3*x+4*y ∨ a 12=4*x+3*y ∨ a 12=4*x+4*y ∨ a 12=4*x+5*y ∨ a 12=5*x+4*y ∨ a 12=5*x+5*y ∨ a 12=5*x+6*y ∨ a 12=6*x+5*y ∨ a 12=6*x+6*y ∨ a 12=6*x+7*y ∨ a 12=7*x+6*y ∨ a 12=7*x+7*y ∨ a 12=7*x+8*y ∨ a 12=8*x+7*y ∨ a 12=8*x+8*y ∨ a 12=8*x+9*y ∨ a 12=9*x+8*y ∨ a 12=9*x+9*y ∨ a 12=10*x+10*y ∨ a 12=11*x+11*y ∨ a 12=12*x+12*y ∨ a 12=13*x+13*y := by
    have hv : ∀ i, 0 < i → i < 12 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 0 (a 12) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 12 (by omega) h12k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 12+x=1*x+2*y ∨ a 12+x=1*x+3*y ∨ a 12+x=2*x+2*y ∨ a 12+x=2*x+3*y ∨ a 12+x=3*x+2*y ∨ a 12+x=3*x+3*y ∨ a 12+x=3*x+4*y ∨ a 12+x=4*x+3*y ∨ a 12+x=4*x+4*y ∨ a 12+x=4*x+5*y ∨ a 12+x=5*x+4*y ∨ a 12+x=5*x+5*y ∨ a 12+x=5*x+6*y ∨ a 12+x=6*x+5*y ∨ a 12+x=6*x+6*y ∨ a 12+x=6*x+7*y ∨ a 12+x=7*x+6*y ∨ a 12+x=7*x+7*y ∨ a 12+x=7*x+8*y ∨ a 12+x=8*x+7*y ∨ a 12+x=8*x+8*y ∨ a 12+x=8*x+9*y ∨ a 12+x=9*x+8*y ∨ a 12+x=9*x+9*y ∨ a 12+x=10*x+10*y ∨ a 12+x=11*x+11*y ∨ a 12+x=12*x+12*y ∨ a 12+x=13*x+13*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 12 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 1 (a 12+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 12 (by omega) h12k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 12+y=2*x+3*y ∨ a 12+y=3*x+2*y ∨ a 12+y=3*x+3*y ∨ a 12+y=3*x+4*y ∨ a 12+y=4*x+3*y ∨ a 12+y=4*x+4*y ∨ a 12+y=4*x+5*y ∨ a 12+y=5*x+4*y ∨ a 12+y=5*x+5*y ∨ a 12+y=5*x+6*y ∨ a 12+y=6*x+5*y ∨ a 12+y=6*x+6*y ∨ a 12+y=6*x+7*y ∨ a 12+y=7*x+6*y ∨ a 12+y=7*x+7*y ∨ a 12+y=7*x+8*y ∨ a 12+y=8*x+7*y ∨ a 12+y=8*x+8*y ∨ a 12+y=8*x+9*y ∨ a 12+y=9*x+8*y ∨ a 12+y=9*x+9*y ∨ a 12+y=10*x+10*y ∨ a 12+y=11*x+11*y ∨ a 12+y=12*x+12*y ∨ a 12+y=13*x+13*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 12 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 2 (a 12+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 12 (by omega) h12k) (by decide +kernel)
    simpa only [List.map,List.mem_cons,List.not_mem_nil,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


private lemma regular_through_thirteen (a : ℕ → ℕ) (k x y : ℕ) (hk : k ≤ 13)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q) :
    ∀ i, 7 ≤ i → i < k → a i=(i-4)*(x+y) := by
  have h7 (h7k : 7 < k) : a 7=3*(x+y) :=
    regular_step_7 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6  hstrict hA hB hC h7k
  have h8 (h8k : 8 < k) : a 8=4*(x+y) :=
    regular_step_8 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) hstrict hA hB hC h8k
  have h9 (h9k : 9 < k) : a 9=5*(x+y) :=
    regular_step_9 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) hstrict hA hB hC h9k
  have h10 (h10k : 10 < k) : a 10=6*(x+y) :=
    regular_step_10 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) hstrict hA hB hC h10k
  have h11 (h11k : 11 < k) : a 11=7*(x+y) :=
    regular_step_11 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) (h10 (by omega)) hstrict hA hB hC h11k
  have h12 (h12k : 12 < k) : a 12=8*(x+y) :=
    regular_step_12 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) (h10 (by omega)) (h11 (by omega)) hstrict hA hB hC h12k
  intro i hi hik
  have hiU : i ≤ 12 := by omega
  interval_cases i
  · exact h7 hik
  · exact h8 hik
  · exact h9 hik
  · exact h10 hik
  · exact h11 hik
  · exact h12 hik

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

private lemma indexed_tail_bound (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

private lemma regular_family_indexed (a : ℕ → ℕ) (k x y : ℕ) (hk : 8 ≤ k)
    (h0 : a 0=0) (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y)
    (h4 : a 4=2*x+y) (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hr : ∀ i, 7 ≤ i → i<k → a i=(i-4)*(x+y)) :
    (Finset.range k).image a =
      insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
        ((Finset.range (k-4)).image (fun i => i*(x+y)))))) := by
  ext z
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hi7 : i<7
    · interval_cases i
      · right; right; right; right; exact ⟨0,by omega,by simp [h0]⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · right; right; right; right; exact ⟨1,by omega,by simp [h3]⟩
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · right; right; right; right; exact ⟨2,by omega,h6.symm⟩
    · right; right; right; right
      exact ⟨i-4,by omega,(hr i (by omega) hi).symm⟩
  · intro hz
    rcases hz with h | h | h | h | ⟨i,hi,he⟩
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨4,by omega,by omega⟩
    · exact ⟨2,by omega,by omega⟩
    · exact ⟨5,by omega,by omega⟩
    · by_cases hi3 : i<3
      · interval_cases i
        · exact ⟨0,by omega,by simpa [h0] using he⟩
        · exact ⟨3,by omega,by simpa [h3] using he⟩
        · exact ⟨6,by omega,h6.trans he⟩
      · refine ⟨i+4,by omega,?_⟩
        rw [hr (i+4) (by omega) (by omega)]
        simpa only [Nat.add_sub_cancel] using he

private lemma triple_exception_through_thirteen (a : ℕ → ℕ) (k x y : ℕ)
    (hk : 8 ≤ k) (hk13 : k ≤ 13) (hx : 0 < x) (hxy : x<y)
    (hcop : Nat.gcd x y=1) (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h0 : a 0=0) (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7) :
    x=2 ∧ y=3 ∧ a 5=8 ∧ a 6=9 := by
  obtain ⟨h5,h6 | ⟨hx2,hy3,ha6⟩⟩ := three_generation_first_seven a k x y (by omega)
    hx hxy hcop hne2 hne3 h1 h2 h3 h4 (hs 4 5 (by omega) (by omega))
    (hs 5 6 (by omega) (by omega)) hA hB hC
  · have hn2 := H4Families.coprime_not_double x y hcop hne2
    have hn3 := coprime_not_triple x y hcop hne3
    have hr := regular_through_thirteen a k x y hk13 hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 hs hA hB hC
    have he := regular_family_indexed a k x y hk h0 h1 h2 h3 h4 h5 h6 hr
    have hh := (H4Families.family_two (k-5) x y (by omega) hx hxy).2
    have hei : k-5+1=k-4 := by omega
    rw [hei,← he,if_neg hn2] at hh
    omega
  · exact ⟨hx2,hy3,by omega,ha6⟩

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

private lemma indexed_counterexample_endpoints (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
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

private lemma indexed_no_gap (a : ℕ → ℕ) (k : ℕ) (hk : 4 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7) :
    a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1) := by
  let X := (Finset.range 2).image a
  let Y := (Finset.Ico 2 k).image a
  have hX : X.card=2 := by rw [sorted_image_card a k _ hs (by intro i hi; have := Finset.mem_range.mp hi; omega),Finset.card_range]
  have hY : Y.card=k-2 := indexed_tail_card a k 2 hs
  have hu : X ∪ Y=(Finset.range k).image a := by
    rw [← Finset.image_union]
    congr 1
    ext i
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  have hXb : ∀ z ∈ X, z ≤ a 1 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hYb : ∀ z ∈ Y, a 2 ≤ z ∧ z ≤ a (k-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_Ico.mp hi
    exact ⟨(indexed_le a k hs (by omega) hi.2).mpr hi.1,
      (indexed_le a k hs hi.2 (by omega)).mpr (by omega)⟩
  by_contra hn
  push Not at hn
  have hh := separated_groups X Y (a 1) (a 2) (a (k-1)) (by omega) (by omega) hXb hYb (by omega) (by omega)
  rw [hu,sorted_image_card a k _ hs (by simp),Finset.card_range] at hh
  omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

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

private lemma oriented_residual_through_thirteen (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 12 ≤ k) (hk13 : k ≤ 13) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ((Finset.range k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((Finset.range k).image a)).card < 3*k-7) :
    (∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) ∧
    Nat.gcd (a 1) (a 2)=1 ∧ a 3=a 1+a 2 ∧
    (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) ∧
    (a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10) ∧
    (a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12) ∧
    (a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1)) := by
  let A := (Finset.range k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),Finset.card_range]
  have hA0 : 0 ∈ A := h0 ▸ hm 0 (by omega)
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  obtain ⟨_,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 SmallerH4 a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation a k (by omega) h0 hs heL
  have hgenV := indexed_generation_value a k (by omega) h0 hs hgen
  have hcop : Nat.gcd (a 1) (a 2)=1 := by
    rw [← generated_gcd A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega)) hgenV]
    exact hg
  obtain ⟨hthird,hfourth⟩ := indexed_initial a k (by omega) hs hgen
  refine ⟨hgen,hcop,hthird,hfourth,?_,?_,indexed_no_gap a k (by omega) hs hbad⟩
  · intro h4 hne
    have hprefix : ∀ z ∈ A, z<a 1+2*a 2 → z=0 ∨ z=a 1 ∨ z=a 2 ∨ z=a 1+a 2 := by
      intro z hz hz4
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have hi := Finset.mem_range.mp hi
      have hi4 : i<4 := by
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
    have hbad1 : (restrictedSumset ((Finset.Ico 1 k).image a)).card+2 < 3*k-7 := by
      have hh : (restrictedSumset A).card < 3*k-7 := hbad
      rwa [hcount] at hh
    have hn2 := H4Families.coprime_not_double (a 1) (a 2) hcop hne2
    have hn3 := coprime_not_triple (a 1) (a 2) hcop hne3
    obtain ⟨hB,hC,_,_⟩ := three_generation_conditions a k (a 1) (a 2) (by omega) hx hxy hn2 hn3
      rfl rfl hthird h4 hs hgen hbad1 hbound2 hbound3
    exact Or.inl (triple_exception_through_thirteen a k (a 1) (a 2) (by omega) hk13 hx hxy hcop hne2 hne3
      h0 rfl rfl hthird h4 hs hgen hB hC hbad)

end H4Residual
namespace H4Residual

private lemma indexed_fibonacci (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    ∀ r, 3 ≤ r → r<k → a r ≤ a (r-1)+a (r-2) := by
  intro r hr hrk
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg r hr hrk
  have hpB := (indexed_le a k hs (by omega) (by omega)).mpr (show p ≤ r-2 by omega)
  have hqB := (indexed_le a k hs (by omega) (by omega)).mpr (show q ≤ r-1 by omega)
  omega

private lemma oriented_diameter (a : ℕ → ℕ) (k : ℕ) (hk : 12 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hfourth : a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2)
    (hshortA : a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10)
    (hshortB : a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12)
    (hgap : a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1)) :
    a (k-1) ≤ Nat.fib (k+1) ∧
    ((a 1,a 2) ≠ (1,2) → (a 1,a 2) ≠ (1,3) → (a 1,a 2) ≠ (2,3) →
      a (k-1) ≤ 10*k-60) := by
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have h4l := (indexed_le a k hs (by omega) (by omega)).mpr (show 4 ≤ k-1 by omega)
  have hnonspecial (hn12 : (a 1,a 2) ≠ (1,2)) (hn13 : (a 1,a 2) ≠ (1,3))
      (hn23 : (a 1,a 2) ≠ (2,3)) : a (k-1) ≤ 10*k-60 := by
    have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra hn; push Not at hn; exact hn12 (Prod.ext hn.1 hn.2)
    have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra hn; push Not at hn; exact hn13 (Prod.ext hn.1 hn.2)
    apply nonspecial_diameter k (a (k-1)) (a 1) (a 2) hk hx hxy hgap
    rcases hfourth with h4 | h4
    · right
      refine ⟨by omega,?_⟩
      rcases hshortB h4 hn12' hn13' with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    · exact Or.inl ⟨by omega,hshortA h4 hn12'⟩
  refine ⟨?_,hnonspecial⟩
  apply c12_diameter a k (a (k-1)) hk rfl (indexed_fibonacci a k hs hg)
  by_cases hsmall : a 1 ≤ 2 ∧ a 2 ≤ 3
  · exact Or.inl hsmall
  · right
    apply hnonspecial <;> intro he <;> have hh := Prod.mk.inj he <;> omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Induction

end H4Residual
namespace H4Reconstruction12
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Residual
private lemma indexed_h4 (component :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 12).image a)).card) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < 12 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<12 → a i<a j)
    (hg : ((Finset.range 12).image a).gcd id=1)
    (hd : 2*12 ≤ a (12-1)+2) (hsecond : 2*12 ≤ a (12-2)+4) :
    3*12-7 ≤ (restrictedSumset ((Finset.range 12).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((Finset.range 12).image a)).card < 3*12-7 := by omega
  have hb : ∀ i, i<12 → a i ≤ a (12-1) := by
    intro i hi
    exact (indexed_le a 12 hs hi (by omega)).mpr (by omega)
  obtain ⟨hgen,hcop,h3,h4,hshortA,hshortB,hgap⟩ :=
    oriented_residual_through_thirteen 12 hH1 hH2 hH3 SmallerH4 a
      (by omega) (by omega) h0 hs hg hd hsecond hbad
  obtain ⟨hdiam,hcap⟩ := oriented_diameter a 12 (by omega) h0 hs hgen h4 hshortA hshortB hgap
  have hdiam' : a (12-1) ≤ 233 := by simpa only [show Nat.fib (12+1)=233 from by decide] using hdiam
  let r := fun i : ℕ => a (12-1)-a (12-1-i)
  have hr0 : r 0=0 := by simp [r]
  have hrl : r (12-1)=a (12-1) := by simp [r,h0]
  have hrs : ∀ i j, i<j → j<12 → r i<r j := sorted_reflection_strict a 12 (a (12-1)) hs hb
  have hA0 : 0 ∈ (Finset.range 12).image a := h0 ▸ Finset.mem_image.mpr ⟨0,by simp,rfl⟩
  have hAl : a (12-1) ∈ (Finset.range 12).image a := Finset.mem_image.mpr ⟨12-1,by simp,rfl⟩
  have hAb : ∀ z ∈ (Finset.range 12).image a, z ≤ a (12-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hb i (Finset.mem_range.mp hi)
  have hrimage : (Finset.range 12).image r = ((Finset.range 12).image a).image (fun z => a (12-1)-z) :=
    (sorted_reflection a 12 (a (12-1))).symm
  have hrg : ((Finset.range 12).image r).gcd id=1 := by
    rw [hrimage,reflect_gcd _ _ hA0 hAl hAb,hg]
  have hrSum : (restrictedSumset ((Finset.range 12).image r)).card =
      (restrictedSumset ((Finset.range 12).image a)).card := by
    rw [hrimage,reflect_sum_card _ _ hAb]
  have hrBad : (restrictedSumset ((Finset.range 12).image r)).card < 3*12-7 := by omega
  have hrd : 2*12 ≤ r (12-1)+2 := by rw [hrl]; exact hd
  have hrsecond : 2*12 ≤ r (12-2)+4 := by
    have hh := (indexed_counterexample_endpoints 12 hH1 hH2 hH3 SmallerH4 a
      (by omega) h0 hs hg hd hsecond hbad).1
    exact hh
  obtain ⟨hrgen,hrcop,hr3,hr4,hrA,hrB,hrgap⟩ :=
    oriented_residual_through_thirteen 12 hH1 hH2 hH3 SmallerH4 r
      (by omega) (by omega) hr0 hrs hrg hrd hrsecond hrBad
  obtain ⟨hrdiam,hrcap⟩ := oriented_diameter r 12 (by omega) hr0 hrs hrgen hr4 hrA hrB hrgap
  have hrdiam' : r (12-1) ≤ 233 := by simpa only [show Nat.fib (12+1)=233 from by decide] using hrdiam
  have hh := component a (by omega) (by
    intro b hb
    rcases hb with rfl | rfl
    · exact ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam',hcap⟩
    · exact ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam',hrcap⟩)
  omega

private lemma base12 (component :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 12).image a)).card)
    (regimes : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
    (base : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 11 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), A.card=12 → 0 ∈ A → l ∈ A →
      (∀ a ∈ A, a ≤ l) → A.gcd id=1 → 2*A.card ≤ l+2 →
      (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
  intro A l hc h0 hl hb hg hd hsecond
  obtain ⟨a,hs,hA,ha0,hal⟩ := enumerate A 12 l (by omega) hc h0 hl hb
  have smaller : ∀ n, 8 ≤ n → n<12 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card := by
    intro n hn hnk X d hX hX0 hXd hXb hXg hXd' hXs
    have hh := base X d (by omega) (by omega) hX0 hXd hXb hXg (by omega)
      (by simpa only [hX] using hXs)
    simpa only [hX] using hh
  have hsec : 2*12 ≤ a (12-2)+4 := by
    obtain ⟨z,hz,hnz,hzbig⟩ := hsecond
    rw [← hA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 12-1 := by intro he; rw [he,hal] at hnz; exact hnz rfl
    have hh := (indexed_le a 12 hs hi (by omega)).mpr (show i ≤ 12-2 by omega)
    omega
  have hh := indexed_h4 component regimes.1 regimes.2.1 regimes.2.2 smaller a ha0 hs
    (by rwa [hA]) (by omega) hsec
  simpa only [hA, hc] using hh
end H4Reconstruction12

namespace H4Reconstruction13
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1 H4Basic H4Residual
private lemma indexed_h4 (component :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 13).image a)).card) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < 13 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<13 → a i<a j)
    (hg : ((Finset.range 13).image a).gcd id=1)
    (hd : 2*13 ≤ a (13-1)+2) (hsecond : 2*13 ≤ a (13-2)+4) :
    3*13-7 ≤ (restrictedSumset ((Finset.range 13).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((Finset.range 13).image a)).card < 3*13-7 := by omega
  have hb : ∀ i, i<13 → a i ≤ a (13-1) := by
    intro i hi
    exact (indexed_le a 13 hs hi (by omega)).mpr (by omega)
  obtain ⟨hgen,hcop,h3,h4,hshortA,hshortB,hgap⟩ :=
    oriented_residual_through_thirteen 13 hH1 hH2 hH3 SmallerH4 a
      (by omega) (by omega) h0 hs hg hd hsecond hbad
  obtain ⟨hdiam,hcap⟩ := oriented_diameter a 13 (by omega) h0 hs hgen h4 hshortA hshortB hgap
  have hdiam' : a (13-1) ≤ 377 := by simpa only [show Nat.fib (13+1)=377 from by decide] using hdiam
  let r := fun i : ℕ => a (13-1)-a (13-1-i)
  have hr0 : r 0=0 := by simp [r]
  have hrl : r (13-1)=a (13-1) := by simp [r,h0]
  have hrs : ∀ i j, i<j → j<13 → r i<r j := sorted_reflection_strict a 13 (a (13-1)) hs hb
  have hA0 : 0 ∈ (Finset.range 13).image a := h0 ▸ Finset.mem_image.mpr ⟨0,by simp,rfl⟩
  have hAl : a (13-1) ∈ (Finset.range 13).image a := Finset.mem_image.mpr ⟨13-1,by simp,rfl⟩
  have hAb : ∀ z ∈ (Finset.range 13).image a, z ≤ a (13-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hb i (Finset.mem_range.mp hi)
  have hrimage : (Finset.range 13).image r = ((Finset.range 13).image a).image (fun z => a (13-1)-z) :=
    (sorted_reflection a 13 (a (13-1))).symm
  have hrg : ((Finset.range 13).image r).gcd id=1 := by
    rw [hrimage,reflect_gcd _ _ hA0 hAl hAb,hg]
  have hrSum : (restrictedSumset ((Finset.range 13).image r)).card =
      (restrictedSumset ((Finset.range 13).image a)).card := by
    rw [hrimage,reflect_sum_card _ _ hAb]
  have hrBad : (restrictedSumset ((Finset.range 13).image r)).card < 3*13-7 := by omega
  have hrd : 2*13 ≤ r (13-1)+2 := by rw [hrl]; exact hd
  have hrsecond : 2*13 ≤ r (13-2)+4 := by
    have hh := (indexed_counterexample_endpoints 13 hH1 hH2 hH3 SmallerH4 a
      (by omega) h0 hs hg hd hsecond hbad).1
    exact hh
  obtain ⟨hrgen,hrcop,hr3,hr4,hrA,hrB,hrgap⟩ :=
    oriented_residual_through_thirteen 13 hH1 hH2 hH3 SmallerH4 r
      (by omega) (by omega) hr0 hrs hrg hrd hrsecond hrBad
  obtain ⟨hrdiam,hrcap⟩ := oriented_diameter r 13 (by omega) hr0 hrs hrgen hr4 hrA hrB hrgap
  have hrdiam' : r (13-1) ≤ 377 := by simpa only [show Nat.fib (13+1)=377 from by decide] using hrdiam
  have hh := component a (by omega) (by
    intro b hb
    rcases hb with rfl | rfl
    · exact ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam',hcap⟩
    · exact ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam',hrcap⟩)
  omega

private lemma base13 (component :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 13).image a)).card)
    (regimes : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card))
    (base : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 12 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), A.card=13 → 0 ∈ A → l ∈ A →
      (∀ a ∈ A, a ≤ l) → A.gcd id=1 → 2*A.card ≤ l+2 →
      (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
  intro A l hc h0 hl hb hg hd hsecond
  obtain ⟨a,hs,hA,ha0,hal⟩ := enumerate A 13 l (by omega) hc h0 hl hb
  have smaller : ∀ n, 8 ≤ n → n<13 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card := by
    intro n hn hnk X d hX hX0 hXd hXb hXg hXd' hXs
    have hh := base X d (by omega) (by omega) hX0 hXd hXb hXg (by omega)
      (by simpa only [hX] using hXs)
    simpa only [hX] using hh
  have hsec : 2*13 ≤ a (13-2)+4 := by
    obtain ⟨z,hz,hnz,hzbig⟩ := hsecond
    rw [← hA] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hi := Finset.mem_range.mp hi
    have hni : i ≠ 13-1 := by intro he; rw [he,hal] at hnz; exact hnz rfl
    have hh := (indexed_le a 13 hs hi (by omega)).mpr (show i ≤ 13-2 by omega)
    omega
  have hh := indexed_h4 component regimes.1 regimes.2.1 regimes.2.2 smaller a ha0 hs
    (by rwa [hA]) (by omega) hsec
  simpa only [hA, hc] using hh
end H4Reconstruction13

namespace H4Base1213
open OMA.S_arxiv_2608_04760 OMA.R_arxiv_2608_04760_R1

theorem proved_of (hC1 :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 12).image a)).card) (hC2 :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset ((Finset.range 13).image a)).card) :
((∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card)) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 11 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 12 ≤ A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card) := by
  intro regimes base
  have b12 := H4Reconstruction12.base12 hC1 regimes base
  have through12 : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 12 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
    intro A l hk hk12 h0 hl hb hg hd hsecond
    by_cases hk11 : A.card ≤ 11
    · exact base A l hk hk11 h0 hl hb hg hd hsecond
    · exact b12 A l (by omega) h0 hl hb hg hd hsecond
  have b13 := H4Reconstruction13.base13 hC2 regimes through12
  intro A l hlo hhi h0 hl hb hg hd hsecond
  by_cases hc : A.card=12
  · exact b12 A l hc h0 hl hb hg hd hsecond
  · exact b13 A l (by omega) h0 hl hb hg hd hsecond

end H4Base1213

end AssemblyPart

/-! ## Assembly -/

theorem main : H1 → H2 → OMA.R_arxiv_2608_04760_R1_H4_R1.H3 := by
  intro c1 c2
  exact AssemblyPart.H4Base1213.proved_of c1 c2

end OMA.R_arxiv_2608_04760_R1_H4_R1_H3_R1
