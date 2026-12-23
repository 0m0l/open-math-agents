import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1


-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

def mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

def R_mono {A B : Finset ℕ} (h : A ⊆ B) : R A ⊆ R B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
  exact mem_R.2 ⟨a, h ha, b, h hb, hab, rfl⟩

def LocallyDense (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 2 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

def R_add_const (A : Finset ℕ) (c : ℕ) :
    R (A.image (· + c)) = (R A).image (· + 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, by omega, by ring⟩

def R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    R (A.image (l - ·)) = (R A).image (2 * l - ·) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hA a ha; have := hA b hb
    exact ⟨l - a, ⟨a, ha, rfl⟩, l - b, ⟨b, hb, rfl⟩, by omega, by omega⟩

def card_R_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (R (A.image (l - ·))).card = (R A).card := by
  rw [R_reflect A l hA]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨c, hc, d, hd, -, rfl⟩ := mem_R.1 hy
  have := hA a ha; have := hA b hb; have := hA c hc; have := hA d hd
  simp only at hxy
  omega

def card_R_insert_max (A : Finset ℕ) (m : ℕ) (hm : ∀ a ∈ A, a < m) (h : 2 ≤ A.card) :
    (R A).card + 2 ≤ (R (insert m A)).card := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  set x := A.max' hne with hx
  have hxA : x ∈ A := max'_mem A hne
  have hne' : (A.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxA]; omega
  set y := (A.erase x).max' hne' with hy
  have hyA' : y ∈ A.erase x := max'_mem _ hne'
  have hyA : y ∈ A := mem_of_mem_erase hyA'
  have hyx : y < x := by
    have h1 : y ≤ x := le_max' A y hyA
    have h2 : y ≠ x := ne_of_mem_erase hyA'
    omega
  have hold : ∀ s ∈ R A, s ≤ x + y := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hs
    have hax : a ≤ x := le_max' A a ha
    have hbx : b ≤ x := le_max' A b hb
    rcases lt_or_eq_of_le hax with hax' | hax'
    · have hay : a ≤ y := le_max' _ a (mem_erase.2 ⟨by omega, ha⟩)
      omega
    · have hby : b ≤ y := le_max' _ b (mem_erase.2 ⟨by omega, hb⟩)
      omega
  have hsub : R A ∪ {m + y, m + x} ⊆ R (insert m A) := by
    intro s hs
    rcases mem_union.1 hs with hs | hs
    · exact R_mono (subset_insert m A) hs
    · simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_R.2 ⟨m, mem_insert_self m A, y, mem_insert_of_mem hyA, by have := hm y hyA; omega, rfl⟩
      · exact mem_R.2 ⟨m, mem_insert_self m A, x, mem_insert_of_mem hxA, by have := hm x hxA; omega, rfl⟩
  have hdisj : Disjoint (R A) {m + y, m + x} := by
    rw [disjoint_left]
    intro s hs hs'
    have := hold s hs
    have hmx := hm x hxA
    simp only [mem_insert, mem_singleton] at hs'
    rcases hs' with rfl | rfl <;> omega
  have hpair : ({m + y, m + x} : Finset ℕ).card = 2 := by
    rw [card_pair]; omega
  calc (R A).card + 2 = (R A ∪ {m + y, m + x}).card := by
        rw [card_union_of_disjoint hdisj, hpair]
    _ ≤ _ := card_le_card hsub

def card_R_ge (A : Finset ℕ) (h : 2 ≤ A.card) : 2 * A.card - 3 ≤ (R A).card := by
  classical
  induction hn : A.card generalizing A with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    ·
      have h2 : A.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
      have : a + b ∈ R {a, b} := mem_R.2 ⟨a, by simp, b, by simp, hab, rfl⟩
      have := card_pos.2 ⟨_, this⟩
      omega
    · have hne : A.Nonempty := card_pos.1 (by omega)
      set m := A.max' hne
      have hmA : m ∈ A := max'_mem A hne
      have hcard : (A.erase m).card = n := by rw [card_erase_of_mem hmA]; omega
      have hlt : ∀ a ∈ A.erase m, a < m := fun a ha =>
        lt_of_le_of_ne (le_max' A a (mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have h1 := ih (A.erase m) (by omega) hcard
      have h2 := card_R_insert_max (A.erase m) m hlt (by omega)
      rw [insert_erase hmA] at h2
      omega

end OMA.FL

namespace OMA.FL.S2
open Finset OMA.FL

def Top2 (A : Finset ℕ) : Prop :=
  2 * A.card - 4 ∈ A ∧ 2 * A.card - 3 ∈ A ∧ ∀ a ∈ A, a ≤ 2 * A.card - 3

def A12 (A : Finset ℕ) (a₁ a₂ : ℕ) : Prop :=
  0 < a₁ ∧ a₁ < a₂ ∧ a₁ ∈ A ∧ a₂ ∈ A ∧ (∀ a ∈ A, a ≠ 0 → a₁ ≤ a) ∧
    ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a₂ ≤ a

def GenI (A : Finset ℕ) (a₁ a₂ : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → a ∈ R (A.erase 0)

def S2 : Finset (Finset ℕ) :=
  {{0, 1, 2, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 11, 12, 13},
   {0, 3, 4, 7, 8, 9, 12, 13}, {0, 1, 2, 6, 7, 8, 9, 14, 15}, {0, 1, 6, 7, 8, 9, 13, 14, 15},
   {0, 3, 4, 7, 8, 10, 11, 14, 15}, {0, 1, 2, 7, 8, 9, 10, 15, 16, 17},
   {0, 1, 5, 6, 7, 10, 11, 12, 16, 17}, {0, 1, 5, 6, 9, 10, 11, 14, 15},
   {0, 1, 4, 5, 6, 9, 10, 14, 15}, {0, 4, 5, 6, 9, 10, 11, 14, 15}}

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def Normal (A : Finset ℕ) (l : ℕ) : Prop :=
  0 ∈ A ∧ l ∈ A ∧ (∀ a ∈ A, a ≤ l) ∧ A.gcd id = 1

def LD (A : Finset ℕ) (l : ℕ) : Prop :=
  (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) ∧ 2 * A.card ≤ l + 2

def HMax (A : Finset ℕ) (l : ℕ) : Prop :=
  ∀ a ∈ A, 3 ≤ (A.filter (a < ·)).card → l + a ∈ R (A.erase l)

def E : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

def G : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → Normal A l → 2 * A.card ≤ l + 2 →
    (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (R A).card

def BF (K : ℕ) : Prop :=
  ∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < K → B.card ≠ 7 → Normal B m →
    2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (R B).card

def F : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → LD A l →
    3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      (A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (· % 3 = 0) ∪
        (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
      (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (· % 3 = 0) ∪
        (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

def P6 : Prop :=
  ∀ (A : Finset ℕ) (a₁ a₂ n : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 6 →
    2 * A.card ≤ n → A12 A a₁ a₂ → a₂ = 2 * a₁ →
    3 * A.card - 3 ≤ (R (insert n A)).card

def P16 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 ≤ A.card → Normal A l → LD A l →
    A.filter (· ≤ 5) = {0, 1, 3, 5} → ¬ (A.filter (· ≤ 8) = {0, 1, 3, 5, 6, 8}) →
    3 * A.card - 5 ≤ (R A).card

def P12 : Prop :=
  G → ∀ (A : Finset ℕ) (l a₁ a₂ : ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    (2 * A.card ≤ l + 2 → l + 4 < 2 * A.card + a₁ → 3 * A.card - 7 ≤ (R A).card) ∧
    (2 ≤ ((A.erase 0).image (· - a₁)).gcd id ∨ 2 ≤ (A.erase l).gcd id →
      3 * A.card - 6 ≤ (R A).card)

def EngineCtx (A : Finset ℕ) (l a₁ a₂ : ℕ) : Prop :=
  10 ≤ A.card ∧ Normal A l ∧ 2 * A.card ≤ l + 2 ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) ∧
    A12 A a₁ a₂ ∧ GenI A a₁ a₂ ∧ HMax A l

def FactA : Prop :=
  ∀ (A : Finset ℕ) (l a₂ : ℕ), EngineCtx A l 1 a₂ → BF A.card → 2 * A.card + 1 ≤ l + 4 →
    ((A.erase 0).image (· - 1)).gcd id = 1 → (A.erase l).gcd id = 1 → a₂ < 4 →
    3 * A.card - 7 ≤ (R A).card

def BC : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → Normal A l → 2 * A.card ≤ l + 2 →
    3 * A.card - 7 ≤ (R A).card ∨
      (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
        A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})

def P6_30 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ a₃ a₄ : ℕ), 6 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
    (2 ≤ a₁ ∨ a₁ = 1 ∧ 3 ≤ a₂) → a₄ = a₂ + a₃ → GenI A a₁ a₂ →
    3 * A.card - 7 ≤ (R A).card ∨
      4 ≤ (R ((A.erase 0).image (· - a₁)) \ R (((A.erase 0).erase a₁).image (· - a₁))).card

def Gen5 (X : Finset ℕ) : Prop := ∀ x ∈ X, 4 ≤ (X.filter (· < x)).card → x ∈ R (X.erase 0)

def P6_31 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ a₃ a₄ a₆ : ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    a₃ ∈ A → (A.filter (· < a₃)).card = 3 → a₄ ∈ A → (A.filter (· < a₄)).card = 4 →
    a₆ ∈ A → (A.filter (· < a₆)).card = 6 → (2 ≤ a₁ ∨ a₁ = 1 ∧ 4 ≤ a₂) →
    a₃ = a₁ + a₂ → a₄ = a₁ + a₃ → Gen5 A → Gen5 ((A.erase 0).image (· - a₁)) →
    Gen5 (((A.erase 0).erase a₁).image (· - a₂)) →
    (a₆ = 3 * a₁ + a₂ ∧ A.filter (fun x => a₁ ≤ x ∧ x ≤ a₆) = {2, 3, 5, 7, 8, 9}) ∨
      (a₆ = 2 * a₁ + 2 * a₂ ∧ 3 * A.card - 7 ≤ (R A).card)

def Ctx6 (A : Finset ℕ) (l a₁ a₂ a₃ a₄ : ℕ) : Prop :=
  EngineCtx A l a₁ a₂ ∧ BF A.card ∧ a₃ ∈ A ∧ (A.filter (· < a₃)).card = 3 ∧ a₄ ∈ A ∧
    (A.filter (· < a₄)).card = 4 ∧ 2 * A.card + a₁ ≤ l + 4 ∧
    ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 ∧
    (∃ a ∈ A, a ≠ l ∧ 2 * A.card + a₁ ≤ a + 6) ∧ 2 * A.card + a₂ ≤ l + 6

def NF (A : Finset ℕ) (l a₁ a₂ a₃ a₄ : ℕ) : Prop :=
  (((A.erase 0).erase a₁).image (· - a₂)).gcd id = 1 ∧
    (R (((A.erase 0).erase a₁).image (· - a₂))).card = 3 * A.card - 13 ∧
    a₄ = a₁ + a₃ ∧ a₁ + a₃ + a₁ ≠ a₃ + a₂ ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card + a₂ ≤ a + 8) ∧
    (∀ x ∈ A, 5 ≤ (A.filter (· < x)).card →
      ∃ u ∈ A, ∃ v ∈ A, a₁ < u ∧ u < v ∧ v < x ∧ x + a₁ = u + v)

def Claim3 : Prop :=
  ∀ (A : Finset ℕ) (l a₁ a₂ a₃ a₄ : ℕ), Ctx6 A l a₁ a₂ a₃ a₄ → NF A l a₁ a₂ a₃ a₄ →
    2 * A.card + a₃ ≤ l + 8 → 3 * A.card - 7 ≤ (R A).card

end OMA.FL.S2
namespace OMA.FL

open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset

abbrev entry (A : Finset ℕ) : Fin A.card ↪o ℕ := A.orderEmbOfFin rfl

def entry_mem (A : Finset ℕ) (i : Fin A.card) : entry A i∈A :=
  orderEmbOfFin_mem _ _ _

def exists_entry {A : Finset ℕ} {x : ℕ} (hx : x∈A) : ∃ i, entry A i=x := by
  have h : x∈Set.range (entry A) := by rwa [range_orderEmbOfFin]
  exact h

def card_below_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (· < entry A i)).card=i.val := by
  have heq : A.filter (· < entry A i)=(Iio i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Iio]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Iio]

def card_above_entry (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (entry A i < ·)).card=A.card-(i.val+1) := by
  have heq : A.filter (entry A i < ·)=(Ioi i).map (entry A).toEmbedding := by
    ext x
    simp only [mem_filter,mem_map,mem_Ioi]
    constructor
    · rintro ⟨hx,he⟩
      obtain ⟨j,rfl⟩ := exists_entry hx
      exact ⟨j,(entry A).lt_iff_lt.mp he,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨entry_mem A j,(entry A).strictMono hj⟩
  rw [heq,card_map,Fin.card_Ioi]
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def atRank (A : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i<A.card then entry A ⟨i,h⟩ else 0

def atRank_eq {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    atRank A i=entry A ⟨i,hi⟩ := dif_pos hi

def atRank_mem {A : Finset ℕ} {i : ℕ} (hi : i<A.card) : atRank A i ∈ A := by
  rw [atRank_eq hi]
  exact entry_mem _ _

def atRank_strict {A : Finset ℕ} {i j : ℕ} (hj : j<A.card) (hij : i<j) :
    atRank A i<atRank A j := by
  rw [atRank_eq (hij.trans hj),atRank_eq hj]
  exact (entry A).strictMono hij

def atRank_rank {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (·<atRank A i)).card=i := by
  rw [atRank_eq hi]
  exact card_below_entry A _

def atRank_above {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (atRank A i<·)).card=A.card-(i+1) := by
  rw [atRank_eq hi]
  exact card_above_entry A _

def exists_atRank {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    ∃ i<A.card, atRank A i=x := by
  obtain ⟨i,hi⟩ := exists_entry hx
  exact ⟨i.val,i.isLt,by simpa only [atRank_eq i.isLt] using hi⟩

structure ReflectedCut (A : Finset ℕ) where
  s : ℕ
  hs : 2 ≤ s
  hi : s+1<A.card
  prev : atRank A (s-1)=2*s-2
  mid : atRank A s=2*s-1
  next : atRank A (s+1)=2*s ∨ atRank A (s+1)=2*s+1

def ReflectedCut.lo {A : Finset ℕ} (c : ReflectedCut A) : ℕ := 2*c.s-2
def ReflectedCut.hiVal {A : Finset ℕ} (c : ReflectedCut A) : ℕ := atRank A (c.s+1)
def ReflectedCut.initialBlock {A : Finset ℕ} (c : ReflectedCut A) : Finset ℕ := A.filter (· ≤ c.hiVal)
def ReflectedCut.suffix {A : Finset ℕ} (c : ReflectedCut A) : Finset ℕ := A.filter (c.lo ≤ ·)
namespace ReflectedCut
variable {A : Finset ℕ} (c : ReflectedCut A)

end ReflectedCut
end OMA.FL.S2

namespace OMA.FL
open Finset

def lowCount (A : Finset ℕ) (i : ℕ) : ℕ := (A.filter (· < 2 * i)).card

def lowCount_mono (A : Finset ℕ) {i j : ℕ} (h : i ≤ j) : lowCount A i ≤ lowCount A j := by
  unfold lowCount; apply card_le_card; intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

def shifted_back_eq {S : Finset ℕ} {u : ℕ} (hu : ∀ s ∈ S, u ≤ s) :
    (S.image (· - u)).image (· + u) = S := by
  ext s
  simp only [image_image, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [Nat.sub_add_cancel (hu x hx)] using hx
  · intro hx
    exact ⟨s,hx,Nat.sub_add_cancel (hu s hx)⟩

def translated_sum_card {S : Finset ℕ} {u : ℕ} (hu : ∀ s ∈ S, u ≤ s) :
    (R S).card = (R (S.image (· - u))).card := by
  conv_lhs => rw [← shifted_back_eq hu, R_add_const]
  exact card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

end OMA.FL
namespace OMA.FL.S2
open Finset

def atRank_zero_of_mem {A : Finset ℕ} (h0 : 0 ∈ A) : atRank A 0=0 := by
  obtain ⟨i,hi,he⟩ := exists_atRank h0
  by_cases hiz : i=0
  · simpa only [hiz] using he
  have hlt := atRank_strict hi (show 0 < i by omega)
  omega

def atRank_max_of_mem {A : Finset ℕ} {L : ℕ} (hL : L ∈ A)
    (hmax : ∀ a ∈ A,a ≤ L) : atRank A (A.card-1)=L := by
  obtain ⟨i,hi,he⟩ := exists_atRank hL
  have hk : 0 < A.card := card_pos.mpr ⟨L,hL⟩
  by_cases hij : i=A.card-1
  · simpa only [hij] using he
  have hl := atRank_strict (A:=A) (show A.card-1 < A.card by omega) (show i < A.card-1 by omega)
  have hu := hmax _ (atRank_mem (show A.card-1 < A.card by omega))
  omega

def atRank_le_of_le {A : Finset ℕ} {i j : ℕ} (hj : j < A.card) (hij : i ≤ j) :
    atRank A i ≤ atRank A j := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (atRank_strict hj h).le
  · exact le_rfl

def A12_atRank {A : Finset ℕ} (hk : 3 ≤ A.card) (h0 : 0 ∈ A) :
    A12 A (atRank A 1) (atRank A 2) := by
  have hz := atRank_zero_of_mem h0
  have hp := atRank_strict (A:=A) (by omega : 1 < A.card) (by decide : 0<1)
  refine ⟨by omega,atRank_strict (by omega) (by decide),atRank_mem (by omega),atRank_mem (by omega),?_,?_⟩
  · intro x hx hn
    obtain ⟨i,hi,rfl⟩ := exists_atRank hx
    have hip : 1 ≤ i := by
      by_contra! h
      have he : i=0 := by omega
      exact hn (by simpa only [he] using hz)
    exact atRank_le_of_le hi hip
  · intro x hx hn hn₁
    obtain ⟨i,hi,rfl⟩ := exists_atRank hx
    have hip : 2 ≤ i := by
      by_contra! h
      have he : i=0 ∨ i=1 := by omega
      rcases he with he | he
      · exact hn (by simpa only [he] using hz)
      · exact hn₁ (by rw [he])
    exact atRank_le_of_le hi hip

def A12_eq_atRank {A : Finset ℕ} {a₁ a₂ : ℕ} (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (h : A12 A a₁ a₂) : a₁=atRank A 1 ∧ a₂=atRank A 2 := by
  have h' := A12_atRank hk h0
  have h₁ := h.2.2.2.2.1 _ h'.2.2.1 (by have := h'.1; omega)
  have h₁' := h'.2.2.2.2.1 _ h.2.2.1 (by have := h.1; omega)
  have he : a₁=atRank A 1 := by omega
  have h₂ := h.2.2.2.2.2 _ h'.2.2.2.1 (by have := h'.2.1; have := h'.1; omega)
    (by have := h'.2.1; omega)
  have h₂' := h'.2.2.2.2.2 _ h.2.2.2.1 (by have := h.2.1; have := h.1; omega)
    (by have := h.2.1; omega)
  exact ⟨he,by omega⟩

namespace ReflectedCut
variable {A : Finset ℕ} (c : ReflectedCut A)

end ReflectedCut
end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def atRank_next_gap {A : Finset ℕ} {i x : ℕ} (hi : i+1 < A.card) (hx : x ∈ A)
    (h₁ : atRank A i < x) (h₂ : x < atRank A (i+1)) : False := by
  obtain ⟨j,hj,rfl⟩ := exists_atRank hx
  by_cases h : j ≤ i
  · exact (not_le_of_gt h₁) (atRank_le_of_le (by omega) h)
  exact (not_le_of_gt h₂) (atRank_le_of_le hj (by omega))

def atRank_high_cover {A : Finset ℕ} {i x : ℕ} (hx : x ∈ A) (hi : i < A.card)
    (hL : ∀ j, i < j → j < A.card → x≠atRank A j) :
    x ≤ atRank A i := by
  obtain ⟨j,hj,rfl⟩ := exists_atRank hx
  by_cases he : j ≤ i
  · exact atRank_le_of_le hi he
  exact (hL j (by omega) hj rfl).elim

def max_pair_data {A : Finset ℕ} {L a : ℕ} (hN : Normal A L) (hk : 3 ≤ A.card)
    (h : ∃ x ∈ A,x≠L ∧ a ≤ x) :
    let m := atRank A (A.card-2)
    m ∈ A ∧ m < L ∧ a ≤ m ∧ ∀ x ∈ A,x≠L → x ≤ m := by
  dsimp only
  have hL := atRank_max_of_mem hN.2.1 hN.2.2.1
  have hlt := atRank_strict (A:=A) (show A.card-1 < A.card by omega) (show A.card-2 < A.card-1 by omega)
  have hcover (x : ℕ) (hx : x ∈ A) (hn : x≠L) : x ≤ atRank A (A.card-2) :=
    atRank_high_cover hx (by omega) (fun j hj hj' he => hn (by rwa [show j=A.card-1 by omega,hL] at he))
  obtain ⟨x,hx,hxn,hxa⟩ := h
  exact ⟨atRank_mem (by omega),by omega,hxa.trans (hcover x hx hxn),hcover⟩

def factA_small_head (hFact : FactA) (hP12 : P12) (hG : G)
    {A : Finset ℕ} {L a₁ a₂ : ℕ} (hctx : EngineCtx A L a₁ a₂) (hBF : BF A.card)
    (h₁ : a₁=1) (h₂ : a₂<4) : 3*A.card-7 ≤ (R A).card := by
  subst a₁
  obtain ⟨hk,hN,hl,hcover,ha,hgen,hmax⟩ := hctx
  have hfact := hP12 hG A L 1 a₂ (by omega) hN ha
  let B := (A.erase 0).image (·-1)
  let P := A.erase L
  by_cases hg : 2 ≤ B.gcd id ∨ 2 ≤ P.gcd id
  · have h := hfact.2 hg
    omega
  push Not at hg
  have hB : B.gcd id=1 := by
    have hmem : a₂-1 ∈ B := mem_image.mpr ⟨a₂,mem_erase.mpr ⟨by have := ha.2.1; omega,ha.2.2.2.1⟩,rfl⟩
    have hdiv : B.gcd id ∣ a₂-1 := gcd_dvd (f:=id) hmem
    have hp : 0 < a₂-1 := by have := ha.2.1; omega
    have hpos : B.gcd id≠0 := fun he => by rw [he,zero_dvd_iff] at hdiv; omega
    omega
  have hP : P.gcd id=1 := by
    have hmem : 1 ∈ P := mem_erase.mpr ⟨by omega,ha.2.2.1⟩
    exact Nat.dvd_one.mp (gcd_dvd (f:=id) hmem)
  exact hFact A L a₂ ⟨hk,hN,hl,hcover,ha,hgen,hmax⟩ hBF (by omega) hB hP h₂

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def prefix_suffix_R_inter {A : Finset ℕ} {x y : ℕ}
    (hxy : x ≤ y) :
    R (A.filter (· ≤ y)) ∩ R (A.filter (x ≤ ·)) ⊆
      R (A.filter (fun a => x ≤ a ∧ a ≤ y)) := by
  intro z hz
  obtain ⟨hP,hS⟩ := mem_inter.mp hz
  obtain ⟨p,hp,q,hq,hpq,hpz⟩ := mem_R.mp hP
  obtain ⟨s,hs,t,ht,hst,hsz⟩ := mem_R.mp hS
  obtain ⟨hpA,hpy⟩ := mem_filter.mp hp
  obtain ⟨hqA,hqy⟩ := mem_filter.mp hq
  obtain ⟨hsA,hxs⟩ := mem_filter.mp hs
  obtain ⟨htA,hxt⟩ := mem_filter.mp ht
  by_cases hL : x ≤ p ∧ x ≤ q
  · exact mem_R.mpr ⟨p,mem_filter.mpr ⟨hpA,hL.1,hpy⟩,
      q,mem_filter.mpr ⟨hqA,hL.2,hqy⟩,hpq,hpz⟩
  · have hR : s ≤ y ∧ t ≤ y := by omega
    exact mem_R.mpr ⟨s,mem_filter.mpr ⟨hsA,hxs,hR.1⟩,
      t,mem_filter.mpr ⟨htA,hxt,hR.2⟩,hst,hsz⟩

private def claim3_card_R_le_choose (A : Finset ℕ) : (R A).card ≤ A.card.choose 2 := by
  classical
  let f (s : Finset ℕ) := ∑ i ∈ s, i
  have hs : R A ⊆ (A.powersetCard 2).image f := by
    intro z hz
    obtain ⟨x,hx,y,hy,hne,he⟩ := mem_R.mp hz
    refine mem_image.mpr ⟨{x,y},mem_powersetCard.mpr ⟨?_,by simp [hne]⟩,?_⟩
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · simpa [f,hne] using he
  calc
    (R A).card ≤ ((A.powersetCard 2).image f).card := card_le_card hs
    _ ≤ (A.powersetCard 2).card := card_image_le
    _ = A.card.choose 2 := card_powersetCard 2 A

def prefix_suffix_R_join {A : Finset ℕ} {x y : ℕ} (hxy : x ≤ y) :
    (R (A.filter (· ≤ y))).card + (R (A.filter (x ≤ ·))).card ≤
      (R A).card + (A.filter (fun a => x ≤ a ∧ a ≤ y)).card.choose 2 := by
  rw [←card_union_add_card_inter]
  exact Nat.add_le_add
    (card_le_card (union_subset (R_mono (filter_subset _ _)) (R_mono (filter_subset _ _))))
    ((card_le_card (prefix_suffix_R_inter hxy)).trans (claim3_card_R_le_choose _))

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def suffix_normal_of_HMax {A : Finset ℕ} {L x : ℕ}
    (hN : Normal A L) (hH : HMax A L) (hx : x ∈ A)
    (hcount : 3 ≤ (A.filter (x ≤ ·)).card) :
    Normal ((A.filter (x ≤ ·)).image (·-x)) (L-x) := by
  let S := (A.filter (x ≤ ·)).image (·-x)
  have hxL := hN.2.2.1 x hx
  have hLS : L-x ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨hN.2.1,hxL⟩)
  refine ⟨?_,hLS,?_,?_⟩
  · simpa using (mem_image_of_mem (·-x) (mem_filter.mpr ⟨hx, le_rfl⟩) : x-x ∈ S)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact Nat.sub_le_sub_right (hN.2.2.1 _ (mem_filter.mp hb).1) _
  let d := S.gcd id
  have hmod (y : ℕ) (hy : y ∈ A) (hxy : x ≤ y) : x ≡ y [MOD d] :=
    (Nat.modEq_iff_dvd' hxy).mpr (gcd_dvd (f:=id) (mem_image_of_mem _ (mem_filter.mpr ⟨hy,hxy⟩)))
  have hmodL := hmod L hN.2.1 hxL
  have hAll : ∀ y ∈ A, x ≡ y [MOD d] := by
    by_contra! hh
    let T := A.filter (fun z => ¬ x ≡ z [MOD d])
    obtain ⟨a,ha,han⟩ := hh
    have hT : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,han⟩⟩
    let z := T.max' hT
    obtain ⟨hz,hzn⟩ := mem_filter.mp (T.max'_mem hT)
    have hzx : z < x := by
      by_contra! h
      exact hzn (hmod z hz h)
    have hsup (y : ℕ) (hy : y ∈ A) (hzy : z < y) : x ≡ y [MOD d] := by
      by_contra hn
      exact (not_le_of_gt hzy) (T.le_max' y (mem_filter.mpr ⟨hy,hn⟩))
    have hsz : 3 ≤ (A.filter (z < ·)).card := hcount.trans (card_le_card (by
      intro b hb
      obtain ⟨hba,hxb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hba,by omega⟩))
    obtain ⟨u,hu,v,hv,_,huv⟩ := mem_R.mp (hH z hz hsz)
    obtain ⟨hun,huA⟩ := mem_erase.mp hu
    obtain ⟨hvn,hvA⟩ := mem_erase.mp hv
    have huL := hN.2.2.1 u huA
    have hvL := hN.2.2.1 v hvA
    have heq : x+x ≡ L+z [MOD d] := by
      rw [←huv]
      exact (hsup u huA (by omega)).add (hsup v hvA (by omega))
    exact hzn (hmodL.add_left_cancel heq)
  have hx0 : x ≡ 0 [MOD d] := hAll 0 hN.1
  have hd : d ∣ A.gcd id := dvd_gcd (fun y hy =>
    Nat.modEq_zero_iff_dvd.mp ((hAll y hy).symm.trans hx0))
  rw [hN.2.2.2] at hd
  exact Nat.dvd_one.mp hd

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def card_rank_prefix {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (· ≤ atRank A i)).card=i+1 := by
  have h := card_filter_add_card_filter_not (s:=A) (atRank A i < ·)
  rw [atRank_above hi] at h
  simp only [not_lt] at h
  omega

def card_rank_suffix {A : Finset ℕ} {i : ℕ} (hi : i<A.card) :
    (A.filter (atRank A i ≤ ·)).card=A.card-i := by
  have h := card_filter_add_card_filter_not (s:=A) (· < atRank A i)
  rw [atRank_rank hi] at h
  simp only [not_lt] at h
  omega

def card_rank_band {A : Finset ℕ} {i j : ℕ} (hj : j<A.card) (hij : i≤j) :
    (A.filter (fun a => atRank A i ≤ a ∧ a ≤ atRank A j)).card=j+1-i := by
  let P := A.filter (·≤atRank A j)
  have h := card_filter_add_card_filter_not (s:=P) (· < atRank A i)
  have he : P.filter (·<atRank A i)=A.filter (·<atRank A i) := by
    ext a
    have hle := atRank_le_of_le hj hij
    simp only [P,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [he,atRank_rank (by omega : i<A.card)] at h
  simp only [not_lt] at h
  have he' : P.filter (atRank A i ≤ ·)=
      A.filter (fun a => atRank A i ≤ a ∧ a ≤ atRank A j) := by
    ext a
    simp only [P,mem_filter]
    tauto
  rw [he',card_rank_prefix hj] at h
  omega

def suffix_shift_card {A : Finset ℕ} {x : ℕ} :
    ((A.filter (x≤·)).image (·-x)).card = (A.filter (x≤·)).card := by
  apply card_image_of_injOn
  intro a ha b hb he
  have hax := (mem_filter.mp ha).2
  have hbx := (mem_filter.mp hb).2
  dsimp only at he
  omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def suffix_shift_count {A : Finset ℕ} {x : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    (((A.filter (x≤·)).image (·-x)).filter p).card =
      (A.filter (fun a => x≤a ∧ p (a-x))).card := by
  rw [show ((A.filter (x≤·)).image (·-x)).filter p =
      (A.filter (fun a => x≤a ∧ p (a-x))).image (·-x) by
    ext a
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨⟨b,⟨hb,hbx⟩,rfl⟩,hp⟩
      exact ⟨b,⟨hb,hbx,hp⟩,rfl⟩
    · rintro ⟨b,⟨hb,hbx,hp⟩,rfl⟩
      exact ⟨⟨b,⟨hb,hbx⟩,rfl⟩,hp⟩]
  apply card_image_of_injOn
  intro a ha b hb he
  have hxa := (mem_filter.mp ha).2.1
  have hxb := (mem_filter.mp hb).2.1
  dsimp only at he
  omega

def suffix_shift_HMax {A : Finset ℕ} {L x : ℕ} (hN : Normal A L)
    (hH : HMax A L) (hxL : x≤L) :
    HMax ((A.filter (x≤·)).image (·-x)) (L-x) := by
  intro y hy hcount
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨haA,hxa⟩ := mem_filter.mp ha
  rw [suffix_shift_count] at hcount
  have hcount' : 3 ≤ (A.filter (a<·)).card := hcount.trans (card_le_card (by
    intro b hb
    obtain ⟨hbA,hxb,hlt⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbA,by omega⟩))
  obtain ⟨u,hu,v,hv,hne,huv⟩ := mem_R.mp (hH a haA hcount')
  obtain ⟨hun,huA⟩ := mem_erase.mp hu
  obtain ⟨hvn,hvA⟩ := mem_erase.mp hv
  have huL := hN.2.2.1 u huA
  have hvL := hN.2.2.1 v hvA
  exact mem_R.mpr ⟨u-x,mem_erase.mpr ⟨by omega,mem_image_of_mem _ (mem_filter.mpr ⟨huA,by omega⟩)⟩,
    v-x,mem_erase.mpr ⟨by omega,mem_image_of_mem _ (mem_filter.mpr ⟨hvA,by omega⟩)⟩,
    by omega,by omega⟩

def suffix_shift_atRank {A : Finset ℕ} {i j : ℕ} (hj : j<A.card) (hij : i≤j) :
    atRank ((A.filter (atRank A i≤·)).image (·-atRank A i)) (j-i) =
      atRank A j-atRank A i := by
  let x := atRank A i
  let y := atRank A j
  let B := (A.filter (x≤·)).image (·-x)
  have hxy : x≤y := atRank_le_of_le hj hij
  have hyB : y-x∈B := mem_image_of_mem _ (mem_filter.mpr ⟨atRank_mem hj,hxy⟩)
  obtain ⟨r,hr,he⟩ := exists_atRank hyB
  have hc := atRank_rank (A:=B) hr
  rw [he,suffix_shift_count] at hc
  have hfilter : A.filter (fun a => x≤a ∧ a-x<y-x) =
      A.filter (fun a => x≤a ∧ a<y) := by
    ext a
    simp only [mem_filter]
    refine and_congr_right' ⟨?_,?_⟩
    · intro h; exact ⟨h.1,by omega⟩
    · intro h; exact ⟨h.1,by omega⟩
  rw [hfilter] at hc
  have hsplit := card_filter_add_card_filter_not (s:=A.filter (·<y)) (·<x)
  have hsmall : (A.filter (·<y)).filter (·<x)=A.filter (·<x) := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have hband : (A.filter (·<y)).filter (fun a => ¬ a<x) =
      A.filter (fun a => x≤a ∧ a<y) := by
    ext a
    simp only [mem_filter,not_lt]
    tauto
  rw [hsmall,hband,atRank_rank (A:=A) (i:=i) (by omega),atRank_rank hj] at hsplit
  change _ = r at hc
  have hr' : r=j-i := by omega
  exact hr' ▸ he

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def claim3_dense_join (hP16 : P16) {B : Finset ℕ} {M K : ℕ}
    (hN : Normal B M) (hH : HMax B M) (hK : B.card+1=K) (hk : 10 ≤ K)
    (hBF : BF K) (hl : 2*K ≤ M+4)
    (hbefore : 2*K-6 ≤ atRank B (K-3))
    (hhead : B.filter (·≤7)={0,1,3,5,6,7})
    (hdense : ∀ j ∈ Icc 1 5, atRank B j<2*j) :
    3*K-9 ≤ (R B).card := by
  let T := (Icc 1 (K-3)).filter (fun j => 2*j≤atRank B j)
  have hm : K-3∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,by omega⟩
  have hT : T.Nonempty := ⟨_,hm⟩
  let t := T.min' hT
  obtain ⟨htI,hbad⟩ := mem_filter.mp (T.min'_mem hT)
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp htI
  change 2*t≤atRank B t at hbad
  change 1≤t at ht₁
  change t≤K-3 at ht₂
  have ht6 : 6≤t := by
    by_contra! hn
    have := hdense t (mem_Icc.mpr ⟨ht₁,by omega⟩)
    omega
  have hearly (j : ℕ) (hj₁ : 1≤j) (hj₂ : j<t) : atRank B j<2*j := by
    by_contra! h
    have hj : j∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁,by omega⟩,h⟩
    exact (not_le_of_gt hj₂) (T.min'_le _ hj)
  have htB : t<B.card := by omega
  let y := atRank B t
  let P := B.filter (·≤y)
  have hpC : P.card=t+1 := card_rank_prefix htB
  have h7y : 7≤y := by dsimp [y]; omega
  have hsubset : B.filter (·≤7)⊆P := by
    intro a ha
    obtain ⟨haB,h7⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haB,h7.trans h7y⟩
  have hmem (a : ℕ) (ha : a∈({0,1,3,5,6,7} : Finset ℕ)) : a∈P :=
    hsubset (by rwa [hhead])
  have hPnorm : Normal P y := by
    refine ⟨hmem 0 (by decide),mem_filter.mpr ⟨atRank_mem htB,le_rfl⟩,
      fun a ha => (mem_filter.mp ha).2,Nat.dvd_one.mp (gcd_dvd (f:=id) (hmem 1 (by decide)))⟩
  have hPdense : LD P y := by
    refine ⟨?_,by rw [hpC]; dsimp [y]; omega⟩
    intro a ha h0 hn
    obtain ⟨haB,hay⟩ := mem_filter.mp ha
    obtain ⟨j,hj,hja⟩ := exists_atRank haB
    have hj₀ : 1≤j := by
      by_contra! h
      have hjz : j=0 := by omega
      exact h0 (hja.symm.trans (hjz ▸ atRank_zero_of_mem hN.1))
    have hjt : j<t := by
      by_contra! h
      have := atRank_le_of_le hj h
      exact hn (by dsimp [y] at *; omega)
    have hfilter : P.filter (·<a)=B.filter (·<a) := by
      ext b
      simp only [P,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    rw [hfilter,←hja,atRank_rank hj]
    exact hearly j hj₀ hjt
  have hP5 : P.filter (·≤5)={0,1,3,5} := by
    have he : P.filter (·≤5)=(B.filter (·≤7)).filter (·≤5) := by
      ext a
      simp only [P,mem_filter]
      constructor <;> intro h <;> exact ⟨⟨h.1.1,by omega⟩,h.2⟩
    rw [he,hhead]
    decide
  have hP8 : P.filter (·≤8)≠{0,1,3,5,6,8} := by
    intro h
    have hm : 7∈P.filter (·≤8) := mem_filter.mpr ⟨hmem 7 (by decide),by decide⟩
    rw [h] at hm
    exact (by decide : 7∉({0,1,3,5,6,8} : Finset ℕ)) hm
  have hP := hP16 P y (by omega) hPnorm hPdense hP5 hP8
  let j := if t=K-6 then t-3 else t-2
  have hj₁ : 1≤j := by dsimp [j]; split <;> omega
  have hjt : j<t := by dsimp [j]; split <;> omega
  have hjB : j<B.card := by omega
  let x := atRank B j
  let S := B.filter (x≤·)
  let U := S.image (·-x)
  have hC : U.card=B.card-j := suffix_shift_card.trans (card_rank_suffix hjB)
  have hU7 : U.card≠7 := by
    intro h
    dsimp [j] at hC
    split at hC <;> omega
  have hUN : Normal U (M-x) := suffix_normal_of_HMax hN hH (atRank_mem hjB)
    (by rw [card_rank_suffix hjB]; omega)
  have hxM := hN.2.2.1 x (atRank_mem hjB)
  have hxsmall : x<2*j := hearly j hj₁ hjt
  have hU := hBF U (M-x) (by omega) (by omega) hU7 hUN (by omega)
  have htCard : (R S).card=(R U).card :=
    translated_sum_card (S:=S) (fun a ha => (mem_filter.mp ha).2)
  have hjoin := prefix_suffix_R_join (A:=B) (atRank_le_of_le htB hjt.le)
  rw [card_rank_band htB hjt.le] at hjoin
  change (R P).card+(R S).card≤(R B).card+(t+1-j).choose 2 at hjoin
  rw [htCard] at hjoin
  by_cases ht : t=K-6
  · have he : t+1-j=4 := by simp [j,ht]; omega
    rw [he,show Nat.choose 4 2=6 by decide] at hjoin
    simp [j,ht] at hC
    omega
  · have he : t+1-j=3 := by simp [j,ht]; omega
    rw [he,show Nat.choose 3 2=3 by decide] at hjoin
    simp [j,ht] at hC
    omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def fifth_rank_of_chain {A : Finset ℕ} {x u v w y z : ℕ}
    (hx : u<v ∧ v<w ∧ w<y ∧ y<z ∧ z<x)
    (hmem : u∈A ∧ v∈A ∧ w∈A ∧ y∈A ∧ z∈A) :
    5 ≤ (A.filter (·<x)).card := by
  have hs : ({u,v,w,y,z} : Finset ℕ) ⊆ A.filter (·<x) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> refine mem_filter.mpr ⟨by tauto,by omega⟩
  simpa [show u≠v by omega,show u≠w by omega,show u≠y by omega,show u≠z by omega,
    show v≠w by omega,show v≠y by omega,show v≠z by omega,
    show w≠y by omega,show w≠z by omega,show y≠z by omega] using card_le_card hs

set_option maxHeartbeats 4000000 in
def claim3_seven_impossible {A : Finset ℕ} {a b q : ℕ}
    (ha : 0<a) (hab : a<b) (hq : a<q) (hq₂ : q≠2*a)
    (hb₂ : b≠2*a) (hb₃ : b≠3*a)
    (hA : A={0,a,b,a+b,2*a+b,q+a+b,q+2*a+b,q+3*a+b,2*q+2*a+b,2*q+3*a+b})
    (hGen : GenI A a b)
    (hshift : ∀ x ∈ A, 5 ≤ (A.filter (·<x)).card →
      ∃ u ∈ A, ∃ v ∈ A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v) : False := by
  have h0 : 0∈A := by simp [hA]
  have haA : a∈A := by simp [hA]
  have hbA : b∈A := by simp [hA]
  have hcA : a+b∈A := by simp [hA]
  have hdA : 2*a+b∈A := by simp [hA]
  have hqA : q+a+b∈A := by simp [hA]
  have hrA : q+2*a+b∈A := by simp [hA]
  have hsA : q+3*a+b∈A := by simp [hA]
  obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩ := hshift (q+a+b) hqA
    (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
      ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
  obtain ⟨j,hj,k,hk,hjk,hjkq⟩ := mem_R.mp (hGen _ hqA (by omega) (by omega) (by omega))
  obtain ⟨hj0,hjA⟩ := mem_erase.mp hj
  obtain ⟨hk0,hkA⟩ := mem_erase.mp hk
  rw [hA] at hu hv hjA hkA
  simp only [mem_insert,mem_singleton] at hu hv hjA hkA
  have hqGen : q=2*a ∨ q=b ∨ q=a+b ∨ q=2*a+b := by
    clear * - ha hab hq hj0 hjA hk0 hkA hjk hjkq
    omega
  have hq' : q=b ∨ q=a+b := by
    clear * - ha hab hq hq₂ hau huv hvx he hu hv hqGen
    omega
  clear * - ha hab hq hq₂ hb₂ hb₃ hA hshift h0 haA hbA hcA hdA hrA hsA hq'
  rcases hq' with h | h
  · subst q
    obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩ := hshift _ hsA
      (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
        ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
    rw [hA] at hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    omega
  · subst q
    obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩ := hshift _ hrA
      (fifth_rank_of_chain (u:=0) (v:=a) (w:=b) (y:=a+b) (z:=2*a+b)
        ⟨ha,hab,by omega,by omega,by omega⟩ ⟨h0,haA,hbA,hcA,hdA⟩)
    rw [hA] at hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    omega

end OMA.FL.S2

namespace OMA.FL
open Finset

def R_sub_const (S : Finset ℕ) (c : ℕ) (hS : ∀ a ∈ S, c ≤ a) :
    R (S.image (· - c)) = (R S).image (· - 2 * c) := by
  ext s
  simp only [mem_R, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, rfl⟩
    have := hS a ha; have := hS b hb
    exact ⟨a + b, ⟨a, ha, b, hb, fun h => hab (by rw [h]), rfl⟩, by omega⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
    have := hS a ha; have := hS b hb
    exact ⟨a - c, ⟨a, ha, rfl⟩, b - c, ⟨b, hb, rfl⟩, by omega, by omega⟩

def card_R_sub_const (S : Finset ℕ) (c : ℕ) (hS : ∀ a ∈ S, c ≤ a) :
    (R (S.image (· - c))).card = (R S).card := by
  rw [R_sub_const S c hS]
  apply card_image_of_injOn
  intro x hx y hy hxy
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_R.1 hx
  obtain ⟨d, hd, e, he, -, rfl⟩ := mem_R.1 hy
  have := hS a ha; have := hS b hb; have := hS d hd; have := hS e he
  simp only at hxy; omega

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL

def P10Tail (A : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (A.filter (s ≤ ·)).image (·-s)

private def p10_card_image_sub (A : Finset ℕ) (s : ℕ) (hA : ∀ x ∈ A, s ≤ x) :
    (A.image (·-s)).card=A.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have := hA x hx
  have := hA y hy
  dsimp only at he
  omega

def p10_tail_mem {A : Finset ℕ} {s x : ℕ} :
    x ∈ P10Tail A s ↔ x+s ∈ A := by
  simp only [P10Tail,mem_image,mem_filter]
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    simpa [Nat.sub_add_cancel hy'] using hy
  · intro hx
    exact ⟨_,⟨hx,by omega⟩,by omega⟩

def p10_tail_card {A : Finset ℕ} {s : ℕ} :
    (P10Tail A s).card=(A.filter (s ≤ ·)).card :=
  p10_card_image_sub _ _ (fun _ hx => (mem_filter.mp hx).2)

def p10_tail_Rcard {A : Finset ℕ} {s : ℕ} :
    (R (P10Tail A s)).card=(R (A.filter (s ≤ ·))).card :=
  card_R_sub_const _ _ (fun _ hx => (mem_filter.mp hx).2)

def p10_subset_and_new {A B E : Finset ℕ} (hB : B⊆A) (hE : E⊆ R A)
    (hDisj : ∀ x ∈ E,x∉ R B) : (R B).card+E.card≤(R A).card := by
  have hd : Disjoint (R B) E := by
    rw [disjoint_left]
    intro x hx hxE
    exact hDisj x hxE hx
  have hh := card_le_card (union_subset (R_mono hB) hE)
  rwa [card_union_of_disjoint hd] at hh

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def claim2_count_diff {A B : Finset ℕ} (h : B ⊆ A) :
    (R B).card + (R A \ R B).card = (R A).card := by
  have hc := card_sdiff_add_card_eq_card (R_mono h)
  omega

def claim2_two_new {A : Finset ℕ} {a b : ℕ}
    (h0 : 0 ∈ A) (h : A12 A a b) :
    (R (A.erase 0)).card + 2 ≤ (R A).card := by
  obtain ⟨ha,hb,haA,hbA,hmin,hnext⟩ := h
  have ht : ∀ x ∈ R (A.erase 0), b < x := by
    intro x hx
    obtain ⟨y,hy,z,hz,hyz,rfl⟩ := mem_R.mp hx
    obtain ⟨hy0,hyA⟩ := mem_erase.mp hy
    obtain ⟨hz0,hzA⟩ := mem_erase.mp hz
    have hya := hmin y hyA hy0
    have hza := hmin z hzA hz0
    by_cases he : y = a
    · have := hnext z hzA hz0 (by omega)
      omega
    · have := hnext y hyA hy0 he
      omega
  have hE : ({a,b} : Finset ℕ) ⊆ R A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_R.mpr ⟨0,h0,_ ,haA,by omega,by omega⟩
    · exact mem_R.mpr ⟨0,h0,_ ,hbA,by omega,by omega⟩
  have H := p10_subset_and_new (erase_subset 0 A) hE (by
    intro x hx hR
    have := ht x hR
    simp only [mem_insert,mem_singleton] at hx
    omega)
  simpa [ne_of_lt hb] using H

def claim2_gcd {A : Finset ℕ} {a b : ℕ}
    (hA : A.gcd id = 1) (hI : GenI A a b) : a.gcd b = 1 := by
  apply Nat.dvd_one.mp
  rw [← hA]
  apply Finset.dvd_gcd
  intro x hx
  change a.gcd b ∣ x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x = 0
    · simp [h0]
    by_cases ha : x = a
    · simpa [ha] using Nat.gcd_dvd_left a b
    by_cases hb : x = b
    · simpa [hb] using Nat.gcd_dvd_right a b
    obtain ⟨u,hu,v,hv,_,he⟩ := mem_R.mp (hI x hx h0 ha hb)
    obtain ⟨hu0,huA⟩ := mem_erase.mp hu
    obtain ⟨hv0,hvA⟩ := mem_erase.mp hv
    rw [← he]
    exact Nat.dvd_add (ih u (by omega) huA) (ih v (by omega) hvA)

private def claim2_rank_lt {A : Finset ℕ} {x y : ℕ}
    (h : (A.filter (· < x)).card < (A.filter (· < y)).card) : x < y := by
  by_contra! hxy
  have hle := card_le_card (show A.filter (· < y) ⊆ A.filter (· < x) from
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le hxy⟩)
  omega

def claim2_first_values {A : Finset ℕ} {a b c d : ℕ}
    (h0 : 0 ∈ A) (h : A12 A a b) (hI : GenI A a b)
    (hc : c ∈ A) (hrc : (A.filter (· < c)).card = 3)
    (hd : d ∈ A) (hrd : (A.filter (· < d)).card = 4) :
    c = a+b ∧ (d = a+c ∨ d = b+c) ∧ A.filter (· < d) = {0,a,b,c} := by
  obtain ⟨ha,hb,haA,hbA,hmin,hnext⟩ := h
  have hbc : b < c := by
    by_contra! hcb
    have hsub : A.filter (· < c) ⊆ {0,a} := by
      intro x hx
      obtain ⟨hxA,hxc⟩ := mem_filter.mp hx
      by_contra hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      have := hnext x hxA hn.1 hn.2
      omega
    have := (card_le_card hsub).trans card_le_two
    omega
  have hcd : c < d := claim2_rank_lt (by omega : (A.filter (· < c)).card < _)
  have hcset : A.filter (· < c) = {0,a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
    · rw [hrc]
      simp [show a ≠ b by omega,show 0 ≠ a by omega,show 0 ≠ b by omega]
  have hdset : A.filter (· < d) = {0,a,b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
    · rw [hrd]
      simp [show b ≠ c by omega,show a ≠ b by omega,show a ≠ c by omega,
        show 0 ≠ a by omega,show 0 ≠ b by omega,show 0 ≠ c by omega]
  have hval : c=a+b := by
    obtain ⟨u,hu,v,hv,hn,he⟩ := mem_R.mp (hI c hc (by omega) (by omega) (by omega))
    obtain ⟨hu0,huA⟩ := mem_erase.mp hu
    obtain ⟨hv0,hvA⟩ := mem_erase.mp hv
    have huc : u ∈ A.filter (· < c) := mem_filter.mpr ⟨huA,show u<c by omega⟩
    have hvc : v ∈ A.filter (· < c) := mem_filter.mpr ⟨hvA,show v<c by omega⟩
    rw [hcset] at huc hvc
    simp only [mem_insert,mem_singleton] at huc hvc
    omega
  refine ⟨hval,?_,hdset⟩
  obtain ⟨u,hu,v,hv,hn,he⟩ := mem_R.mp (hI d hd (by omega) (by omega) (by omega))
  obtain ⟨hu0,huA⟩ := mem_erase.mp hu
  obtain ⟨hv0,hvA⟩ := mem_erase.mp hv
  have hud : u ∈ A.filter (· < d) := mem_filter.mpr ⟨huA,show u<d by omega⟩
  have hvd : v ∈ A.filter (· < d) := mem_filter.mpr ⟨hvA,show v<d by omega⟩
  rw [hdset] at hud hvd
  simp only [mem_insert,mem_singleton] at hud hvd
  omega

def claim2_split_tails {A : Finset ℕ} {a b : ℕ} (h : A12 A a b) :
    P10Tail A a = (A.erase 0).image (·-a) ∧
    (P10Tail A a).erase 0 = ((A.erase 0).erase a).image (·-a) ∧
    (P10Tail A a).erase 0 = (P10Tail A b).image (·+(b-a)) := by
  obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩ := h
  refine ⟨?_,?_,?_⟩
  · unfold P10Tail
    congr 1
    ext x
    simp only [mem_erase,mem_filter]
    exact ⟨fun ⟨hx,hxa⟩ => ⟨by omega,hx⟩,fun ⟨hx0,hx⟩ => ⟨hx,hmin x hx hx0⟩⟩
  · ext x
    simp only [mem_erase,p10_tail_mem,mem_image]
    constructor
    · rintro ⟨hx0,hx⟩
      exact ⟨x+a,⟨by omega,by omega,hx⟩,by omega⟩
    · rintro ⟨y,⟨hya,hy0,hy⟩,rfl⟩
      have := hmin y hy hy0
      exact ⟨by omega,by rwa [show y-a+a=y by omega]⟩
  · ext x
    simp only [mem_erase,p10_tail_mem,mem_image]
    constructor
    · rintro ⟨hx0,hx⟩
      have := hnext (x+a) hx (by omega) (by omega)
      exact ⟨x+a-b,by rwa [show x+a-b+b=x+a by omega],by omega⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by omega,by rwa [show y+(b-a)+a=y+b by omega]⟩

private def claim2_a12_shift {A : Finset ℕ} {a b c d : ℕ}
    (h : A12 A a b) (hc : c ∈ A) (hv : c = a+b)
    (_hd : d ∈ A) (_hbd : b<d) (hcd : c<d)
    (hpre : A.filter (·<d) = {0,a,b,c}) :
    A12 (P10Tail A a) (b-a) b := by
  obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩ := h
  refine ⟨by omega,by omega,p10_tail_mem.mpr (by rwa [show b-a+a=b by omega]),
    p10_tail_mem.mpr (by rwa [show b+a=c by omega]),?_,?_⟩
  · intro x hx hx0
    have := hnext (x+a) (p10_tail_mem.mp hx) (by omega) (by omega)
    omega
  · intro x hx hx0 hx1
    by_contra! hxb
    have hxpre : x+a ∈ A.filter (·<d) := mem_filter.mpr ⟨p10_tail_mem.mp hx,by omega⟩
    rw [hpre] at hxpre
    simp only [mem_insert,mem_singleton] at hxpre
    omega

private def claim2_new_third {A : Finset ℕ} {a b c d : ℕ}
    (h : A12 A a b) (hc : c ∈ A) (hd : d ∈ A) (hbd : b<d) (hcd : c<d)
    (hval : c=a+b) (hdval : d=a+c) (hne : a+c+a ≠ c+b)
    (hpre : A.filter (·<d) = {0,a,b,c}) :
    ({b-a,b,d-a} : Finset ℕ) ⊆ R (P10Tail A a) \ R ((P10Tail A a).erase 0) := by
  have h12 := claim2_a12_shift h hc hval hd hbd hcd hpre
  obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩ := h
  have hpos : 0 ∈ P10Tail A a := p10_tail_mem.mpr (by simpa using haA)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  have hxm : x ∈ P10Tail A a := by
    rcases hx with rfl | rfl | rfl
    · exact h12.2.2.1
    · exact h12.2.2.2.1
    · apply p10_tail_mem.mpr
      rwa [show d-a+a=d by omega]
  refine mem_sdiff.mpr ⟨mem_R.mpr ⟨0,hpos,x,hxm,by omega,by omega⟩,?_⟩
  intro hR
  obtain ⟨u,hu,v,hv,huv,he⟩ := mem_R.mp hR
  obtain ⟨hu0,hu⟩ := mem_erase.mp hu
  obtain ⟨hv0,hv⟩ := mem_erase.mp hv
  have hU : u+a ∈ A.filter (·<d) := mem_filter.mpr ⟨p10_tail_mem.mp hu,by omega⟩
  have hV : v+a ∈ A.filter (·<d) := mem_filter.mpr ⟨p10_tail_mem.mp hv,by omega⟩
  rw [hpre] at hU hV
  simp only [mem_insert,mem_singleton] at hU hV
  omega

private def claim2_fourth_or_gen {A : Finset ℕ} {a b c d : ℕ}
    (h : A12 A a b) (hc : c ∈ A) (hd : d ∈ A) (hbd : b<d) (hcd : c<d)
    (hval : c=a+b) (hdval : d=a+c) (hne : a+c+a ≠ c+b)
    (hpre : A.filter (·<d) = {0,a,b,c}) (hrd : (A.filter (·<d)).card = 4) :
    4 ≤ (R (P10Tail A a) \ R ((P10Tail A a).erase 0)).card ∨
      (∀ x ∈ A, 5 ≤ (A.filter (·<x)).card →
        ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v) := by
  have hthree := claim2_new_third h hc hd hbd hcd hval hdval hne hpre
  obtain ⟨ha,hab,haA,_,_,_⟩ := h
  have hpos : 0 ∈ P10Tail A a := p10_tail_mem.mpr (by simpa using haA)
  by_cases H : ∀ x ∈ A, 5 ≤ (A.filter (·<x)).card → x-a ∈ R ((P10Tail A a).erase 0)
  · right
    intro x hx hr
    have hdx : d<x := claim2_rank_lt (by omega : (A.filter (·<d)).card < _)
    obtain ⟨u,hu,v,hv,huv,he⟩ := mem_R.mp (H x hx hr)
    obtain ⟨hu0,hu⟩ := mem_erase.mp hu
    obtain ⟨hv0,hv⟩ := mem_erase.mp hv
    have huA := p10_tail_mem.mp hu
    have hvA := p10_tail_mem.mp hv
    by_cases huv' : u<v
    · exact ⟨_,huA,_,hvA,by omega,by omega,by omega,by omega⟩
    · exact ⟨_,hvA,_,huA,by omega,by omega,by omega,by omega⟩
  · left
    push Not at H
    obtain ⟨x,hx,hr,hn⟩ := H
    have hdx : d<x := claim2_rank_lt (by omega : (A.filter (·<d)).card < _)
    have hxB : x-a ∈ P10Tail A a := p10_tail_mem.mpr (by rwa [show x-a+a=x by omega])
    have hm : x-a ∈ R (P10Tail A a) \ R ((P10Tail A a).erase 0) :=
      mem_sdiff.mpr ⟨mem_R.mpr ⟨0,hpos,_,hxB,by omega,by omega⟩,hn⟩
    have hl := card_le_card (insert_subset hm hthree)
    simpa [show x-a ≠ b-a by omega,show x-a ≠ b by omega,show x-a ≠ d-a by omega,
      show b-a ≠ b by omega,show b-a ≠ d-a by omega,show b ≠ d-a by omega] using hl

private def claim2_core (hG : G) (hP12 : P12) (hAFact : FactA) (h630 : P6_30)
    {A : Finset ℕ} {l a b c d : ℕ} (H : EngineCtx A l a b) (hBF : BF A.card)
    (hBgcd : ((A.erase 0).image (·-a)).gcd id = 1)
    (hPgcd : (A.erase l).gcd id = 1)
    (hc : c∈A) (hrc : (A.filter (·<c)).card=3)
    (hd : d∈A) (hrd : (A.filter (·<d)).card=4)
    (hLa : 2*A.card+a≤l+4)
    (hMa : ∃ x∈A, x≠l ∧ 2*A.card+a≤x+6)
    (hLb : 2*A.card+b≤l+6)
    (hMb : ∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) :
    3*A.card-7 ≤ (R A).card ∨
      (P10Tail A b).gcd id = 1 ∧ (R (P10Tail A b)).card = 3*A.card-13 ∧
      d=a+c ∧ a+c+a≠c+b ∧ (∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) ∧
      (∀ x∈A, 5≤(A.filter (·<x)).card →
        ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v) := by
  have Hcopy := H
  obtain ⟨hk,hN,_,_,h12,hI,_⟩ := Hcopy
  have h12copy := h12
  obtain ⟨ha,hab,haA,hbA,hmin,hnext⟩ := h12copy
  have hNcopy := hN
  obtain ⟨h0,hl,hlmax,hgcd⟩ := hNcopy
  have hbl := hlmax b hbA
  have hal := hlmax a haA
  obtain ⟨hval,hdcase,hpre⟩ := claim2_first_values h0 h12 hI hc hrc hd hrd
  have hcd : c<d := claim2_rank_lt (by omega : (A.filter (·<c)).card < _)
  obtain ⟨hBa,hB0,hBC⟩ := claim2_split_tails h12
  let B := P10Tail A a
  let C := P10Tail A b
  have hBa : B = (A.erase 0).image (·-a) := hBa
  have hB0 : B.erase 0 = ((A.erase 0).erase a).image (·-a) := hB0
  have hBC : B.erase 0 = C.image (·+(b-a)) := hBC
  have hBd : (A.filter (a≤·)) = A.erase 0 := by
    ext x
    simp only [mem_filter,mem_erase]
    exact ⟨fun ⟨hx,hxa⟩ => ⟨by omega,hx⟩,fun ⟨hx0,hx⟩ => ⟨hx,hmin x hx hx0⟩⟩
  have hBc : B.card=A.card-1 := by
    rw [show B.card=(A.filter (a≤·)).card from p10_tail_card,hBd,card_erase_of_mem h0]
  have hBzero : 0∈B := p10_tail_mem.mpr (by simpa using haA)
  have hCzero : 0∈C := p10_tail_mem.mpr (by simpa using hbA)
  have hCc : C.card=A.card-2 := by
    have he : (B.erase 0).card=C.card := by
      rw [hBC,card_image_of_injective _ (fun x y h => by omega)]
    rw [card_erase_of_mem hBzero,hBc] at he
    omega
  have hBR : (R B).card=(R (A.erase 0)).card := by
    rw [show (R B).card=(R (A.filter (a≤·))).card from p10_tail_Rcard,hBd]
  have hCR : (R (B.erase 0)).card=(R C).card := by
    rw [hBC,R_add_const,card_image_of_injective _ (fun x y h => by omega)]
  have hBg : B.gcd id=1 := by rwa [hBa]
  have hBtop : l-a∈B := p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hal])
  have hCtop : l-b∈C := p10_tail_mem.mpr (by rwa [Nat.sub_add_cancel hbl])
  have hBT (x : ℕ) (hx : x∈B) : x≤l-a := by
    have := hlmax (x+a) (p10_tail_mem.mp hx)
    omega
  have hCT (x : ℕ) (hx : x∈C) : x≤l-b := by
    have := hlmax (x+b) (p10_tail_mem.mp hx)
    omega
  have h2new := claim2_two_new h0 h12
  rw [← hBR] at h2new
  have hdiff := claim2_count_diff (erase_subset 0 B)
  rw [hCR] at hdiff
  have hsmall (ha1 : a=1) (hb4 : b<4) : 3*A.card-7 ≤ (R A).card := by
    subst a
    exact hAFact A l b H hBF hLa hBgcd hPgcd hb4
  by_cases hcG : C.gcd id=1
  · have hCbound := hBF C (l-b) (by omega) (by omega) (by omega)
      ⟨hCzero,hCtop,hCT,hcG⟩ (by omega)
    by_cases hDone : 3*A.card-7 ≤ (R A).card
    · exact Or.inl hDone
    · right
      have hdv : d=a+c := by
        rcases hdcase with hdv | hdv
        · exact hdv
        · by_cases ha1 : a=1
          · by_cases hb4 : b<4
            · exact (hDone (hsmall ha1 hb4)).elim
            · have he := h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
                (Or.inr ⟨ha1,by omega⟩) hdv hI
              rw [← hBa,← hB0] at he
              omega
          · have he := h630 A l a b c d (by omega) hN h12 hc hrc hd hrd
              (Or.inl (by omega)) hdv hI
            rw [← hBa,← hB0] at he
            omega
      have hne : a+c+a≠c+b := by
        intro he
        have hb2 : b=2*a := by omega
        have hg := claim2_gcd hgcd hI
        have hdiv : a ∣ a.gcd b := Nat.dvd_gcd (dvd_refl a) (by rw [hb2]; exact dvd_mul_left a 2)
        rw [hg] at hdiv
        have ha1 := Nat.dvd_one.mp hdiv
        exact hDone (hsmall ha1 (by omega))
      have h3 := card_le_card (claim2_new_third h12 hc hd (by omega) hcd hval hdv hne hpre)
      have hthree : 3 ≤ (R B \ R (B.erase 0)).card := by
        simpa [B,show b-a≠b by omega,show b-a≠d-a by omega,show b≠d-a by omega] using h3
      have heq : (R C).card = 3*A.card-13 := by omega
      have hgen := claim2_fourth_or_gen h12 hc hd (by omega) hcd hval hdv hne hpre hrd
      rcases hgen with hfour | hg
      · change 4 ≤ (R B \ R (B.erase 0)).card at hfour
        omega
      · exact ⟨hcG,heq,hdv,hne,hMb,hg⟩
  · left
    have he : ((B.erase 0).image (·-(b-a)))=C := by
      rw [hBC,image_image]
      simp only [Function.comp_def, Nat.add_sub_cancel]
      exact image_id'
    have hcG0 : C.gcd id ≠ 0 := by
      intro hz
      have hw : a ∈ C := p10_tail_mem.mpr (by rwa [← hval])
      have hzero := Finset.gcd_eq_zero_iff.mp hz a hw
      exact (Nat.ne_of_gt ha) hzero
    have hb12 := claim2_a12_shift h12 hc hval hd (by omega) hcd hpre
    have h := (hP12 hG B (l-a) (b-a) b (by omega) ⟨hBzero,hBtop,hBT,hBg⟩ hb12).2
      (Or.inl (by rw [he]; omega))
    omega

def claim2_long (hG : G) (hP12 : P12) (hAFact : FactA) (h630 : P6_30) {A : Finset ℕ}
    {l a b c d : ℕ} (hctx : Ctx6 A l a b c d) (hMb : ∃ x∈A, x≠l ∧ 2*A.card+b≤x+8) :
    3*A.card-7 ≤ (R A).card ∨ NF A l a b c d := by
  obtain ⟨H,hBF,hc,hrc,hd,hrd,hLa,hBgcd,hPgcd,hMa,hLb⟩ := hctx
  have h12 := H.2.2.2.2.1
  obtain ⟨_,_,_,_,ha,hb⟩ := h12
  have he : P10Tail A b = ((A.erase 0).erase a).image (·-b) := by
    unfold P10Tail
    congr 1
    ext x
    simp only [mem_filter,mem_erase]
    have hpos := H.2.2.2.2.1.1
    have hab := H.2.2.2.2.1.2.1
    exact ⟨fun ⟨hx,hxb⟩ => ⟨by omega,by omega,hx⟩,
      fun ⟨hxa,hx0,hx⟩ => ⟨hx,hb x hx hx0 hxa⟩⟩
  simpa only [NF,he] using claim2_core hG hP12 hAFact h630 H hBF hBgcd hPgcd
    hc hrc hd hrd hLa hMa hLb hMb

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def rank_eq_of_count {A : Finset ℕ} {x i : ℕ} (hx : x∈A)
    (h : (A.filter (·<x)).card=i) : atRank A i=x := by
  obtain ⟨j,hj,he⟩ := exists_atRank hx
  have hr := atRank_rank (A:=A) hj
  rw [he,h] at hr
  exact hr ▸ he

def below_rank_index {A : Finset ℕ} {i j : ℕ} (hi : i<A.card) (hj : j<A.card)
    (h : atRank A i < atRank A j) : i<j := by
  by_contra! hn
  exact (not_le_of_gt h) (atRank_le_of_le hi hn)

def tail_gen_of_shift {A : Finset ℕ} {a : ℕ} (ha : a∈A)
    (h : ∀ x∈A, 5≤(A.filter (·<x)).card →
      ∃ u∈A, ∃ v∈A, a<u ∧ u<v ∧ v<x ∧ x+a=u+v)
    (hrank : (A.filter (·<a)).card=1) : Gen5 (P10Tail A a) := by
  intro x hx hcount
  have hxA := p10_tail_mem.mp hx
  have hcount' : 5 ≤ (A.filter (·<x+a)).card := by
    change 4 ≤ (((A.filter (a≤·)).image (·-a)).filter (·<x)).card at hcount
    rw [suffix_shift_count] at hcount
    have hsplit := card_filter_add_card_filter_not (s:=A.filter (·<x+a)) (·<a)
    have hlow : (A.filter (·<x+a)).filter (·<a)=A.filter (·<a) := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
    have hhigh : (A.filter (·<x+a)).filter (fun y => ¬ y<a)=
        A.filter (fun y => a≤y ∧ y-a<x) := by
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hy,hyx⟩,hya⟩
        exact ⟨hy,by omega,by omega⟩
      · rintro ⟨hy,hya,hyx⟩
        exact ⟨⟨hy,by omega⟩,by omega⟩
    rw [hlow,hhigh,hrank] at hsplit
    omega
  obtain ⟨u,hu,v,hv,hau,huv,hvx,he⟩ := h _ hxA hcount'
  exact mem_R.mpr ⟨u-a,mem_erase.mpr ⟨by omega,p10_tail_mem.mpr (by rwa [show u-a+a=u by omega])⟩,
    v-a,mem_erase.mpr ⟨by omega,p10_tail_mem.mpr (by rwa [show v-a+a=v by omega])⟩,by omega,by omega⟩

def tail_generation_of_three_fresh {C : Finset ℕ} {x y z : ℕ}
    (h0 : 0∈C) (hord : 0<x ∧ x<y ∧ y<z) (hxyz : x∈C ∧ y∈C ∧ z∈C)
    (hnew : x∉R (C.erase 0) ∧ y∉R (C.erase 0) ∧ z∉R (C.erase 0))
    (hC : (R C).card ≤ (R (C.erase 0)).card+3)
    (hz : (C.filter (·<z)).card=3) : Gen5 C := by
  intro t ht htr
  have hzt : z<t := by
    by_contra! h
    have hs : C.filter (·<t)⊆C.filter (·<z) := fun a ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans_le h⟩
    have := card_le_card hs
    omega
  by_contra hn
  have hc : ({x,y,z,t} : Finset ℕ) ⊆ R C \ R (C.erase 0) := by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.1,by omega,by omega⟩,hnew.1⟩
    · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.2.1,by omega,by omega⟩,hnew.2.1⟩
    · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,hxyz.2.2,by omega,by omega⟩,hnew.2.2⟩
    · exact mem_sdiff.mpr ⟨mem_R.mpr ⟨0,h0,_,ht,by omega,by omega⟩,hn⟩
  have hc' := card_le_card hc
  simp [show x≠y by omega,show x≠z by omega,show x≠t by omega,
    show y≠z by omega,show y≠t by omega,show z≠t by omega] at hc'
  have hf := card_sdiff_add_card_eq_card (R_mono (erase_subset 0 C))
  omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def below_five_eq {A : Finset ℕ} {a b c d e : ℕ}
    (hd : d∈A) (he : e∈A) (hrd : (A.filter (·<d)).card=4)
    (hre : (A.filter (·<e)).card=5) (hpre : A.filter (·<d)={0,a,b,c}) :
    A.filter (·<e)={0,a,b,c,d} := by
  have hde : d<e := by
    rw [←rank_eq_of_count hd hrd,←rank_eq_of_count he hre]
    have hn : 5<A.card := by
      have hh : insert e (A.filter (·<e))⊆A := insert_subset he (filter_subset _ _)
      have h := card_le_card hh
      rw [card_insert_of_notMem (by simp),hre] at h
      omega
    exact atRank_strict hn (by decide)
  have hsub : insert d (A.filter (·<d))⊆A.filter (·<e) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact mem_filter.mpr ⟨hd,hde⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hde⟩
  have hEq : insert d (A.filter (·<d))=A.filter (·<e) :=
    eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem (by simp),hrd,hre])
  rw [hpre] at hEq
  rw [←hEq]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

def claim3_seven_shape {A : Finset ℕ} {L a b c d p q : ℕ}
    (hN : Normal A L) (ha : A12 A a b) (hc : c∈A) (hd : d∈A)
    (hrc : (A.filter (·<c)).card=3) (hrd : (A.filter (·<d)).card=4)
    (hpre : A.filter (·<d)={0,a,b,c}) (hce : c=a+b) (hde : d=a+c)
    (hp : 0<p) (hpq : p<q)
    (hD : P10Tail A c={0,p,q,p+q,2*p+q,p+2*q,2*p+2*q}) :
    p=a ∧ A={0,a,b,a+b,2*a+b,q+a+b,q+2*a+b,q+3*a+b,2*q+2*a+b,2*q+3*a+b} := by
  have ha0 := ha.1
  have hab := ha.2.1
  have hcp : c+p ∈ A := by
    have h := p10_tail_mem.mp (by rw [hD]; simp : p∈P10Tail A c)
    simpa [Nat.add_comm] using h
  have hdp : d-c∈P10Tail A c := p10_tail_mem.mpr (by rwa [show d-c+c=d by omega])
  rw [hD] at hdp
  simp only [mem_insert,mem_singleton] at hdp
  have hdc : d≤c+p := by
    by_contra! hn
    have hx : c+p∈A.filter (·<d) := mem_filter.mpr ⟨hcp,hn⟩
    rw [hpre] at hx
    simp only [mem_insert,mem_singleton] at hx
    omega
  have hpa : p=a := by omega
  refine ⟨hpa,?_⟩
  subst p
  ext x
  have H (z : ℕ) : z ∈ P10Tail A c ↔ z+c∈A := p10_tail_mem
  by_cases hx : c≤x
  · have h := H (x-c)
    rw [Nat.sub_add_cancel hx,hD] at h
    simp only [mem_insert,mem_singleton] at h ⊢
    have hxc := Nat.sub_add_cancel hx
    constructor
    · intro hA; have := h.mpr hA; omega
    · intro he; apply h.mp; omega
  · have h : x∈A ↔ x∈A.filter (·<d) :=
      ⟨fun hxA => mem_filter.mpr ⟨hxA,by omega⟩,fun h => (mem_filter.mp h).1⟩
    rw [h,hpre]
    simp only [mem_insert,mem_singleton]
    omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def LD_of_LocallyDense {A : Finset ℕ} {l : ℕ} (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hld : LocallyDense A) (hlarge : 2 * A.card ≤ l + 2) : LD A l := by
  refine ⟨fun a ha ha0 hal => ?_, hlarge⟩
  have hal' : a < l := lt_of_le_of_ne (hle a ha) hal
  have hi1 : 1 ≤ (A.filter (· < a)).card :=
    card_pos.2 ⟨0, mem_filter.2 ⟨h0, Nat.pos_of_ne_zero ha0⟩⟩
  have hik : (A.filter (· < a)).card + 2 ≤ A.card := by
    have hsub : A.filter (· < a) ⊆ (A.erase a).erase l := by
      intro x hx
      simp only [mem_filter] at hx
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hx.1⟩⟩
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hal h.symm, hl⟩), card_erase_of_mem ha] at h1
    have : 2 ≤ A.card := by
      have := card_le_card (show ({0, l} : Finset ℕ) ⊆ A by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [card_pair (by omega)] at this; exact this
    omega
  by_contra hc
  push Not at hc
  have h := hld _ hi1 hik
  have hsub : A.filter (· < 2 * (A.filter (· < a)).card) ⊆ A.filter (· < a) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have := card_le_card hsub
  omega

def card_R_erase_zero_add_two {A : Finset ℕ} {a₁ a₂ : ℕ} (h0 : 0 ∈ A) (h12 : A12 A a₁ a₂) :
    (R (A.erase 0)).card + 2 ≤ (R A).card := by
  obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩ := h12
  have hlow : ∀ x ∈ R (A.erase 0), a₁ + a₂ ≤ x := by
    intro x hx
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_R.1 hx
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
    have h1u := hmin1 u hu' hu0; have h1v := hmin1 v hv' hv0
    by_cases hua : u = a₁
    · have := hmin2 v hv' hv0 (by omega); omega
    · have := hmin2 u hu' hu0 hua; omega
  have hsub : insert a₁ (insert a₂ (R (A.erase 0))) ⊆ R A := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact mem_R.2 ⟨0, h0, x, ha1, by omega, by omega⟩
    · exact mem_R.2 ⟨0, h0, x, ha2, by omega, by omega⟩
    · exact R_mono (erase_subset 0 A) hx
  have h1 : a₂ ∉ R (A.erase 0) := fun h => by have := hlow _ h; omega
  have h2 : a₁ ∉ insert a₂ (R (A.erase 0)) := by
    simp only [mem_insert, not_or]; exact ⟨by omega, fun h => by have := hlow _ h; omega⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at this
  omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def card_R_le_choose (M : Finset ℕ) : (R M).card ≤ M.card.choose 2 := by
  classical
  have hsub : R M ⊆ (M.powersetCard 2).image (fun s => s.sum id) := by
    intro v hv
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_R.1 hv
    refine mem_image.2 ⟨{a, b}, mem_powersetCard.2 ⟨?_, card_pair hab⟩, by simp [sum_pair hab]⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  calc (R M).card ≤ ((M.powersetCard 2).image (fun s => s.sum id)).card := card_le_card hsub
    _ ≤ (M.powersetCard 2).card := card_image_le
    _ = M.card.choose 2 := card_powersetCard 2 M

def R_prefix_inter_suffix (A : Finset ℕ) {x y : ℕ} :
    R (A.filter (· ≤ x)) ∩ R (A.filter (y ≤ ·)) ⊆ R (A.filter (fun z => y ≤ z ∧ z ≤ x)) := by
  intro v hv
  obtain ⟨h1, h2⟩ := mem_inter.1 hv
  obtain ⟨p, hp, q, hq, hpq, hs⟩ := mem_R.1 h1
  obtain ⟨r, hr, s, hs', hrs, hs2⟩ := mem_R.1 h2
  simp only [mem_filter] at hp hq hr hs'
  by_cases hsx : s ≤ x ∧ r ≤ x
  · exact mem_R.2 ⟨r, mem_filter.2 ⟨hr.1, hr.2, hsx.2⟩, s, mem_filter.2 ⟨hs'.1, hs'.2, hsx.1⟩,
      hrs, hs2⟩
  · by_cases hpy : y ≤ p ∧ y ≤ q
    · exact mem_R.2 ⟨p, mem_filter.2 ⟨hp.1, hpy.1, hp.2⟩, q, mem_filter.2 ⟨hq.1, hpy.2, hq.2⟩,
        hpq, hs⟩
    · exfalso; omega

def card_R_glue (A : Finset ℕ) (x y : ℕ) :
    (R (A.filter (· ≤ x))).card + (R (A.filter (y ≤ ·))).card ≤
      (R A).card + (R (A.filter (fun z => y ≤ z ∧ z ≤ x))).card := by
  have hU : R (A.filter (· ≤ x)) ∪ R (A.filter (y ≤ ·)) ⊆ R A :=
    union_subset (R_mono (filter_subset _ _)) (R_mono (filter_subset _ _))
  have h1 := card_le_card hU
  have h2 := card_union_add_card_inter (R (A.filter (· ≤ x))) (R (A.filter (y ≤ ·)))
  have h3 := card_le_card (R_prefix_inter_suffix A (x := x) (y := y))
  omega

def gcd_suffix_of_HMax {A : Finset ℕ} {l p : ℕ} (h0 : 0 ∈ A) (hl : l ∈ A)
    (hle : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hmax : HMax A l) (hp : p ∈ A)
    (h3 : 3 ≤ (A.filter (p ≤ ·)).card) :
    ((A.filter (p ≤ ·)).image (· - p)).gcd id = 1 := by
  classical
  set d := ((A.filter (p ≤ ·)).image (· - p)).gcd id with hd
  have hcong : ∀ z ∈ A, p ≤ z → z ≡ p [MOD d] := by
    intro z hz hpz
    have : d ∣ z - p := gcd_dvd (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hpz⟩, rfl⟩)
    exact ((Nat.modEq_iff_dvd' hpz).2 this).symm
  by_contra hd1
  set N := A.filter (fun z => ¬ z ≡ p [MOD d]) with hN
  have hNne : N.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hall : ∀ z ∈ A, z ≡ p [MOD d] := by
      intro z hz; by_contra h
      have : z ∈ N := mem_filter.2 ⟨hz, h⟩
      rw [hne] at this; simp at this
    apply hd1
    apply Nat.dvd_one.1
    rw [← hg]
    apply Finset.dvd_gcd
    intro z hz
    exact Nat.modEq_zero_iff_dvd.1 ((hall z hz).trans (hall 0 h0).symm)
  set m := N.max' hNne with hm
  have hmN : m ∈ N := max'_mem N hNne
  have hmA := (mem_filter.1 hmN).1
  have hmp : m < p := by
    by_contra h; exact (mem_filter.1 hmN).2 (hcong m hmA (by omega))
  have habove : 3 ≤ (A.filter (m < ·)).card := by
    refine le_trans h3 (card_le_card ?_)
    intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hmax m hmA habove)
  have hul := ne_of_mem_erase hu; have hvl := ne_of_mem_erase hv
  have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
  have hul' := lt_of_le_of_ne (hle u hu') hul; have hvl' := lt_of_le_of_ne (hle v hv') hvl
  have hcongN : ∀ z ∈ A, m < z → z ≡ p [MOD d] := by
    intro z hz hmz
    by_contra h
    have := le_max' N z (mem_filter.2 ⟨hz, h⟩)
    omega
  have hu1 := hcongN u hu' (by omega)
  have hv1 := hcongN v hv' (by omega)
  have hl1 := hcong l hl (hle p hp)
  have hsum : m + p ≡ p + p [MOD d] := by
    have e1 : m + l ≡ m + p [MOD d] := Nat.ModEq.add_left m hl1
    have e2 : u + v ≡ p + p [MOD d] := Nat.ModEq.add hu1 hv1
    rw [show m + l = u + v by omega] at e1
    exact e1.symm.trans e2
  exact (mem_filter.1 hmN).2 (Nat.ModEq.add_right_cancel' p hsum)

def factA (hF : F) (hG : G) (hP12 : P12) (hP630 : P6_30) : FactA := by
  classical
  intro A l a₂ hctx hBF hlow hgB hgP ha24
  obtain ⟨hk10, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12, hgen, hmax⟩ := hctx
  have h12' := h12
  obtain ⟨-, ha12, h1A, ha2, hmin1, hmin2⟩ := h12
  set k := A.card with hk
  have hpos : ∀ z ∈ A, z ≠ 0 → z ≠ 1 → a₂ ≤ z := fun z hz h0 h1 => hmin2 z hz h0 h1
  obtain ⟨a₃, ha3A, ha23, ha3min⟩ : ∃ a₃ ∈ A, a₂ < a₃ ∧ ∀ z ∈ A, a₂ < z → a₃ ≤ z := by
    have hne3 : (A.filter (a₂ < ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne3)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₂ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  have hbelow3 : ∀ z ∈ A, z < a₃ → z = 0 ∨ z = 1 ∨ z = a₂ := by
    intro z hz hz3
    by_contra h; push Not at h
    have := hpos z hz h.1 h.2.1
    have := ha3min z hz (by omega); omega
  have ha3v : a₃ = a₂ + 1 := by
    obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen a₃ ha3A (by omega) (by omega) (by omega))
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    rcases hbelow3 u (mem_of_mem_erase hu) (by omega) with h | h | h <;>
    rcases hbelow3 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' <;> omega
  obtain ⟨a₄, ha4A, ha34, ha4min⟩ : ∃ a₄ ∈ A, a₃ < a₄ ∧ ∀ z ∈ A, a₃ < z → a₄ ≤ z := by
    have hne4 : (A.filter (a₃ < ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne4)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (a₃ < ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  have hbelow4 : ∀ z ∈ A, z < a₄ → z = 0 ∨ z = 1 ∨ z = a₂ ∨ z = a₃ := by
    intro z hz hz4
    by_cases h : z < a₃
    · rcases hbelow3 z hz h with h | h | h <;> simp [h]
    · have : ¬ a₃ < z := fun h' => by have := ha4min z hz h'; omega
      right; right; right; omega
  have ha4v : a₄ ≤ 7 := by
    obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen a₄ ha4A (by omega) (by omega) (by omega))
    have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
    rcases hbelow4 u (mem_of_mem_erase hu) (by omega) with h | h | h | h <;>
    rcases hbelow4 v (mem_of_mem_erase hv) (by omega) with h' | h' | h' | h' <;> omega
  have hgood : ∀ j, 1 ≤ j → j ≤ 4 → j + 1 ≤ lowCount A j := by
    intro j hj1 hj4
    unfold lowCount
    have key : ∀ S : Finset ℕ, S ⊆ A → (∀ z ∈ S, z < 2 * j) → j + 1 ≤ S.card →
        j + 1 ≤ (A.filter (· < 2 * j)).card := by
      intro S hSA hS hc
      exact le_trans hc (card_le_card (fun z hz => mem_filter.2 ⟨hSA hz, hS z hz⟩))
    have hsub : ∀ S : Finset ℕ, S ⊆ {0, 1, a₂, a₃, a₄} → S ⊆ A := by
      intro S hS z hz
      have := hS hz; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1A
      · exact ha2
      · exact ha3A
      · exact ha4A
    interval_cases j
    · refine key {0, 1} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) (by simp)
    · refine key {0, 1, a₂} (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
    · refine key {0, 1, a₂, a₃}
        (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_pair (by omega)]
    · refine key {0, 1, a₂, a₃, a₄}
        (hsub _ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; omega))
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; omega) ?_
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  have hbadk : lowCount A (k - 2) ≤ k - 2 := by
    unfold lowCount
    have hsub : A.filter (· < 2 * (k - 2)) ⊆ (A.erase l).erase s := by
      intro z hz; simp only [mem_filter] at hz
      exact mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hz.1⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨hsl, hs⟩), card_erase_of_mem hl] at this
    omega
  have hex : ∃ j, 1 ≤ j ∧ lowCount A j ≤ j := ⟨k - 2, by omega, hbadk⟩
  set t := Nat.find hex with ht
  have htspec : 1 ≤ t ∧ lowCount A t ≤ t := Nat.find_spec hex
  have htmin : ∀ j, 1 ≤ j → j < t → j + 1 ≤ lowCount A j := by
    intro j hj hjt
    have := Nat.find_min hex hjt
    push Not at this
    exact this hj
  have ht5 : 5 ≤ t := by
    by_contra h
    have := hgood t htspec.1 (by omega); omega
  have htk : t ≤ k - 2 := Nat.find_min' hex ⟨by omega, hbadk⟩
  have hlt : lowCount A t = t := by
    have h1 := htmin (t - 1) (by omega) (by omega)
    have h2 := lowCount_mono A (show t - 1 ≤ t by omega)
    have := htspec.2
    rw [show t - 1 + 1 = t by omega] at h1
    omega
  obtain ⟨x, hxA, hx2t, hxmin⟩ : ∃ x ∈ A, 2 * t ≤ x ∧ ∀ z ∈ A, 2 * t ≤ z → x ≤ z := by
    have hne : (A.filter (2 * t ≤ ·)).Nonempty := ⟨l, mem_filter.2 ⟨hl, by omega⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 (min'_mem _ hne)
    exact ⟨_, h1, h2, fun z hz hz2 => min'_le (A.filter (2 * t ≤ ·)) z (mem_filter.2 ⟨hz, hz2⟩)⟩
  set A1 := A.filter (· ≤ x) with hA1
  have hcut : ∀ c, c ≤ x → A.filter (· < c) = A1.filter (· < c) := by
    intro c hc; ext z; simp only [hA1, mem_filter]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨⟨hz, by omega⟩, h⟩
    · rintro ⟨⟨hz, -⟩, h⟩; exact ⟨hz, h⟩
  have hA1eq : A1 = A.filter (· < 2 * t) ∪ {x} := by
    ext z; simp only [hA1, mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hz, hzx⟩
      by_cases h : z < 2 * t
      · exact Or.inl ⟨hz, h⟩
      · right; have := hxmin z hz (by omega); omega
    · rintro (⟨hz, h⟩ | rfl)
      · exact ⟨hz, by omega⟩
      · exact ⟨hxA, le_rfl⟩
  have hA1card : A1.card = t + 1 := by
    rw [hA1eq, card_union_of_disjoint (by
      rw [disjoint_singleton_right]; simp only [mem_filter, not_and, not_lt]; intro _; omega),
      card_singleton]
    have := hlt; unfold lowCount at this; rw [this]
  have hLD1 : LocallyDense A1 := by
    intro i hi1 hi2
    rw [hA1card] at hi2
    rw [← hcut (2 * i) (by omega)]
    exact htmin i hi1 (by omega)
  have h1A1 : 1 ∈ A1 := mem_filter.2 ⟨h1A, by omega⟩
  have h0A1 : 0 ∈ A1 := mem_filter.2 ⟨h0, by omega⟩
  have hxA1 : x ∈ A1 := mem_filter.2 ⟨hxA, le_rfl⟩
  have hleA1 : ∀ z ∈ A1, z ≤ x := fun z hz => (mem_filter.1 hz).2
  have hNA1 : Normal A1 x := ⟨h0A1, hxA1, hleA1, Nat.dvd_one.1 (gcd_dvd h1A1)⟩
  have hFA1 := hF A1 x (by omega) hNA1
    (LD_of_LocallyDense h0A1 hxA1 hleA1 hLD1 (by rw [hA1card]; omega))
  rw [hA1card] at hFA1
  have hbase := card_R_erase_zero_add_two h0 h12'
  have hmemA : ∀ z, z ≤ x → (z ∈ A ↔ z ∈ A1) :=
    fun z hz => ⟨fun h => mem_filter.2 ⟨h, hz⟩, fun h => (mem_filter.1 h).1⟩
  by_cases heq : (R A1).card = 3 * (t + 1) - 7
  ·
    have hsh := hFA1.2 heq
    have hfacts : 2 ∉ A1 ∧ 5 ∉ A1 ∧ 3 ∈ A1 ∧ 4 ∈ A1 ∧ (6 ∈ A1 ∨ A1 = {0, 1, 3, 4, 7, 10}) := by
      rcases hsh with ⟨hmod, hA⟩ | ⟨hmod, hA⟩
      · by_cases ht8 : 8 ≤ t
        · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
            simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
        · have ht5' : t = 5 := by omega
          rw [hA, ht5']; decide
      · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> rw [hA] <;>
          simp only [mem_union, mem_filter, mem_range, mem_Icc, and_true, Nat.reduceMod] <;> omega
    obtain ⟨h2n, h5n, h3m, h4m, h6⟩ := hfacts
    have h2nA : 2 ∉ A := fun h => h2n ((hmemA 2 (by omega)).1 h)
    have h5nA : 5 ∉ A := fun h => h5n ((hmemA 5 (by omega)).1 h)
    have ha2v : a₂ = 3 := by
      have : a₂ ≠ 2 := fun h => h2nA (h ▸ ha2)
      omega
    rcases h6 with h6 | hA1v
    · exfalso
      have h6A : 6 ∈ A := (hmemA 6 (by omega)).2 h6
      obtain ⟨u, hu, v, hv, huv, hs⟩ := mem_R.1 (hgen 6 h6A (by omega) (by omega) (by omega))
      have hu' := mem_of_mem_erase hu; have hv' := mem_of_mem_erase hv
      have hu0 := ne_of_mem_erase hu; have hv0 := ne_of_mem_erase hv
      have hu2 : u ≠ 2 := fun h => h2nA (h ▸ hu')
      have hv2 : v ≠ 2 := fun h => h2nA (h ▸ hv')
      have hu5 : u ≠ 5 := fun h => h5nA (h ▸ hu')
      have hv5 : v ≠ 5 := fun h => h5nA (h ▸ hv')
      omega
    · subst ha2v
      have h3A : 3 ∈ A := ha2
      have h4A : 4 ∈ A := (hmemA 4 (by omega)).2 (by rw [hA1v]; decide)
      have h7A : 7 ∈ A := (hmemA 7 (by omega)).2 (by rw [hA1v]; decide)
      have hr4 : (A.filter (· < 4)).card = 3 := by rw [hcut 4 (by omega), hA1v]; decide
      have hr7 : (A.filter (· < 7)).card = 4 := by rw [hcut 7 (by omega), hA1v]; decide
      rcases hP630 A l 1 3 4 7 (by omega) ⟨h0, hl, hle, hgcd⟩ h12' h4A hr4 h7A hr7
          (Or.inr ⟨rfl, le_rfl⟩) rfl hgen with hdone | h4
      · exact hdone
      · have hS1 : ∀ z ∈ A.erase 0, 1 ≤ z := fun z hz => by
          have := ne_of_mem_erase hz; omega
        set E := (A.erase 0).erase 1 with hE
        have hEA : ∀ z ∈ E, z ∈ A := fun z hz => mem_of_mem_erase (mem_of_mem_erase hz)
        have hE3 : ∀ z ∈ E, 3 ≤ z := by
          intro z hz
          exact hpos z (hEA z hz) (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
        set B := (A.erase 0).image (· - 1) with hB
        set B0 := E.image (· - 1) with hB0
        set C := E.image (· - 3) with hC
        have hRB : (R B).card = (R (A.erase 0)).card := card_R_sub_const _ 1 hS1
        have hRB0 : (R B0).card = (R E).card :=
          card_R_sub_const _ 1 (fun z hz => by have := hE3 z hz; omega)
        have hRC : (R C).card = (R E).card := card_R_sub_const _ 3 hE3
        have hB0B : R B0 ⊆ R B := R_mono (image_subset_image (erase_subset 1 _))
        have hsd := card_sdiff_add_card_eq_card hB0B
        have hEcard : E.card = k - 2 := by
          rw [hE, card_erase_of_mem (mem_erase.2 ⟨by omega, h1A⟩), card_erase_of_mem h0]; omega
        have hCcard : C.card = k - 2 := by
          rw [hC, card_image_of_injOn (fun a ha b hb h => by
            have := hE3 a ha; have := hE3 b hb; omega), hEcard]
        have hlE : l ∈ E := mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hl⟩⟩
        have h3E : 3 ∈ E := mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, h3A⟩⟩
        have hl0C : l - 3 ∈ C := mem_image.2 ⟨l, hlE, rfl⟩
        by_cases hgC : C.gcd id = 1
        · have hNC : Normal C (l - 3) := ⟨mem_image.2 ⟨3, h3E, rfl⟩, hl0C, fun c hc => by
            obtain ⟨z, hz, rfl⟩ := mem_image.1 hc; have := hle z (hEA z hz); omega, hgC⟩
          have := hBF C (l - 3) (by omega) (by omega) (by omega) hNC (by omega)
          omega
        · have hgC0 : C.gcd id ≠ 0 := by
            intro h
            have := (Finset.gcd_eq_zero_iff.1 h) (l - 3) hl0C
            simp only [id] at this; omega
          have hmemB : ∀ b, b ∈ B ↔ b + 1 ∈ A := by
            intro b
            constructor
            · intro hb
              obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
              rw [Nat.sub_add_cancel (hS1 z hz)]; exact mem_of_mem_erase hz
            · intro hb
              exact mem_image.2 ⟨b + 1, mem_erase.2 ⟨by omega, hb⟩, by simp⟩
          have hBC : (B.erase 0).image (· - 2) = C := by
            ext z
            rw [hC]
            simp only [mem_image, mem_erase]
            constructor
            · rintro ⟨b, ⟨hb0, hb⟩, rfl⟩
              have hbA := (hmemB b).1 hb
              refine ⟨b + 1, mem_erase.2 ⟨by omega, mem_erase.2 ⟨by omega, hbA⟩⟩, by omega⟩
            · rintro ⟨a, ha, rfl⟩
              have := hE3 a ha
              have hA1' : a - 1 + 1 ∈ A := by rw [Nat.sub_add_cancel (by omega)]; exact hEA a ha
              refine ⟨a - 1, ⟨by omega, (hmemB _).2 hA1'⟩, by omega⟩
          have hBcard : B.card = k - 1 := by
            rw [hB, card_image_of_injOn (fun a ha b hb h => by
              have := hS1 a ha; have := hS1 b hb; omega), card_erase_of_mem h0]
          have hA12B : A12 B 2 3 := by
            refine ⟨by omega, by omega, (hmemB 2).2 h3A, (hmemB 3).2 h4A, ?_, ?_⟩
            · intro b hb hb0
              have := hpos (b + 1) ((hmemB b).1 hb) (by omega) (by omega); omega
            · intro b hb hb0 hb2
              have hbA := (hmemB b).1 hb
              by_contra hlt
              rcases hbelow3 (b + 1) hbA (by omega) with h | h | h <;> omega
          have hNB : Normal B (l - 1) := ⟨(hmemB 0).2 (by simpa using h1A),
            (hmemB _).2 (by rw [Nat.sub_add_cancel (by omega)]; exact hl),
            fun b hb => by have := hle _ ((hmemB b).1 hb); omega, hgB⟩
          have := (hP12 hG B (l - 1) 2 3 (by omega) hNB hA12B).2 (Or.inl (by rw [hBC]; omega))
          omega
  · have hR1 : 3 * (t + 1) - 6 ≤ (R A1).card := by have := hFA1.1; omega
    have hglue : ∀ y n : ℕ, y ∈ A → y ≤ x →
        (A.filter (fun z => y ≤ z ∧ z ≤ x)).card ≤ n →
        3 ≤ (A.filter (y ≤ ·)).card → (A.filter (y ≤ ·)).card < k →
        (A.filter (y ≤ ·)).card ≠ 7 → 2 * (A.filter (y ≤ ·)).card ≤ l - y + 2 →
        (R A1).card + (3 * (A.filter (y ≤ ·)).card - 7) ≤ (R A).card + n.choose 2 := by
      intro y n hyA hyx hMn h3 hlt' h7 h2
      set A2 := A.filter (y ≤ ·) with hA2
      have hA2y : ∀ z ∈ A2, y ≤ z := fun z hz => (mem_filter.1 hz).2
      set D := A2.image (· - y) with hD
      have hDcard : D.card = A2.card := card_image_of_injOn (fun a ha b hb h => by
        have := hA2y a ha; have := hA2y b hb; omega)
      have hRD : (R D).card = (R A2).card := card_R_sub_const A2 y hA2y
      have hgD : D.gcd id = 1 := gcd_suffix_of_HMax h0 hl hle hgcd hmax hyA h3
      have hlA2 : l ∈ A2 := mem_filter.2 ⟨hl, hle y hyA⟩
      have hNorm : Normal D (l - y) := ⟨mem_image.2 ⟨y, mem_filter.2 ⟨hyA, le_rfl⟩, by simp⟩,
        mem_image.2 ⟨l, hlA2, rfl⟩, fun d hd => by
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hd; have := hle z (mem_filter.1 hz).1; omega, hgD⟩
      have hBFD := hBF D (l - y) (by omega) (by omega) (by omega) hNorm (by omega)
      have hglue0 := card_R_glue A x y
      rw [← hA1, ← hA2] at hglue0
      have hRM := card_R_le_choose (A.filter (fun z => y ≤ z ∧ z ≤ x))
      have hch := Nat.choose_le_choose 2 hMn
      rw [hDcard, hRD] at hBFD
      omega
    set L0 := A.filter (· < 2 * t) with hL0
    have hL0card : L0.card = t := by have := hlt; unfold lowCount at this; exact this
    have hL0ne : L0.Nonempty := card_pos.1 (by omega)
    obtain ⟨p1, hp1L, hp1max⟩ : ∃ p ∈ L0, ∀ z ∈ L0, z ≤ p :=
      ⟨_, max'_mem _ hL0ne, fun z hz => le_max' _ z hz⟩
    have hL1ne : (L0.erase p1).Nonempty := card_pos.1 (by rw [card_erase_of_mem hp1L]; omega)
    obtain ⟨p2, hp2L, hp2max⟩ : ∃ p ∈ L0.erase p1, ∀ z ∈ L0.erase p1, z ≤ p :=
      ⟨_, max'_mem _ hL1ne, fun z hz => le_max' _ z hz⟩
    have hL2ne : ((L0.erase p1).erase p2).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega)
    obtain ⟨p3, hp3L, hp3max⟩ : ∃ p ∈ (L0.erase p1).erase p2, ∀ z ∈ (L0.erase p1).erase p2, z ≤ p :=
      ⟨_, max'_mem _ hL2ne, fun z hz => le_max' _ z hz⟩
    have hp1 := mem_filter.1 hp1L
    have hp2 := mem_filter.1 (mem_of_mem_erase hp2L)
    have hp3 := mem_filter.1 (mem_of_mem_erase (mem_of_mem_erase hp3L))
    have hp21 : p2 < p1 :=
      lt_of_le_of_ne (hp1max p2 (mem_of_mem_erase hp2L)) (ne_of_mem_erase hp2L)
    have hp32 : p3 < p2 :=
      lt_of_le_of_ne (hp2max p3 (mem_of_mem_erase hp3L)) (ne_of_mem_erase hp3L)
    have hb2 : ∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z < p2 := by
      intro z hz h2t h1 h2
      have := hp2max z (mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩); omega
    have hb3 : ∀ z ∈ A, z < 2 * t → z ≠ p1 → z ≠ p2 → z ≠ p3 → z < p3 := by
      intro z hz h2t h1 h2 h3
      have := hp3max z (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_filter.2 ⟨hz, h2t⟩⟩⟩); omega
    have hcnt2 : (A.filter (· < p2)).card = t - 2 := by
      have : A.filter (· < p2) = (L0.erase p1).erase p2 := by
        ext z; simp only [hL0, mem_filter, mem_erase]
        constructor
        · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, hz, by omega⟩
        · rintro ⟨h2, h1, hz, h⟩; exact ⟨hz, hb2 z hz h h1 h2⟩
      rw [this, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
    have hcnt3 : (A.filter (· < p3)).card = t - 3 := by
      have : A.filter (· < p3) = ((L0.erase p1).erase p2).erase p3 := by
        ext z; simp only [hL0, mem_filter, mem_erase]
        constructor
        · rintro ⟨hz, h⟩; exact ⟨by omega, by omega, by omega, hz, by omega⟩
        · rintro ⟨h3, h2, h1, hz, h⟩; exact ⟨hz, hb3 z hz h h1 h2 h3⟩
      rw [this, card_erase_of_mem hp3L, card_erase_of_mem hp2L, card_erase_of_mem hp1L]; omega
    have hsuf : ∀ y, (A.filter (y ≤ ·)).card + (A.filter (· < y)).card = k := by
      intro y
      have h := card_filter_add_card_filter_not (s := A) (p := (· < y))
      have he : A.filter (fun z => ¬ z < y) = A.filter (y ≤ ·) := by
        ext z; simp only [mem_filter, not_lt]
      rw [he] at h; omega
    have hp2b : p2 < 2 * (t - 2) := by
      by_contra h
      have hg := htmin (t - 2) (by omega) (by omega)
      unfold lowCount at hg
      have := card_le_card (show A.filter (· < 2 * (t - 2)) ⊆ A.filter (· < p2) by
        intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
      omega
    have hp3b : p3 < 2 * (t - 3) := by
      by_contra h
      have hg := htmin (t - 3) (by omega) (by omega)
      unfold lowCount at hg
      have := card_le_card (show A.filter (· < 2 * (t - 3)) ⊆ A.filter (· < p3) by
        intro z hz; simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
      omega
    have hover : ∀ z ∈ A, p3 ≤ z → z ≤ x → z = p3 ∨ z = p2 ∨ z = p1 ∨ z = x := by
      intro z hz h1 h2
      by_cases h : z < 2 * t
      · by_contra hc; push Not at hc
        have := hb3 z hz h hc.2.2.1 hc.2.1 hc.1; omega
      · have := hxmin z hz (by omega); right; right; right; omega
    by_cases htk5 : t + 5 = k
    ·
      have hM : (A.filter (fun z => p3 ≤ z ∧ z ≤ x)).card ≤ 4 := by
        calc _ ≤ ({p3, p2, p1, x} : Finset ℕ).card := card_le_card (by
              intro z hz; obtain ⟨hz, h1, h2⟩ := by simpa only [mem_filter] using hz
              simp only [mem_insert, mem_singleton]; exact hover z hz h1 h2)
          _ ≤ 4 := card_le_four
      have h8 := hsuf p3
      have := hglue p3 4 hp3.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
      have hc : (4 : ℕ).choose 2 = 6 := by decide
      omega
    ·
      have hM : (A.filter (fun z => p2 ≤ z ∧ z ≤ x)).card ≤ 3 := by
        calc _ ≤ ({p2, p1, x} : Finset ℕ).card := card_le_card (by
              intro z hz; obtain ⟨hz, h1, h2⟩ := by simpa only [mem_filter] using hz
              simp only [mem_insert, mem_singleton]
              rcases hover z hz (by omega) h2 with h | h | h | h
              · omega
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h))
          _ ≤ 3 := card_le_three
      have h8 := hsuf p2
      have := hglue p2 3 hp2.1 (by omega) hM (by omega) (by omega) (by omega) (by omega)
      have hc : (3 : ℕ).choose 2 = 3 := by decide
      omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def exists_A12 {A : Finset ℕ} (h0 : 0 ∈ A) (h3 : 3 ≤ A.card) : ∃ a₁ a₂, A12 A a₁ a₂ := by
  classical
  have hne1 : (A.erase 0).Nonempty := card_pos.1 (by rw [card_erase_of_mem h0]; omega)
  set a₁ := (A.erase 0).min' hne1
  have ha1 := min'_mem _ hne1
  have hne2 : ((A.erase 0).erase a₁).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem ha1, card_erase_of_mem h0]; omega)
  set a₂ := ((A.erase 0).erase a₁).min' hne2
  have ha2 := min'_mem _ hne2
  refine ⟨a₁, a₂, Nat.pos_of_ne_zero (ne_of_mem_erase ha1), ?_, mem_of_mem_erase ha1,
    mem_of_mem_erase (mem_of_mem_erase ha2), ?_, ?_⟩
  · exact lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase ha2)) (ne_of_mem_erase ha2).symm
  · intro a ha ha0; exact min'_le _ a (mem_erase.2 ⟨ha0, ha⟩)
  · intro a ha ha0 ha1'; exact min'_le _ a (mem_erase.2 ⟨ha1', mem_erase.2 ⟨ha0, ha⟩⟩)

def gcd_ne_zero_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (hx0 : x ≠ 0) : S.gcd id ≠ 0 := by
  intro h; exact hx0 ((Finset.gcd_eq_zero_iff.1 h) x hx)

def engine_setup (hG : G) (hP12 : P12) :
    ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → Normal A l → 2 * A.card ≤ l + 2 →
      (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → BF A.card →
      3 * A.card - 7 ≤ (R A).card ∨
        ∃ a₁ a₂, EngineCtx A l a₁ a₂ ∧ 2 * A.card + a₁ ≤ l + 4 ∧
          ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 := by
  classical
  intro A l hk hN hlarge hsec hBF
  obtain ⟨h0, hl, hle, hgcd⟩ := hN
  set k := A.card with hk'
  obtain ⟨a₁, a₂, h12⟩ := exists_A12 h0 (by omega)
  have h12' := h12
  obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩ := h12
  have hP := hP12 hG A l a₁ a₂ (by omega) ⟨h0, hl, hle, hgcd⟩ h12'
  by_cases hi : l + 4 < 2 * k + a₁
  · exact Or.inl (hP.1 hlarge hi)
  have hSa : ∀ x ∈ A.erase 0, a₁ ≤ x :=
    fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hl0 : l ≠ 0 := by omega
  have hgB0 : ((A.erase 0).image (· - a₁)).gcd id ≠ 0 :=
    gcd_ne_zero_of_mem (mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩)
      (by have := hle a₂ ha2; omega)
  have hgP0 : (A.erase l).gcd id ≠ 0 :=
    gcd_ne_zero_of_mem (mem_erase.2 ⟨by have := hle a₂ ha2; omega, ha1⟩) (by omega)
  by_cases hgB : ((A.erase 0).image (· - a₁)).gcd id = 1
  swap
  · exact Or.inl (by have := hP.2 (Or.inl (by omega)); omega)
  by_cases hgP : (A.erase l).gcd id = 1
  swap
  · exact Or.inl (by have := hP.2 (Or.inr (by omega)); omega)
  obtain ⟨s, hs, hsl, hs4⟩ := hsec
  set P := A.erase l with hPdef
  have hPcard : P.card = k - 1 := card_erase_of_mem hl
  have hsl' : s < l := lt_of_le_of_ne (hle s hs) hsl
  obtain ⟨m, hmP, hmmax⟩ : ∃ m ∈ P, ∀ z ∈ P, z ≤ m :=
    ⟨_, max'_mem P ⟨s, mem_erase.2 ⟨hsl, hs⟩⟩, fun z hz => le_max' P z hz⟩
  have hsm := hmmax s (mem_erase.2 ⟨hsl, hs⟩)
  have hml : m < l := lt_of_le_of_ne (hle m (mem_of_mem_erase hmP)) (ne_of_mem_erase hmP)
  have hBFP := hBF P m (by omega) (by omega) (by omega)
    ⟨mem_erase.2 ⟨hl0.symm, h0⟩, hmP, hmmax, hgP⟩ (by omega)
  rw [hPcard] at hBFP
  obtain ⟨m₂, hm2P, hm2max⟩ : ∃ m₂ ∈ P.erase m, ∀ z ∈ P.erase m, z ≤ m₂ :=
    ⟨_, max'_mem _ (card_pos.1 (by rw [card_erase_of_mem hmP]; omega)),
      fun z hz => le_max' _ z hz⟩
  have hm21 : m₂ < m := lt_of_le_of_ne (hmmax m₂ (mem_of_mem_erase hm2P)) (ne_of_mem_erase hm2P)
  have hRPmax : ∀ v ∈ R P, v ≤ m + m₂ := by
    intro v hv
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_R.1 hv
    have := hmmax u hu; have := hmmax w hw
    by_cases hum : u = m
    · have := hm2max w (mem_erase.2 ⟨by omega, hw⟩); omega
    · have := hm2max u (mem_erase.2 ⟨hum, hu⟩); omega
  have hm2A : m₂ ∈ A := mem_of_mem_erase (mem_of_mem_erase hm2P)
  have hmA : m ∈ A := mem_of_mem_erase hmP
  have hHMax : HMax A l ∨ 3 * k - 7 ≤ (R A).card := by
    by_cases hall : HMax A l
    · exact Or.inl hall
    · right
      unfold HMax at hall
      push Not at hall
      obtain ⟨u, hu, h3, hnot⟩ := hall
      have hum : u < m₂ := by
        by_contra h
        have hsub : A.filter (u < ·) ⊆ {m, l} := by
          intro z hz
          simp only [mem_filter] at hz
          simp only [mem_insert, mem_singleton]
          by_cases hzl : z = l
          · exact Or.inr hzl
          · have := hmmax z (mem_erase.2 ⟨hzl, hz.1⟩)
            by_cases hzm : z = m
            · exact Or.inl hzm
            · have := hm2max z (mem_erase.2 ⟨hzm, mem_erase.2 ⟨hzl, hz.1⟩⟩); omega
        have := card_le_card hsub
        have := card_le_two (a := m) (b := l); omega
      have hsub : R P ∪ {l + u, l + m₂, l + m} ⊆ R A := by
        intro v hv
        rcases mem_union.1 hv with h | h
        · exact R_mono (erase_subset l A) h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact mem_R.2 ⟨l, hl, u, hu, by omega, rfl⟩
          · exact mem_R.2 ⟨l, hl, m₂, hm2A, by omega, rfl⟩
          · exact mem_R.2 ⟨l, hl, m, hmA, by omega, rfl⟩
      have hdisj : Disjoint (R P) {l + u, l + m₂, l + m} := by
        rw [disjoint_right]
        intro v hv hvP
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hnot hvP
        · have := hRPmax _ hvP; omega
        · have := hRPmax _ hvP; omega
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
        card_pair (by omega)] at this
      omega
  rcases hHMax with hHMax | hdone
  swap
  · exact Or.inl hdone
  set B := (A.erase 0).image (· - a₁) with hB
  have hBcard : B.card = k - 1 := by
    rw [hB, card_image_of_injOn (fun x hx y hy h => by
      have := hSa x hx; have := hSa y hy; omega), card_erase_of_mem h0]
  have hRB : (R B).card = (R (A.erase 0)).card := card_R_sub_const _ a₁ hSa
  have hla1 : a₁ ≤ l := hle a₁ ha1
  have hBF2 := hBF B (l - a₁) (by omega) (by omega) (by omega)
    ⟨mem_image.2 ⟨a₁, mem_erase.2 ⟨by omega, ha1⟩, by simp⟩,
     mem_image.2 ⟨l, mem_erase.2 ⟨hl0, hl⟩, rfl⟩,
     fun b hb => by obtain ⟨z, hz, rfl⟩ := mem_image.1 hb; have := hle z (mem_of_mem_erase hz); omega,
     hgB⟩ (by omega)
  rw [hBcard, hRB] at hBF2
  by_cases hgen : GenI A a₁ a₂
  · exact Or.inr ⟨a₁, a₂, ⟨hk, ⟨h0, hl, hle, hgcd⟩, hlarge, ⟨s, hs, hsl, hs4⟩, h12', hgen, hHMax⟩,
      by omega, hgB, hgP⟩
  · left
    unfold GenI at hgen
    push Not at hgen
    obtain ⟨u, hu, hu0, hu1, hu2, hnot⟩ := hgen
    have hlow : ∀ v ∈ R (A.erase 0), a₁ + a₂ ≤ v := by
      intro v hv
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_R.1 hv
      have hx0 := ne_of_mem_erase hx; have hy0 := ne_of_mem_erase hy
      have h1x := hmin1 x (mem_of_mem_erase hx) hx0; have h1y := hmin1 y (mem_of_mem_erase hy) hy0
      by_cases hxa : x = a₁
      · have := hmin2 y (mem_of_mem_erase hy) hy0 (by omega); omega
      · have := hmin2 x (mem_of_mem_erase hx) hx0 hxa; omega
    have hsub : R (A.erase 0) ∪ {a₁, a₂, u} ⊆ R A := by
      intro v hv
      rcases mem_union.1 hv with h | h
      · exact R_mono (erase_subset 0 A) h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h <;> rw [h]
        · exact mem_R.2 ⟨0, h0, a₁, ha1, by omega, by omega⟩
        · exact mem_R.2 ⟨0, h0, a₂, ha2, by omega, by omega⟩
        · exact mem_R.2 ⟨0, h0, u, hu, by omega, by omega⟩
    have hdisj : Disjoint (R (A.erase 0)) {a₁, a₂, u} := by
      rw [disjoint_right]
      intro v hv hvR
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with h | h | h <;> rw [h] at hvR
      · have := hlow _ hvR; omega
      · have := hlow _ hvR; omega
      · exact hnot hvR
    have hu2' := hmin2 u hu hu0 hu1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem (by simp; omega),
      card_pair (by omega)] at this
    omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471

def atRank3_le {A : Finset ℕ} {z : ℕ} (hz : z ∈ A) (h3 : 3 ≤ (A.filter (· < z)).card) :
    atRank A 3 ≤ z := by
  have hz' := rank_eq_of_count hz rfl
  rcases (show 3 = (A.filter (· < z)).card ∨ 3 < (A.filter (· < z)).card by omega) with h | h
  · rw [h, hz']
  · have hlt : (A.filter (· < z)).card < A.card :=
      card_lt_card (filter_ssubset.2 ⟨z, hz, lt_irrefl z⟩)
    have := atRank_strict (A := A) hlt h
    rw [hz'] at this; exact this.le

def case_setup (hG : G) (hP12 : P12) {A : Finset ℕ} {l : ℕ} (hk : 10 ≤ A.card) (hN : Normal A l)
    (hlarge : 2 * A.card ≤ l + 2) (hsec : ∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) (hBF : BF A.card) :
    3 * A.card - 7 ≤ (R A).card ∨
      ∃ a₁ a₂, EngineCtx A l a₁ a₂ ∧ 2 * A.card + a₁ ≤ l + 4 ∧
        ((A.erase 0).image (· - a₁)).gcd id = 1 ∧ (A.erase l).gcd id = 1 :=
  engine_setup hG hP12 A l hk hN hlarge hsec hBF

def case_ctx6 (hG : G) (hP12 : P12) {A : Finset ℕ} {l : ℕ} (hk : 10 ≤ A.card) (hN : Normal A l)
    (hlarge : 2 * A.card ≤ l + 2) (hsec : ∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) (hBF : BF A.card)
    (np1 : ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a))
    (nq2 : ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y)) :
    3 * A.card - 7 ≤ (R A).card ∨ ∃ a₁ a₂, Ctx6 A l a₁ a₂ (atRank A 3) (atRank A 4) := by
  rcases case_setup hG hP12 hk hN hlarge hsec hBF with hdone | ⟨a₁, a₂, hctx, hlow, hgB, hgP⟩
  · exact Or.inl hdone
  right
  obtain ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩ := hctx.2.2.2.2.1
  push Not at np1 nq2
  obtain ⟨a, ha, b, hb, ha0, hbl, hab⟩ := np1
  obtain ⟨x, hx, y, hy, hx0, hxy, hyl⟩ := nq2
  have h1a := hmin1 a ha ha0
  have hy2 : a₂ ≤ y := hmin2 y hy (by omega) (fun h => by have := hmin1 x hx (by omega); omega)
  exact ⟨a₁, a₂, hctx, hBF, atRank_mem (by omega), atRank_rank (by omega), atRank_mem (by omega),
    atRank_rank (by omega), hlow, hgB, hgP, ⟨b, hb, hbl, by omega⟩, by omega⟩

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

set_option maxHeartbeats 6000000 in
def claim3 (hG : G) (hP12 : P12) (hFact : FactA)
    (hBC : BC) (hP16 : P16) (h631 : P6_31) : Claim3 := by
  intro A L a b c d hctx hnf hdiam
  obtain ⟨H,hBF,hc,hrc,hd,hrd,hLa,hBgcd,_,hMa,_⟩ := hctx
  have Hcopy := H
  obtain ⟨hk,hN,_,_,ha,hGen,hMax⟩ := Hcopy
  obtain ⟨_,hReq,hde,_,_,hshift⟩ := hnf
  obtain ⟨hce,_,hpre⟩ := claim2_first_values hN.1 ha hGen hc hrc hd hrd
  have ha0 := ha.1
  have hab := ha.2.1
  have haA := ha.2.2.1
  have hbA := ha.2.2.2.1
  by_cases hsmall : a=1 ∧ b<4
  · exact factA_small_head hFact hP12 hG H hBF hsmall.1 hsmall.2
  have hsmall' : 2≤a ∨ a=1 ∧ 4≤b := by omega
  have hg := claim2_gcd hN.2.2.2 hGen
  have excl (m : ℕ) (hm : m=2 ∨ m=3) : b≠m*a := by
    intro he
    have hdvd : a∣1 := hg ▸ Nat.dvd_gcd (dvd_refl a) (he ▸ dvd_mul_left a m)
    have h1 := Nat.dvd_one.mp hdvd
    rcases hm with h | h <;> simp_all
  have hb₂ := excl 2 (Or.inl rfl)
  have hb₃ := excl 3 (Or.inr rfl)
  have harbc := A12_eq_atRank (by omega) hN.1 ha
  have harc := rank_eq_of_count hc hrc
  have hard := rank_eq_of_count hd hrd
  let e := atRank A 5
  have heA : e∈A := atRank_mem (by omega)
  have her : (A.filter (·<e)).card=5 := atRank_rank (by omega)
  have hde' : d<e := by rw [←hard]; exact atRank_strict (by omega) (by decide)
  have hpre5 := below_five_eq hd heA hrd her hpre
  let B := P10Tail A a
  let C := P10Tail A b
  let D := P10Tail A c
  have h4 : b<c := by omega
  have hBa : B=(A.erase 0).image (·-a) := (claim2_split_tails ha).1
  have hCase : C=(((A.erase 0).erase a).image (·-b)) := by
    unfold C P10Tail
    congr 1
    ext x
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨hx,hxb⟩
      exact ⟨by omega,by omega,hx⟩
    · rintro ⟨hxa,hx0,hx⟩
      exact ⟨hx,ha.2.2.2.2.2 x hx hx0 hxa⟩
  rw [←hCase] at hReq
  have hth : e≠b+3*a := by
    intro he
    obtain ⟨u,hu,v,hv,hau,huv,hve,hsum⟩ := hshift e heA (by omega)
    have huP : u∈A.filter (·<e) := mem_filter.mpr ⟨hu,by omega⟩
    have hvP : v∈A.filter (·<e) := mem_filter.mpr ⟨hv,hve⟩
    rw [hpre5] at huP hvP
    simp only [mem_insert,mem_singleton] at huP hvP
    clear * - ha0 hab hb₂ hb₃ hce hde he hau huv hsum huP hvP
    omega
  have hC0 : 0∈C := p10_tail_mem.mpr (by simpa using hbA)
  have hCx : a∈C := p10_tail_mem.mpr (by rw [←hce]; exact hc)
  have hCy : 2*a∈C := p10_tail_mem.mpr (by rw [show 2*a+b=d by omega]; exact hd)
  have hCz : e-b∈C := p10_tail_mem.mpr (by rwa [show e-b+b=e by omega])
  have hCb (x : ℕ) : x∈C ↔ x+b∈A := p10_tail_mem
  have hCnew (x : ℕ) (hx : x≤e-b) (hx3 : x≠3*a) : x∉R (C.erase 0) := by
    intro h
    obtain ⟨u,hu,v,hv,hne,hs⟩ := mem_R.mp h
    obtain ⟨hu0,hu⟩ := mem_erase.mp hu
    obtain ⟨hv0,hv⟩ := mem_erase.mp hv
    have huP : u+b∈A.filter (·<e) := mem_filter.mpr ⟨(hCb _).mp hu,by omega⟩
    have hvP : v+b∈A.filter (·<e) := mem_filter.mpr ⟨(hCb _).mp hv,by omega⟩
    rw [hpre5] at huP hvP
    simp only [mem_insert,mem_singleton] at huP hvP
    clear * - ha0 hab hce hde hx3 hne hs hu0 hv0 huP hvP
    omega
  have hCcount : (C.filter (·<e-b)).card=3 := by
    change (((A.filter (b≤·)).image (·-b)).filter (·<e-b)).card=3
    rw [suffix_shift_count]
    have heq : A.filter (fun x => b≤x ∧ x-b<e-b) = (A.filter (·<e)).filter (b≤·) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1,by omega⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,by omega⟩⟩
    rw [heq,hpre5]
    simp only [filter_insert,filter_singleton]
    simp [show ¬b≤0 by omega, show ¬b≤a by omega,show b≤c by omega,show b≤d by omega,
      show b≠c by omega,show b≠d by omega,show c≠d by omega]
  have hCD : C.erase 0=D.image (·+(c-b)) := by
    ext x
    simp only [mem_erase,mem_image]
    constructor
    · rintro ⟨hx,hxC⟩
      have hxA := (hCb _).mp hxC
      have hx' : c≤x+b := by
        by_contra! h
        have hm : x+b∈A.filter (·<d) := mem_filter.mpr ⟨hxA,by omega⟩
        rw [hpre] at hm
        simp only [mem_insert,mem_singleton] at hm
        omega
      exact ⟨x+b-c,by rwa [p10_tail_mem,show x+b-c+c=x+b by omega],by omega⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨by omega,(hCb _).mpr ?_⟩
      rw [show y+(c-b)+b=y+c by omega]
      exact p10_tail_mem.mp hy
  have hCD_R : (R (C.erase 0)).card=(R D).card := by
    rw [hCD,R_add_const,card_image_of_injective _ (fun x y h => by omega)]
  have hDcard : D.card=A.card-3 := by
    rw [p10_tail_card,←harc,card_rank_suffix (by omega)]
  have hDN : Normal D (L-c) := by
    apply suffix_normal_of_HMax hN hMax hc
    rw [←harc,card_rank_suffix (by omega)]
    omega
  have hcL := hN.2.2.1 c hc
  have hD : 3*D.card-7≤(R D).card := by
    by_cases h7 : D.card=7
    · rcases hBC D (L-c) (by omega) (by omega) hDN (by omega) with h | ⟨_,p,q,hp,hpq,hpqg,hset⟩
      · exact h
      have hh := claim3_seven_shape hN ha hc hd hrc hrd hpre hce hde hp hpq hset
      have hqn : q≠2*a := by
        intro he
        have hgEq := hpqg.gcd_eq_one
        rw [hh.1,he] at hgEq
        have hhg : a∣1 := hgEq ▸ Nat.dvd_gcd (dvd_refl a) (dvd_mul_left a 2)
        have ha1 := Nat.dvd_one.mp hhg
        have hLmem := hDN.2.1
        rw [hset] at hLmem
        simp only [mem_insert,mem_singleton] at hLmem
        omega
      exact (claim3_seven_impossible ha0 hab (by omega) hqn hb₂ hb₃ hh.2 hGen hshift).elim
    · exact hBF D (L-c) (by omega) (by omega) h7 hDN (by omega)
  have hGenC : Gen5 C := tail_generation_of_three_fresh hC0 (by omega)
    ⟨hCx,hCy,hCz⟩ ⟨hCnew a (by omega) (by omega),hCnew (2*a) (by omega) (by omega),
      hCnew (e-b) le_rfl (by omega)⟩ (by omega) hCcount
  have hGenA : Gen5 A := by
    intro x hx hxr
    apply hGen x hx
    · intro he; subst x; simp at hxr
    · intro he
      rw [he,harbc.1,atRank_rank (by omega : 1<A.card)] at hxr
      omega
    · intro he
      rw [he,harbc.2,atRank_rank (by omega : 2<A.card)] at hxr
      omega
  have hGenB : Gen5 B := tail_gen_of_shift haA hshift (by rw [harbc.1,atRank_rank (by omega)])
  let f := atRank A 6
  have hfA : f∈A := atRank_mem (by omega)
  have hfr : (A.filter (·<f)).card=6 := atRank_rank (by omega)
  rcases h631 A L a b c d f (by omega) hN ha hc hrc hd hrd hfA hfr hsmall' hce hde hGenA
      (hBa ▸ hGenB) (hCase ▸ hGenC) with ⟨_,hhead⟩ | ⟨_,h⟩
  · have hhead' : A.filter (·≤f)={0,2,3,5,7,8,9} := by
      ext x
      rw [show ({0,2,3,5,7,8,9} : Finset ℕ)=insert 0 ({2,3,5,7,8,9} : Finset ℕ) by decide,
        mem_insert,←hhead,mem_filter,mem_filter]
      constructor
      · rintro ⟨hx,hxf⟩
        by_cases h0 : x=0
        · exact Or.inl h0
        · exact Or.inr ⟨hx,ha.2.2.2.2.1 _ hx h0,hxf⟩
      · rintro (rfl | ⟨hx,_,hxf⟩)
        · exact ⟨hN.1,Nat.zero_le _⟩
        · exact ⟨hx,hxf⟩
    have hf9 : f=9 := by
      have hf' : f∈({0,2,3,5,7,8,9} : Finset ℕ) := hhead' ▸ mem_filter.mpr ⟨hfA,le_rfl⟩
      have h9 : 9∈A.filter (·≤f) := hhead'.symm ▸ (by decide : 9∈({0,2,3,5,7,8,9} : Finset ℕ))
      have := (mem_filter.mp h9).2
      simp only [mem_insert,mem_singleton] at hf'
      omega
    have ha2 : a=2 := by
      have h2 : 2∈A.filter (·≤f) := hhead'.symm ▸ (by decide : 2∈({0,2,3,5,7,8,9} : Finset ℕ))
      have ha' : a∈A.filter (·≤f) := mem_filter.mpr ⟨haA,by
        rw [harbc.1]; exact atRank_le_of_le (by omega) (by decide)⟩
      rw [hhead'] at ha'
      simp only [mem_insert,mem_singleton] at ha'
      have := ha.2.2.2.2.1 2 (mem_filter.mp h2).1 (by decide)
      omega
    have hBhead : B.filter (·≤7)={0,1,3,5,6,7} := by
      ext x
      simp only [mem_filter,show x∈B ↔ x+a∈A from p10_tail_mem]
      rw [ha2]
      have Hx : x+2∈A ∧ x≤7 ↔ x+2∈A.filter (·≤f) := by
        rw [hf9,mem_filter]
        exact ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,by omega⟩⟩
      rw [Hx,hhead']
      simp only [mem_insert,mem_singleton]
      omega
    have hBfilter : A.filter (a≤·)=A.erase 0 := by
      ext x
      simp only [mem_erase,mem_filter]
      exact ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,ha.2.2.2.2.1 _ h.2 h.1⟩⟩
    have hBc : B.card+1=A.card := by rw [p10_tail_card,hBfilter,card_erase_of_mem hN.1]; omega
    have hBN : Normal B (L-a) := by
      apply suffix_normal_of_HMax hN hMax haA
      rw [hBfilter,card_erase_of_mem hN.1]
      omega
    have haL := hN.2.2.1 a haA
    have hBH : HMax B (L-a) := suffix_shift_HMax hN hMax haL
    have hBefore : 2*A.card-6≤atRank B (A.card-3) := by
      obtain ⟨x,hx,hxL,hlarge⟩ := hMa
      have hbound := (max_pair_data hN (by omega) (a:=x) ⟨x,hx,hxL,le_rfl⟩).2.2.1
      have hr := suffix_shift_atRank (A:=A) (i:=1) (j:=A.card-2) (by omega) (by omega)
      rw [←harbc.1,show A.card-2-1=A.card-3 by omega] at hr
      change atRank B (A.card-3)=_ at hr
      omega
    have hBDense : ∀ j∈Icc 1 5,atRank B j<2*j := by
      have he1 : 1∈B.filter (·≤7) := hBhead.symm ▸ (by decide : 1∈({0,1,3,5,6,7} : Finset ℕ))
      have he3 : 3∈B.filter (·≤7) := hBhead.symm ▸ (by decide : 3∈({0,1,3,5,6,7} : Finset ℕ))
      have he5 : 5∈B.filter (·≤7) := hBhead.symm ▸ (by decide : 5∈({0,1,3,5,6,7} : Finset ℕ))
      have he6 : 6∈B.filter (·≤7) := hBhead.symm ▸ (by decide : 6∈({0,1,3,5,6,7} : Finset ℕ))
      have he7 : 7∈B.filter (·≤7) := hBhead.symm ▸ (by decide : 7∈({0,1,3,5,6,7} : Finset ℕ))
      have below (x : ℕ) (hx : x≤7) : B.filter (·<x)=(B.filter (·≤7)).filter (·<x) := by
        ext y
        simp only [mem_filter]
        exact ⟨fun h => ⟨⟨h.1,by omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      have h1 := rank_eq_of_count (mem_filter.mp he1).1 (show (B.filter (·<1)).card=1 by rw [below 1 (by decide),hBhead]; decide)
      have h2 := rank_eq_of_count (mem_filter.mp he3).1 (show (B.filter (·<3)).card=2 by rw [below 3 (by decide),hBhead]; decide)
      have h3 := rank_eq_of_count (mem_filter.mp he5).1 (show (B.filter (·<5)).card=3 by rw [below 5 (by decide),hBhead]; decide)
      have h4 := rank_eq_of_count (mem_filter.mp he6).1 (show (B.filter (·<6)).card=4 by rw [below 6 (by decide),hBhead]; decide)
      have h5 := rank_eq_of_count (mem_filter.mp he7).1 (show (B.filter (·<7)).card=5 by rw [below 7 (by decide),hBhead]; decide)
      intro j hj
      obtain ⟨hjl,hjh⟩ := mem_Icc.mp hj
      interval_cases j <;> omega
    have hj := claim3_dense_join hP16 hBN hBH hBc hk hBF (by omega) hBefore hBhead hBDense
    have heR : (R B).card=(R (A.erase 0)).card := by rw [p10_tail_Rcard,hBfilter]
    have hplus := claim2_two_new hN.1 ha
    omega
  · exact h

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def p630_family_count {a b J : ℕ} (ha : 0 < a) (hab : a < b) (hJ : 1 ≤ J) :
    3*J + 2 ≤ (R ({0, a, b} ∪ (Icc 1 J).image (fun j => a + j*b))).card := by
  let A : Finset ℕ := {0, a, b} ∪ (Icc 1 J).image (fun j => a + j*b)
  let U := (Icc 1 (2*J-1)).image (fun j => 2*a+j*b)
  let V := (Icc 1 (J+1)).image (fun j => a+j*b)
  have haA : a ∈ A := by simp [A]
  have hbA : b ∈ A := by simp [A]
  have hzA : 0 ∈ A := by simp [A]
  have hiA (i : ℕ) (hi : i ∈ Icc 1 J) : a+i*b ∈ A :=
    mem_union_right _ (mem_image_of_mem _ hi)
  have addR {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : x+y ∈ R A :=
    mem_R.mpr ⟨x,hx,y,hy,hne,rfl⟩
  have hU : U ⊆ R A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    by_cases h : i ≤ J
    · have hr := addR haA (hiA i (mem_Icc.mpr ⟨h₁,h⟩)) (by nlinarith)
      convert hr using 1 <;> ring
    · have hlt : i-J < J := by omega
      have hr := addR (hiA (i-J) (mem_Icc.mpr ⟨by omega,by omega⟩))
        (hiA J (mem_Icc.mpr ⟨hJ,le_rfl⟩)) (by nlinarith)
      have he : i-J+J=i := by omega
      rw [←he, Nat.add_mul]
      convert hr using 1 <;> ring
  have hV : V ⊆ R A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    by_cases h : i ≤ J
    · simpa using addR hzA (hiA i (mem_Icc.mpr ⟨h₁,h⟩)) (by nlinarith)
    · have he : i=J+1 := by omega
      rw [he]
      convert addR hbA (hiA J (mem_Icc.mpr ⟨hJ,le_rfl⟩)) (by nlinarith) using 1 <;> ring
  have huv : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hu hv
    obtain ⟨i,_,hui⟩ := mem_image.mp hu
    obtain ⟨j,_,hvj⟩ := mem_image.mp hv
    have he := congrArg (· % b) (hui.trans hvj.symm)
    simp only [Nat.add_mul_mod_self_right] at he
    have hh := Nat.mod_eq_of_lt hab
    rw [hh] at he
    by_cases h : 2*a < b
    · rw [Nat.mod_eq_of_lt h] at he
      omega
    · have ht : 2*a=b+(2*a-b) := by omega
      nth_rw 1 [ht] at he
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2*a-b < b)] at he
      omega
  have huv' : Disjoint ({a,b} : Finset ℕ) (U ∪ V) := by
    apply disjoint_left.mpr
    intro z hz h
    simp only [mem_insert,mem_singleton] at hz
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have := (mem_Icc.mp hi).1
      rcases hz with rfl | rfl <;> nlinarith
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      have := (mem_Icc.mp hi).1
      rcases hz with rfl | rfl <;> nlinarith
  have hs : ({a,b} : Finset ℕ) ⊆ R A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using addR hzA haA (by omega)
    · simpa using addR hzA hbA (by omega)
  have hc := card_le_card (union_subset hs (union_subset hU hV))
  rw [card_union_of_disjoint huv',card_union_of_disjoint huv] at hc
  have hu : U.card = 2*J-1 := by
    rw [card_image_of_injective _ (by intro i j hij; nlinarith), Nat.card_Icc]
    omega
  have hv : V.card = J+1 := by
    rw [card_image_of_injective _ (by intro i j hij; nlinarith), Nat.card_Icc]
    omega
  rw [hu,hv] at hc
  simp [ne_of_lt hab] at hc
  change 3*J + 2 ≤ (R A).card
  omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def ne_mul_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (p q : ℕ) : a + p * b ≠ q * b := by
  intro h
  rcases Nat.lt_or_ge p q with hqp | hqp
  · have : (p + 1) * b ≤ q * b := Nat.mul_le_mul_right b hqp
    nlinarith
  · have : q * b ≤ p * b := Nat.mul_le_mul_right b hqp
    omega

def two_ne_mul_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (h2 : 2 * a ≠ b) (p q : ℕ) :
    2 * a + p * b ≠ q * b := by
  intro h
  rcases Nat.lt_or_ge p q with hqp | hqp
  swap
  · have : q * b ≤ p * b := Nat.mul_le_mul_right b hqp
    omega
  · rcases Nat.lt_or_ge q (p + 2) with hq2 | hq2
    · have : q = p + 1 := by omega
      subst this; apply h2; nlinarith
    · have : (p + 2) * b ≤ q * b := Nat.mul_le_mul_right b hq2
      nlinarith

def two_ne_one_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (p q : ℕ) :
    2 * a + p * b ≠ a + q * b := by
  intro h; exact ne_mul_of_lt ha hab p q (by omega)

def card_filter_lt_lt {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hxy : x < y) :
    (A.filter (· < x)).card < (A.filter (· < y)).card := by
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun h => ?_⟩
  · rw [mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hxy⟩
  · have := h (mem_filter.mpr ⟨hx, hxy⟩)
    rw [mem_filter] at this; omega

def p630_struct {A : Finset ℕ} {a₁ a₂ : ℕ} (ha1pos : 0 < a₁) (h12 : a₁ < a₂) (h22 : 2 * a₁ ≠ a₂)
    (ha3 : a₁ + a₂ ∈ A) (ha4 : a₁ + 2 * a₂ ∈ A)
    (hlow : ∀ u ∈ A, u ≠ 0 → u ≠ a₁ → a₂ ≤ u)
    (hgap3 : ∀ u ∈ A, a₂ < u → a₁ + a₂ ≤ u) (hgap4 : ∀ u ∈ A, a₁ + a₂ < u → a₁ + 2 * a₂ ≤ u)
    (hgen : ∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u ≠ a₂ → ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + y = u)
    (htr : ∀ u ∈ A, a₁ + 2 * a₂ < u → ∃ v w, v ∈ A ∧ w ∈ A ∧ a₂ ≤ v ∧ a₂ ≤ w ∧ v ≠ w ∧ v + w = u + a₁) :
    ∀ u, u ∈ A → a₂ < u → ∃ j, 1 ≤ j ∧ u = a₁ + j * a₂ ∧ ∀ i, 1 ≤ i → i ≤ j → a₁ + i * a₂ ∈ A := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro hu hu2
  by_cases h3 : u = a₁ + a₂
  · exact ⟨1, le_rfl, by rw [h3, one_mul], fun i h1 h2 => by rwa [show i = 1 by omega, one_mul]⟩
  by_cases h4 : u = a₁ + 2 * a₂
  · refine ⟨2, by norm_num, h4, fun i h1 h2 => ?_⟩
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rwa [one_mul]
    · exact ha4
  have hu4 : a₁ + 2 * a₂ < u := by
    have := hgap3 u hu hu2; have := hgap4 u hu (by omega); omega
  have form : ∀ z, z ∈ A → z < u → z ≠ 0 →
      z = a₁ ∨ z = a₂ ∨ ∃ i, 1 ≤ i ∧ z = a₁ + i * a₂ ∧ ∀ i', 1 ≤ i' → i' ≤ i → a₁ + i' * a₂ ∈ A := by
    intro z hz hzu hz0
    by_cases hz1 : z = a₁
    · exact Or.inl hz1
    by_cases hz2 : z = a₂
    · exact Or.inr (Or.inl hz2)
    have := hlow z hz hz0 hz1
    exact Or.inr (Or.inr (ih z hzu hz (by omega)))
  obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩ := hgen u hu (by omega) (by omega) (by omega)
  have hG : (∃ i, 1 ≤ i ∧ u = a₁ + (i + 1) * a₂ ∧ ∀ i', 1 ≤ i' → i' ≤ i → a₁ + i' * a₂ ∈ A) ∨
      ∃ m, u = 2 * a₁ + m * a₂ := by
    rcases form x hx (by omega) hx0 with rfl | rfl | ⟨i, hi1, rfl, hcl⟩ <;>
    rcases form y hy (by omega) hy0 with rfl | rfl | ⟨i', hi1', rfl, hcl'⟩
    · exact absurd rfl hxy
    · omega
    · exact Or.inr ⟨i', by omega⟩
    · omega
    · exact absurd rfl hxy
    · exact Or.inl ⟨i', hi1', by rw [add_mul, one_mul]; omega, hcl'⟩
    · exact Or.inr ⟨i, by omega⟩
    · exact Or.inl ⟨i, hi1, by rw [add_mul, one_mul]; omega, hcl⟩
    · exact Or.inr ⟨i + i', by rw [add_mul]; omega⟩
  rcases hG with ⟨i, hi1, hui, hcl⟩ | ⟨m, hm⟩
  · refine ⟨i + 1, by omega, hui, fun i' h1 h2 => ?_⟩
    rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
    · exact hcl i' h1 (by omega)
    · rw [show i' = i + 1 by omega, ← hui]; exact hu
  · exfalso
    obtain ⟨v, w, hv, hw, hv2, hw2, hvw, hvws⟩ := htr u hu hu4
    have form' : ∀ z, z ∈ A → a₂ ≤ z → z + a₂ ≤ u + a₁ →
        z = a₂ ∨ ∃ i, 1 ≤ i ∧ z = a₁ + i * a₂ := by
      intro z hz hz2 hzu
      by_cases hza : z = a₂
      · exact Or.inl hza
      obtain ⟨i, hi, hzi, -⟩ := ih z (by omega) hz (by omega)
      exact Or.inr ⟨i, hi, hzi⟩
    rcases form' v hv hv2 (by omega) with rfl | ⟨i, hi, rfl⟩ <;>
    rcases form' w hw hw2 (by omega) with rfl | ⟨i', hi', rfl⟩
    · exact hvw rfl
    · exact two_ne_mul_of_lt ha1pos h12 h22 m (i' + 1) (by rw [add_mul, one_mul]; omega)
    · exact two_ne_mul_of_lt ha1pos h12 h22 m (i + 1) (by rw [add_mul, one_mul]; omega)
    · exact two_ne_one_of_lt ha1pos h12 m (i + i') (by rw [add_mul]; omega)

def p6_30 : P6_30 := by
  intro A l a₁ a₂ a₃ a₄ hk hN hA12 ha3 hr3 ha4 hr4 hcase hsum hgen
  obtain ⟨h0, hl, hle, hgcd⟩ := hN
  obtain ⟨ha1pos, h12, ha1, ha2, hmin1, hmin2⟩ := hA12
  have hr0 : (A.filter (· < 0)).card = 0 := by simp
  have hr1 : (A.filter (· < a₁)).card = 1 := by
    rw [card_eq_one]; refine ⟨0, ?_⟩; ext x; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxa⟩; by_contra h; have := hmin1 x hx h; omega
    · rintro rfl; exact ⟨h0, ha1pos⟩
  have hr2 : (A.filter (· < a₂)).card = 2 := by
    rw [card_eq_two]; refine ⟨0, a₁, by omega, ?_⟩; ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hxa⟩; by_contra h; push Not at h; have := hmin2 x hx h.1 h.2; omega
    · rintro (rfl | rfl)
      · exact ⟨h0, by omega⟩
      · exact ⟨ha1, h12⟩
  have h23 : a₂ < a₃ := by
    have hne0 : a₃ ≠ 0 := by rintro rfl; omega
    have hne1 : a₃ ≠ a₁ := by rintro rfl; omega
    have hne2 : a₃ ≠ a₂ := by rintro rfl; omega
    have := hmin2 a₃ ha3 hne0 hne1; omega
  have gap3 : ∀ u ∈ A, a₂ < u → a₃ ≤ u := by
    intro u hu hu2; by_contra h
    have := card_filter_lt_lt ha2 hu2; have := card_filter_lt_lt hu (show u < a₃ by omega); omega
  have h34 : a₃ < a₄ := by
    have hne0 : a₄ ≠ 0 := by rintro rfl; omega
    have hne1 : a₄ ≠ a₁ := by rintro rfl; omega
    have hne2 : a₄ ≠ a₂ := by rintro rfl; omega
    have hne3 : a₄ ≠ a₃ := by rintro rfl; omega
    have := hmin2 a₄ ha4 hne0 hne1
    have := gap3 a₄ ha4 (by omega); omega
  have gap4 : ∀ u ∈ A, a₃ < u → a₄ ≤ u := by
    intro u hu hu3; by_contra h
    have := card_filter_lt_lt ha3 hu3; have := card_filter_lt_lt hu (show u < a₄ by omega); omega
  have small : ∀ x ∈ A, x ≠ 0 → x < a₃ → x = a₁ ∨ x = a₂ := by
    intro x hx hx0 hxa
    by_cases h1 : x = a₁
    · exact Or.inl h1
    · right; have := hmin2 x hx hx0 h1
      by_contra h; have := gap3 x hx (by omega); omega
  have h3eq : a₃ = a₁ + a₂ := by
    have hne0 : a₃ ≠ 0 := by omega
    have hne1 : a₃ ≠ a₁ := by omega
    obtain ⟨x, hx, y, hy, hxy, hs⟩ := mem_R.mp (hgen a₃ ha3 hne0 hne1 (by omega))
    rw [mem_erase] at hx hy
    rcases small x hx.2 hx.1 (by omega) with rfl | rfl <;>
      rcases small y hy.2 hy.1 (by omega) with rfl | rfl <;> omega
  have h22 : 2 * a₁ ≠ a₂ := by
    intro h22
    have hdiv : ∀ u, u ∈ A → a₁ ∣ u := by
      intro u
      induction u using Nat.strong_induction_on with
      | _ u ih =>
      intro hu
      by_cases hu0 : u = 0
      · rw [hu0]; exact dvd_zero _
      by_cases hu1 : u = a₁
      · rw [hu1]
      by_cases hu2 : u = a₂
      · rw [hu2, ← h22]; exact Dvd.intro_left 2 rfl
      obtain ⟨x, hx, y, hy, hxy, hs⟩ := mem_R.mp (hgen u hu hu0 hu1 hu2)
      rw [mem_erase] at hx hy
      rw [← hs]
      exact dvd_add (ih x (by omega) hx.2) (ih y (by omega) hy.2)
    have : a₁ ∣ A.gcd id := Finset.dvd_gcd (fun b hb => hdiv b hb)
    rw [hgcd] at this
    have := Nat.dvd_one.mp this
    omega
  set B := (A.erase 0).image (· - a₁) with hB
  set B' := ((A.erase 0).erase a₁).image (· - a₁) with hB'
  have memB' : ∀ b, b ∈ B' ↔ ∃ u ∈ A, u ≠ 0 ∧ u ≠ a₁ ∧ u - a₁ = b := by
    intro b; rw [hB', mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [mem_erase, mem_erase] at hu; exact ⟨u, hu.2.2, hu.2.1, hu.1, rfl⟩
    · rintro ⟨u, hu, h0', h1', rfl⟩; exact ⟨u, by rw [mem_erase, mem_erase]; exact ⟨h1', h0', hu⟩, rfl⟩
  have h0B : 0 ∈ B := by
    rw [hB, mem_image]; exact ⟨a₁, by rw [mem_erase]; exact ⟨by omega, ha1⟩, by simp⟩
  have hB'B : ∀ b, b ∈ B' → b ∈ B := by
    intro b hb; obtain ⟨u, hu, h0', -, rfl⟩ := (memB' b).mp hb
    rw [hB, mem_image]; exact ⟨u, by rw [mem_erase]; exact ⟨h0', hu⟩, rfl⟩
  have hB'shape : ∀ b ∈ B', a₂ - a₁ ≤ b ∧ (b ≤ 2 * a₂ → b = a₂ - a₁ ∨ b = a₂ ∨ b = 2 * a₂) := by
    intro b hb; obtain ⟨u, hu, h0', h1', rfl⟩ := (memB' b).mp hb
    have hu2 := hmin2 u hu h0' h1'
    refine ⟨by omega, fun hb2 => ?_⟩
    by_cases hua : u = a₂
    · left; omega
    have := gap3 u hu (by omega)
    by_cases hub : u = a₃
    · right; left; omega
    have := gap4 u hu (by omega)
    right; right; omega
  have notR' : ∀ t, (t = a₂ - a₁ ∨ t = a₂ ∨ t = 2 * a₂) → t ∉ R B' := by
    intro t ht htR
    obtain ⟨v, hv, w, hw, hvw, hs⟩ := mem_R.mp htR
    obtain ⟨hv1, hv2⟩ := hB'shape v hv
    obtain ⟨hw1, hw2⟩ := hB'shape w hw
    have hv3 := hv2 (by omega); have hw3 := hw2 (by omega)
    rcases hv3 with h | h | h <;> rcases hw3 with h' | h' | h' <;> omega
  have inB' : ∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u - a₁ ∈ B' := fun u hu h0' h1' =>
    (memB' _).mpr ⟨u, hu, h0', h1', rfl⟩
  have inRB : ∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u - a₁ ∈ R B := by
    intro u hu h0' h1'
    have := hmin2 u hu h0' h1'
    exact mem_R.mpr ⟨0, h0B, u - a₁, hB'B _ (inB' u hu h0' h1'), by omega, by omega⟩
  set D := R B \ R B' with hD
  have hsub : ({a₂ - a₁, a₂, 2 * a₂} : Finset ℕ) ⊆ D := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [hD, mem_sdiff]
    refine ⟨?_, notR' t ht⟩
    rcases ht with rfl | rfl | rfl
    · exact inRB a₂ ha2 (by omega) (by omega)
    · have := inRB a₃ ha3 (by omega) (by omega); rwa [h3eq, Nat.add_sub_cancel_left] at this
    · have := inRB a₄ ha4 (by omega) (by omega)
      rwa [show a₄ - a₁ = 2 * a₂ by omega] at this
  by_cases hc : 4 ≤ D.card
  · exact Or.inr hc
  left
  have h3card : ({a₂ - a₁, a₂, 2 * a₂} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hDeq := eq_of_subset_of_card_le hsub (by omega)
  have htr : ∀ u ∈ A, a₁ + 2 * a₂ < u → ∃ v w, v ∈ A ∧ w ∈ A ∧ a₂ ≤ v ∧ a₂ ≤ w ∧ v ≠ w ∧
      v + w = u + a₁ := by
    intro u hu hu4
    have hRB := inRB u hu (by omega) (by omega)
    have hnD : u - a₁ ∉ D := by
      rw [← hDeq]; simp only [mem_insert, mem_singleton]; omega
    have hR' : u - a₁ ∈ R B' := by
      by_contra h; exact hnD (by rw [hD, mem_sdiff]; exact ⟨hRB, h⟩)
    obtain ⟨v', hv', w', hw', hvw', hs⟩ := mem_R.mp hR'
    obtain ⟨v, hv, hv0, hv1, rfl⟩ := (memB' v').mp hv'
    obtain ⟨w, hw, hw0, hw1, rfl⟩ := (memB' w').mp hw'
    have := hmin2 v hv hv0 hv1; have := hmin2 w hw hw0 hw1
    exact ⟨v, w, hv, hw, by omega, by omega, by omega, by omega⟩
  have hgen' : ∀ u ∈ A, u ≠ 0 → u ≠ a₁ → u ≠ a₂ →
      ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + y = u := by
    intro u hu h0' h1' h2'
    obtain ⟨x, hx, y, hy, hxy, hs⟩ := mem_R.mp (hgen u hu h0' h1' h2')
    rw [mem_erase] at hx hy
    exact ⟨x, y, hx.2, hy.2, hx.1, hy.1, hxy, hs⟩
  have hst := p630_struct ha1pos h12 h22 (by rwa [← h3eq]) (by rwa [show a₁ + 2 * a₂ = a₄ by omega])
    (fun u hu h0' h1' => hmin2 u hu h0' h1')
    (fun u hu h => by have := gap3 u hu h; omega)
    (fun u hu h => by have := gap4 u hu (by omega); omega) hgen' htr
  obtain ⟨J, hJ1, hlJ, hall⟩ := hst l hl (by have := hle a₄ ha4; have := gap4 l hl (by have := hle a₄ ha4; omega); omega)
  have hAeq : A = {0, a₁, a₂} ∪ (Finset.Icc 1 J).image (fun j => a₁ + j * a₂) := by
    ext u
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_Icc]
    constructor
    · intro hu
      by_cases hu0 : u = 0
      · exact Or.inl (Or.inl hu0)
      by_cases hu1 : u = a₁
      · exact Or.inl (Or.inr (Or.inl hu1))
      by_cases hu2 : u = a₂
      · exact Or.inl (Or.inr (Or.inr hu2))
      have := hmin2 u hu hu0 hu1
      obtain ⟨j, hj1, rfl, -⟩ := hst u hu (by omega)
      refine Or.inr ⟨j, ⟨hj1, ?_⟩, rfl⟩
      by_contra hjJ
      have := hle _ hu
      have : (J + 1) * a₂ ≤ j * a₂ := Nat.mul_le_mul_right a₂ (by omega)
      rw [add_mul, one_mul] at this; omega
    · rintro ((rfl | rfl | rfl) | ⟨j, ⟨hj1, hjJ⟩, rfl⟩)
      · exact h0
      · exact ha1
      · exact ha2
      · exact hall j hj1 hjJ
  have hcardA : A.card ≤ J + 3 := by
    have h1 := card_union_le ({0, a₁, a₂} : Finset ℕ) ((Finset.Icc 1 J).image (fun j => a₁ + j * a₂))
    have h2 : ({0, a₁, a₂} : Finset ℕ).card ≤ 3 := card_le_three
    have h3 := card_image_le (s := Finset.Icc 1 J) (f := fun j => a₁ + j * a₂)
    rw [Nat.card_Icc] at h3
    rw [← hAeq] at h1; omega
  have hcnt := p630_family_count ha1pos h12 hJ1
  rw [← hAeq] at hcnt
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def p631_pair {A : Finset ℕ} {i j : ℕ} (hi : i < A.card) (hji : j+4 ≤ i)
    (hg : Gen5 (P10Tail A (atRank A j))) :
    let x := atRank A i
    let s := atRank A j
    ∃ u∈A.filter (· < x), ∃ v∈A.filter (· < x), s < u ∧ u < v ∧ x+s=u+v := by
  dsimp only
  have hxy := atRank_le_of_le hi (show j ≤ i by omega)
  have htail : i-j < (P10Tail A (atRank A j)).card := by
    rw [p10_tail_card,card_rank_suffix (by omega)]
    omega
  have hr := atRank_rank (A:=P10Tail A (atRank A j)) htail
  have heRank : atRank (P10Tail A (atRank A j)) (i-j)=atRank A i-atRank A j :=
    suffix_shift_atRank hi (by omega)
  rw [heRank] at hr
  have hm : atRank A i-atRank A j∈P10Tail A (atRank A j) :=
    p10_tail_mem.mpr (by rw [Nat.sub_add_cancel hxy]; exact atRank_mem hi)
  obtain ⟨u,hu,v,hv,hne,he⟩ := mem_R.mp (hg _ hm (by omega))
  obtain ⟨hu0,hu⟩ := mem_erase.mp hu
  obtain ⟨hv0,hv⟩ := mem_erase.mp hv
  have huA := p10_tail_mem.mp hu
  have hvA := p10_tail_mem.mp hv
  by_cases h : u < v
  · exact ⟨_,mem_filter.mpr ⟨huA,by omega⟩,_,mem_filter.mpr ⟨hvA,by omega⟩,by omega,by omega,by omega⟩
  · exact ⟨_,mem_filter.mpr ⟨hvA,by omega⟩,_,mem_filter.mpr ⟨huA,by omega⟩,by omega,by omega,by omega⟩

def p631_append_prefix {A : Finset ℕ} {i : ℕ} (hi : i+1 < A.card) :
    A.filter (· < atRank A (i+1))=insert (atRank A i) (A.filter (· < atRank A i)) := by
  have hl := atRank_strict (A:=A) hi (show i < i+1 by omega)
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl | hy
    · exact mem_filter.mpr ⟨atRank_mem (by omega),hl⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans hl⟩
  · rw [card_insert_of_notMem (by simp),atRank_rank (by omega : i < A.card),atRank_rank hi]

def p631_gen_erase {A : Finset ℕ} (hA : Gen5 A) : Gen5 (P10Tail A 0) := by
  have he : P10Tail A 0=A := by simp [P10Tail]
  rwa [he]

def p631_tail_two {A : Finset ℕ} {a b : ℕ} (h : A12 A a b) :
    P10Tail A b=((A.erase 0).erase a).image (·-b) := by
  unfold P10Tail
  congr 1
  ext x
  simp only [mem_filter,mem_erase]
  constructor
  · intro hx
    have ha := h.1
    have hab := h.2.1
    exact ⟨by omega,by omega,hx.1⟩
  · rintro ⟨ha,hz,hx⟩
    exact ⟨hx,h.2.2.2.2.2 x hx hz ha⟩

def p631_rank_generation {A : Finset ℕ} {i s : ℕ} (hi : i < A.card)
    (hs : s+4 ≤ i) (h : Gen5 (P10Tail A (atRank A s))) :
    ∃ u∈A.filter (· < atRank A i), ∃ v∈A.filter (· < atRank A i),
      atRank A s < u ∧ u < v ∧ atRank A i+atRank A s=u+v :=
  p631_pair hi hs h

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def p631Gen (P : Finset ℕ) (x s : ℕ) : Prop :=
  ∃ u∈P, ∃ v∈P, s < u ∧ u < v ∧ x+s=u+v

def p631_fifth {a b e : ℕ} (ha : 0 < a) (hab : a < b) (hb₃ : b≠3*a)
    (he : 2*a+b < e)
    (hA : p631Gen {0,a,b,a+b,2*a+b} e 0)
    (hB : p631Gen {0,a,b,a+b,2*a+b} e a) :
    e=a+2*b ∨ e=2*a+2*b := by
  obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩ := hA
  obtain ⟨s,hs,t,ht,hs0,hst,hST⟩ := hB
  simp only [mem_insert,mem_singleton] at hu hv hs ht
  have h₁ : e=3*a+b ∨ e=a+2*b ∨ e=2*a+2*b ∨ e=3*a+2*b := by
    clear hs ht hs0 hst hST
    omega
  have h₂ : e=2*b ∨ e=a+2*b ∨ e=2*a+2*b := by
    clear hu hv hu0 huv hUV
    omega
  clear hu hv hu0 huv hUV hs ht hs0 hst hST
  omega

set_option maxHeartbeats 3000000 in
def p631_sixth {a b e f : ℕ} (ha : 0 < a) (hab : a < b)
    (hb₂ : b≠2*a) (hb₃ : b≠3*a) (hde : 2*a+b < e) (he : e < f)
    (hprev : e=a+2*b ∨ e=2*a+2*b)
    (hB : p631Gen {0,a,b,a+b,2*a+b,e} f a)
    (hC : p631Gen {0,a,b,a+b,2*a+b,e} f b) :
    e=a+2*b ∧ (f=3*a+b ∧ 2*b=3*a ∨ f=2*a+2*b) := by
  obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩ := hB
  obtain ⟨s,hs,t,ht,hs0,hst,hST⟩ := hC
  simp only [mem_insert,mem_singleton] at hu hv hs ht
  have h₁ : f=2*b ∨ f=a+2*b ∨ f=2*a+2*b ∨
      f+a=b+e ∨ f=b+e ∨ f=a+b+e := by
    clear hs ht hs0 hst hST hprev
    omega
  have h₂ : f=3*a+b ∨ f=a+e ∨ f=2*a+e := by
    clear hu hv hu0 huv hUV hprev
    omega
  clear hu hv hu0 huv hUV hs ht hs0 hst hST
  rcases hprev with heq | heq <;> rcases h₂ with h | h | h <;> omega

set_option maxHeartbeats 2500000 in
def p631_seventh {a b x : ℕ} (ha : 0 < a) (hab : a < b)
    (hb₂ : b≠2*a) (hb₃ : b≠3*a) (hx : 2*a+2*b < x)
    (hA : p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x 0)
    (hB : p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x a)
    (hC : p631Gen {0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} x b) :
    x=3*(a+b) := by
  obtain ⟨u,hu,v,hv,hu0,huv,hUV⟩ := hA
  obtain ⟨w,hw,z,hz,hw0,hwz,hWZ⟩ := hB
  obtain ⟨s,hs,t,ht,hs0,hst,hST⟩ := hC
  simp only [mem_insert,mem_singleton] at hu hv hw hz hs ht
  have h₁ : x=3*a+2*b ∨ x=a+3*b ∨ x=2*a+3*b ∨ x=3*a+3*b ∨
      x=4*a+3*b ∨ x=3*a+4*b := by
    clear hw hz hw0 hwz hWZ hs ht hs0 hst hST
    omega
  clear hu hv hu0 huv hUV
  have h₂ : x=3*b ∨ x=a+3*b ∨ x=2*a+3*b ∨ x=3*a+3*b ∨ x=2*a+4*b := by
    clear hs ht hs0 hst hST h₁
    omega
  clear hw hz hw0 hwz hWZ
  have h₃ : x=2*a+2*b ∨ x=3*a+b ∨ x=3*a+2*b ∨ x=4*a+2*b ∨ x=3*a+3*b := by
    clear h₁ h₂
    omega
  clear hs ht hs0 hst hST
  rcases h₃ with h | h | h | h | h <;> omega

def p631_ratio {a b : ℕ} (hg : a.gcd b=1) (h : 2*b=3*a) : a=2 ∧ b=3 := by
  let t := a/2
  have ha' : a=2*t := by dsimp [t]; omega
  have hb' : b=3*t := by dsimp [t]; omega
  have hd : t∣a.gcd b := Nat.dvd_gcd
    (ha'.symm ▸ dvd_mul_left t 2) (hb'.symm ▸ dvd_mul_left t 3)
  rw [hg] at hd
  have h1 := Nat.dvd_one.mp hd
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def p631Family (a b J : ℕ) : Finset ℕ :=
  {a,b,(a+b)+a,(a+b)+b} ∪ (Icc 0 J).image ((a+b)*·)

def mem_p631Family {a b J x : ℕ} :
    x∈p631Family a b J ↔
      x=a ∨ x=b ∨ x=(a+b)+a ∨ x=(a+b)+b ∨ ∃ j ≤ J,x=(a+b)*j := by
  simp only [p631Family,mem_union,mem_insert,mem_singleton,mem_image,mem_Icc,
    Nat.zero_le,true_and,eq_comm]
  tauto

def p631Family_residue {a b J x : ℕ} (ha : 0 < a) (hb : a < b)
    (hx : x∈p631Family a b J) :
    x%(a+b)=0 ∨ x%(a+b)=a ∨ x%(a+b)=b := by
  rcases mem_p631Family.mp hx with rfl | rfl | rfl | rfl | ⟨j,_,rfl⟩
  · exact Or.inr (Or.inl (Nat.mod_eq_of_lt (by omega)))
  · exact Or.inr (Or.inr (Nat.mod_eq_of_lt (by omega)))
  · exact Or.inr (Or.inl (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]))
  · exact Or.inr (Or.inr (by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]))
  · exact Or.inl (Nat.mul_mod_right _ _)

def p631Family_pos_residue {a b J x : ℕ} (ha : 0 < a) (hb : a < b)
    (hx : x∈p631Family a b J) :
    (x%(a+b)=0 → ∃ j ≤ J,x=(a+b)*j) ∧
      (x%(a+b)=a → x=a ∨ x=(a+b)+a) ∧
      (x%(a+b)=b → x=b ∨ x=(a+b)+b) := by
  rcases mem_p631Family.mp hx with h | h | h | h | ⟨j,hj,h⟩
  · subst x
    rw [Nat.mod_eq_of_lt (by omega : a < a+b)]
    simp [show a≠0 by omega,show a≠b by omega]
  · subst x
    rw [Nat.mod_eq_of_lt (by omega : b < a+b)]
    simp [show b≠0 by omega,show b≠a by omega]
  · subst x
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : a < a+b)]
    simp [show a≠0 by omega,show a≠b by omega]
  · subst x
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : b < a+b)]
    simp [show b≠0 by omega,show b≠a by omega]
  · subst x
    rw [Nat.mul_mod_right]
    exact ⟨fun _ => ⟨j,hj,rfl⟩, by omega,by omega⟩

private def p631_norm_residues (a b : ℕ) (ha : 0 < a) (hb : a < b) :
    (2*a)%(a+b)=2*a ∧ (2*b)%(a+b)=b-a := by
  rw [Nat.mod_eq_of_lt (by omega : 2*a < a+b)]
  have h : 2*b=(a+b)+(b-a) := by omega
  rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : b-a < a+b)]
  simp

set_option maxHeartbeats 2000000 in
def p631_next_multiple {a b J x u v s t p q : ℕ}
    (ha : 0 < a) (hab : a < b) (hb₂ : b≠2*a) (hb₃ : b≠3*a)
    (hJ : 3 ≤ J) (hx : (a+b)*J < x)
    (hu : u∈p631Family a b J) (hv : v∈p631Family a b J) (huv : 0 < u ∧ u < v)
    (hs : s∈p631Family a b J) (ht : t∈p631Family a b J) (hst : a < s ∧ s < t)
    (hp : p∈p631Family a b J) (hq : q∈p631Family a b J) (hpq : b < p ∧ p < q)
    (he : x=u+v) (hea : x+a=s+t) (heb : x+b=p+q) :
    x=(a+b)*(J+1) := by
  have hb2a : b-a≠a := by omega
  have hb3a : b-a≠2*a := by omega
  have hdb : b-a≠b := by omega
  have hd0 : b-a≠0 := by omega
  have ha0 : a≠0 := by omega
  have habn : a≠b := by omega
  have ha2a : 2*a≠a := by omega
  have ha2z : 2*a≠0 := by omega
  let m := a+b
  have hmaeq : m=a+b := rfl
  have hm : 0 < m := by dsimp [m]; omega
  have hthree : 3*m ≤ m*J := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left m hJ
  have hn := p631_norm_residues a b ha hab
  have hma : a%m=a := Nat.mod_eq_of_lt (by dsimp [m]; omega)
  have hmb : b%m=b := Nat.mod_eq_of_lt (by dsimp [m]; omega)
  have huu := p631Family_pos_residue ha hab hu
  have hvv := p631Family_pos_residue ha hab hv
  have hss := p631Family_pos_residue ha hab hs
  have htt := p631Family_pos_residue ha hab ht
  have hpp := p631Family_pos_residue ha hab hp
  have hqq := p631Family_pos_residue ha hab hq
  change _ % m = _ ∧ _ % m = _ at hn
  have hmod2a : (a+a)%m=2*a := by rw [show a+a=2*a by omega]; exact hn.1
  have hmod2b : (b+b)%m=b-a := by rw [show b+b=2*b by omega]; exact hn.2
  have hmab : (a+b)%m=0 := Nat.mod_self m
  have hmba : (b+a)%m=0 := by rw [Nat.add_comm]; exact hmab
  change m*J < x at hx
  have hr : x%m=0 ∨ x%m=a ∨ x%m=b := by
    have heR : x%m=(u%m+v%m)%m := by rw [he, ← Nat.add_mod]
    rcases p631Family_residue ha hab hu with hU | hU | hU <;>
      rcases p631Family_residue ha hab hv with hV | hV | hV
    all_goals change _ % m = _ at hU hV
    all_goals rw [hU,hV] at heR
    all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at heR
    · exact Or.inl heR
    · exact Or.inr (Or.inl heR)
    · exact Or.inr (Or.inr heR)
    · exact Or.inr (Or.inl heR)
    · exfalso
      have huA := huu.2.1 hU
      have hvA := hvv.2.1 hV
      change u=a ∨ u=m+a at huA
      change v=a ∨ v=m+a at hvA
      have hm' : m=a+b := rfl
      omega
    · exact Or.inl heR
    · exact Or.inr (Or.inr heR)
    · exact Or.inl heR
    · exfalso
      have huB := huu.2.2 hU
      have hvB := hvv.2.2 hV
      change u=b ∨ u=m+b at huB
      change v=b ∨ v=m+b at hvB
      have hm' : m=a+b := rfl
      omega
  have pairA : (x%m+a)%m=(s%m+t%m)%m := by
    have h := congrArg (·%m) hea
    rw [Nat.add_mod x a m,Nat.add_mod s t m,hma] at h
    exact h
  have pairB : (x%m+b)%m=(p%m+q%m)%m := by
    have h := congrArg (·%m) heb
    rw [Nat.add_mod x b m,Nat.add_mod p q m,hmb] at h
    exact h
  rcases hr with hr | hr | hr
  · rw [hr,zero_add,hma] at pairA
    have hBound (z : ℕ) (hz : z∈p631Family a b J) (hz0 : z%m=0) : z ≤ m*J := by
      obtain ⟨j,hj,rfl⟩ := (p631Family_pos_residue ha hab hz).1 hz0
      exact Nat.mul_le_mul_left m hj
    have hle : x ≤ m*(J+1) := by
      rw [Nat.mul_succ]
      rcases p631Family_residue ha hab hs with hS | hS | hS <;>
        rcases p631Family_residue ha hab ht with hT | hT | hT
      all_goals change _ % m = _ at hS hT
      all_goals rw [hS,hT] at pairA
      all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairA
      · exact (ha0 pairA).elim
      · have hS' := hBound s hs hS
        have hT' := htt.2.1 hT
        change t=a ∨ t=m+a at hT'
        omega
      · exact (habn pairA).elim
      · have hT' := hBound t ht hT
        have hS' := hss.2.1 hS
        change s=a ∨ s=m+a at hS'
        omega
      · exact (ha2a pairA.symm).elim
      · exact (ha0 pairA).elim
      · exact (habn pairA).elim
      · exact (ha0 pairA).elim
      · exact (hb2a pairA.symm).elim
    obtain ⟨r,hrx⟩ := Nat.dvd_of_mod_eq_zero hr
    have hJr : J < r := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    have hrJ : r ≤ J+1 := by
      by_contra! h
      have := Nat.mul_lt_mul_of_pos_left h hm
      omega
    rwa [show r=J+1 by omega] at hrx
  · rw [hr,hmod2a] at pairA
    rcases p631Family_residue ha hab hs with hS | hS | hS <;>
      rcases p631Family_residue ha hab ht with hT | hT | hT
    all_goals change _ % m = _ at hS hT
    all_goals rw [hS,hT] at pairA
    all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairA
    · exact (ha2z pairA).elim
    · exact (ha2a pairA).elim
    · exact (hb₂ pairA.symm).elim
    · exact (ha2a pairA).elim
    · have hS' := hss.2.1 hS
      have hT' := htt.2.1 hT
      omega
    · exact (ha2z pairA).elim
    · exact (hb₂ pairA.symm).elim
    · exact (ha2z pairA).elim
    · exact (hb3a pairA.symm).elim
  · rw [hr,hmod2b] at pairB
    rcases p631Family_residue ha hab hp with hP | hP | hP <;>
      rcases p631Family_residue ha hab hq with hQ | hQ | hQ
    all_goals change _ % m = _ at hP hQ
    all_goals rw [hP,hQ] at pairB
    all_goals simp only [zero_add,add_zero,Nat.zero_mod,hma,hmb,hmod2a,hmod2b,hmab,hmba] at pairB
    · exact (hd0 pairB).elim
    · exact (hb2a pairB).elim
    · exact (hdb pairB).elim
    · exact (hb2a pairB).elim
    · exact (hb3a pairB).elim
    · exact (hd0 pairB).elim
    · exact (hdb pairB).elim
    · exact (hd0 pairB).elim
    · have hP' := hpp.2.2 hP
      have hQ' := hqq.2.2 hQ
      omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

def end_family_count {a b K : ℕ} (ha : 0 < a) (hab : a < b)
    (hb2 : b ≠ 2*a) (hb3 : b ≠ 3*a) (hK : 3 ≤ K) :
    let t := a+b
    let A : Finset ℕ := {a,b,t+a,t+b} ∪ (Icc 0 K).image (t*·)
    4*K+5 ≤ (R A).card := by
  dsimp only
  let t := a+b
  let A : Finset ℕ := {a,b,t+a,t+b} ∪ (Icc 0 K).image (t*·)
  change 4*K+5 ≤ (R A).card
  let M := (Icc 1 (2*K-1)).image (t*·)
  let B := (range (K+2)).image (fun j => a+t*j)
  let C := (range (K+2)).image (fun j => b+t*j)
  have ht : 0 < t := by omega
  have hinj : Function.Injective (t*·) := fun i j h => Nat.eq_of_mul_eq_mul_left ht h
  have hM : M.card=2*K-1 := by
    rw [card_image_of_injective _ hinj,Nat.card_Icc]
    omega
  have hB : B.card=K+2 := by
    rw [card_image_of_injective _ (fun i j h => hinj (Nat.add_left_cancel h)),card_range]
  have hC : C.card=K+2 := by
    rw [card_image_of_injective _ (fun i j h => hinj (Nat.add_left_cancel h)),card_range]
  have hmodM {x : ℕ} (hx : x ∈ M) : x%t=0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    simp
  have hmodB {x : ℕ} (hx : x ∈ B) : x%t=a := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show a<t by omega)]
  have hmodC {x : ℕ} (hx : x ∈ C) : x%t=b := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show b<t by omega)]
  have hrA : (t+2*a)%t=2*a := by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show 2*a<t by omega)]
  have hrB : (t+2*b)%t=b-a := by
    rw [show t+2*b=(b-a)+2*t by omega, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show b-a<t by omega)]
  have hMB : Disjoint M B := by
    rw [disjoint_left]
    intro x hx hy
    have := hmodM hx
    have := hmodB hy
    omega
  have hMBC : Disjoint (M ∪ B) C := by
    rw [disjoint_left]
    intro x hx hy
    have := hmodC hy
    rcases mem_union.mp hx with h | h
    · have := hmodM h; omega
    · have := hmodB h; omega
  have hsmallA : t+2*a ∉ (M ∪ B) ∪ C := by
    intro h
    simp only [mem_union] at h
    rcases h with (h | h) | h
    · have := hmodM h; omega
    · have := hmodB h; omega
    · have := hmodC h; omega
  have hsmallB : t+2*b ∉ insert (t+2*a) ((M ∪ B) ∪ C) := by
    intro h
    simp only [mem_insert,mem_union] at h
    rcases h with h | ((h | h) | h)
    · omega
    · have := hmodM h; omega
    · have := hmodB h; omega
    · have := hmodC h; omega
  have hAP (j : ℕ) (hj : j ≤ K) : t*j ∈ A :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,rfl⟩))
  have haa : a ∈ A := mem_union.mpr (Or.inl (by simp))
  have hbb : b ∈ A := mem_union.mpr (Or.inl (by simp))
  have hta : t+a ∈ A := mem_union.mpr (Or.inl (by simp))
  have htb : t+b ∈ A := mem_union.mpr (Or.inl (by simp))
  have hMR : M ⊆ R A := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    by_cases hjK : j ≤ K
    · exact mem_R.mpr ⟨t*0,hAP 0 (by omega),t*j,hAP j hjK,
        fun h => by have := hinj h; omega,by simp⟩
    · exact mem_R.mpr ⟨t*K,hAP K le_rfl,t*(j-K),hAP _ (by omega),
        fun h => by have := hinj h; omega,by rw [← Nat.mul_add,show K+(j-K)=j by omega]⟩
  have hblock {r : ℕ} (hr : 0 < r) (hrt : r < t) (hrA : r ∈ A) (htrA : t+r ∈ A) :
      (range (K+2)).image (fun j => r+t*j) ⊆ R A := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := mem_range.mp hj
    have hdiv (i : ℕ) : (t*i)%t=0 := by simp
    by_cases h : j ≤ K
    · refine mem_R.mpr ⟨r,hrA,t*j,hAP j h,?_,rfl⟩
      intro he
      have hrmod := Nat.mod_eq_of_lt hrt
      rw [he,hdiv] at hrmod
      omega
    · have he : j=K+1 := by omega
      refine mem_R.mpr ⟨t+r,htrA,t*K,hAP K le_rfl,?_,?_⟩
      · intro he'
        have hrmod : (t+r)%t=r := by rw [Nat.add_mod]; simp [Nat.mod_eq_of_lt hrt]
        rw [he',hdiv] at hrmod
        omega
      · rw [he,Nat.mul_succ]
        omega
  have hBR : B ⊆ R A := hblock ha (by omega) haa hta
  have hCR : C ⊆ R A := hblock (by omega) (by omega) hbb htb
  have hR1 : t+2*a ∈ R A := mem_R.mpr ⟨a,haa,t+a,hta,by omega,by omega⟩
  have hR2 : t+2*b ∈ R A := mem_R.mpr ⟨b,hbb,t+b,htb,by omega,by omega⟩
  have h := card_le_card (insert_subset hR2 (insert_subset hR1 (union_subset (union_subset hMR hBR) hCR)))
  rw [card_insert_of_notMem hsmallB,card_insert_of_notMem hsmallA,
    card_union_of_disjoint hMBC,card_union_of_disjoint hMB,hM,hB,hC] at h
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

private def p631Prefix (A : Finset ℕ) (i : ℕ) : Finset ℕ := (range i).image (atRank A)

private def p631Prefix_filter {A : Finset ℕ} {i : ℕ} (hi : i < A.card) :
    p631Prefix A i=A.filter (· < atRank A i) := by
  ext x
  simp only [p631Prefix,mem_image,mem_range,mem_filter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨atRank_mem (by omega),atRank_strict hi hj⟩
  · rintro ⟨hx,hlt⟩
    obtain ⟨j,hj,he⟩ := exists_atRank hx
    exact ⟨j,below_rank_index hj hi (he ▸ hlt),he⟩

private def p631Prefix_all (A : Finset ℕ) : p631Prefix A A.card=A := by
  ext x
  simp only [p631Prefix,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact atRank_mem hi
  · intro hx
    exact exists_atRank hx

private def p631Prefix_succ (A : Finset ℕ) (i : ℕ) :
    p631Prefix A (i+1)=insert (atRank A i) (p631Prefix A i) := by
  rw [p631Prefix,range_add_one,image_insert]
  rfl

private def p631Family_succ (a b J : ℕ) :
    p631Family a b (J+1)=insert ((a+b)*(J+1)) (p631Family a b J) := by
  ext x
  simp only [mem_p631Family,mem_insert]
  constructor
  · intro h
    rcases h with h | h | h | h | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · by_cases hj' : j ≤ J
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hj',h⟩))))
      · have hJ : j=J+1 := by omega
        exact Or.inl (by simpa only [hJ] using h)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨J+1,le_rfl,h⟩)))
    · rcases h with h | h | h | h | ⟨j,hj,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,by omega,h⟩)))

private def p631Family_three (a b : ℕ) :
    p631Family a b 3={0,a,b,a+b,2*a+b,a+2*b,2*a+2*b,3*(a+b)} := by
  ext x
  simp only [mem_p631Family,mem_insert,mem_singleton]
  constructor
  · rintro (h | h | h | h | ⟨j,hj,h⟩)
    · omega
    · omega
    · omega
    · omega
    · interval_cases j <;> simp_all <;> omega
  · intro h
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0,by decide,by omega⟩)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1,by decide,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨2,by decide,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3,by decide,by omega⟩)))

private def p631_join_head {A : Finset ℕ} {a b c d e f : ℕ} (hk : 8 ≤ A.card)
    (hf : f=atRank A 6) (h6 : A.filter (· < f)={0,a,b,c,d,e}) :
    A.filter (· ≤ f)={0,a,b,c,d,e,f} := by
  have h7 := p631_append_prefix (A:=A) (i:=6) (by omega)
  rw [←hf,h6] at h7
  have he : A.filter (· ≤ f)=A.filter (· < atRank A 7) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,hxf⟩
      have hlt := atRank_strict (A:=A) (by omega : 7 < A.card) (by decide : 6 < 7)
      rw [←hf] at hlt
      exact ⟨hx,hxf.trans_lt hlt⟩
    · rintro ⟨hx,hx7⟩
      refine ⟨hx,?_⟩
      by_contra! h
      exact atRank_next_gap (A:=A) (i:=6) (by omega) hx (by rwa [hf] at h) hx7
  rw [he,h7]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

private def p631_full_family {A : Finset ℕ} {a b : ℕ}
    (hk : 8 ≤ A.card) (ha : 0 < a) (hab : a < b) (hb₂ : b≠2*a) (hb₃ : b≠3*a)
    (h8 : p631Prefix A 8=p631Family a b 3)
    (hGen : ∀ i, 8 ≤ i → i < A.card →
      p631Gen (A.filter (· < atRank A i)) (atRank A i) 0 ∧
      p631Gen (A.filter (· < atRank A i)) (atRank A i) a ∧
      p631Gen (A.filter (· < atRank A i)) (atRank A i) b) :
    A=p631Family a b (A.card-5) := by
  have hAll (n : ℕ) (hn : n+8 ≤ A.card) :
      p631Prefix A (n+8)=p631Family a b (n+3) := by
    induction n with
    | zero => exact h8
    | succ n ih =>
      let i := n+8
      let J := n+3
      have hi : i < A.card := by dsimp [i]; omega
      have hJ : 3 ≤ J := by dsimp [J]; omega
      have hp : p631Prefix A i=p631Family a b J := ih (by omega)
      have hiF := hGen i (by dsimp [i]; omega) hi
      rw [←p631Prefix_filter hi,hp] at hiF
      obtain ⟨⟨u,hu,v,hv,hu0,huv,h₀⟩,⟨s,hs,t,ht,hsa,hst,h₁⟩,⟨p,hp',q,hq,hpb,hpq,h₂⟩⟩ := hiF
      have hm : (a+b)*J∈p631Prefix A i := hp.symm ▸
        (mem_p631Family.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,le_rfl,rfl⟩)))))
      rw [p631Prefix_filter hi] at hm
      have hval := p631_next_multiple ha hab hb₂ hb₃ hJ (mem_filter.mp hm).2 hu hv
        ⟨hu0,huv⟩ hs ht ⟨hsa,hst⟩ hp' hq ⟨hpb,hpq⟩ (by simpa using h₀) h₁ h₂
      change p631Prefix A (i+1)=p631Family a b (J+1)
      rw [p631Prefix_succ A i,hp,p631Family_succ a b J,hval]
  have h := hAll (A.card-8) (by omega)
  rwa [show A.card-8+8=A.card by omega,show A.card-8+3=A.card-5 by omega,p631Prefix_all] at h

set_option maxHeartbeats 6000000 in
def p6_31 : P6_31 := by
  intro A L a b c d f hk hN ha hc hrc hd hrd hf hrf hsmall hce hde hGA hGB hGC
  have ha0 := ha.1
  have hab := ha.2.1
  have h0 := atRank_zero_of_mem hN.1
  obtain ⟨h₁,h₂⟩ := A12_eq_atRank (by omega) hN.1 ha
  have h₃ := rank_eq_of_count hc hrc
  have h₄ := rank_eq_of_count hd hrd
  have h₆ := rank_eq_of_count hf hrf
  have hA : Gen5 (P10Tail A (atRank A 0)) := by rw [h0]; exact p631_gen_erase hGA
  have hB : Gen5 (P10Tail A (atRank A 1)) := by rw [←h₁,(claim2_split_tails ha).1]; exact hGB
  have hC : Gen5 (P10Tail A (atRank A 2)) := by rw [←h₂,p631_tail_two ha]; exact hGC
  have hGI : GenI A a b := by
    intro x hx hn₀ hn₁ hn₂
    have hca : c∈R (A.erase 0) :=
      mem_R.mpr ⟨a,mem_erase.mpr ⟨by omega,ha.2.2.1⟩,
        b,mem_erase.mpr ⟨by omega,ha.2.2.2.1⟩,by omega,by omega⟩
    by_cases hxc : x=c
    · simpa [hxc] using hca
    obtain ⟨i,hi,he⟩ := exists_atRank hx
    have h4 : 4 ≤ i := by
      by_contra! h
      interval_cases i
      · exact hn₀ (by omega)
      · exact hn₁ (by omega)
      · exact hn₂ (by omega)
      · exact hxc (by omega)
    exact hGA x hx (he ▸ (show 4 ≤ (A.filter (· < atRank A i)).card by rw [atRank_rank hi]; exact h4))
  have hg := claim2_gcd hN.2.2.2 hGI
  have hnot (m : ℕ) (hm : m=2 ∨ m=3) : b≠m*a := by
    intro he
    have hdvd : a∣1 := hg ▸ Nat.dvd_gcd (dvd_refl a) (he ▸ dvd_mul_left a m)
    have h1 := Nat.dvd_one.mp hdvd
    rcases hm with h | h <;> rw [h] at he <;> omega
  have hb₂ := hnot 2 (Or.inl rfl)
  have hb₃ := hnot 3 (Or.inr rfl)
  obtain ⟨_,_,hpre⟩ := claim2_first_values hN.1 ha hGI hc hrc hd hrd
  let e := atRank A 5
  have he : e∈A := atRank_mem (by omega)
  have heR : (A.filter (· < e)).card=5 := atRank_rank (by omega)
  have hpre5 := below_five_eq hd he hrd heR hpre
  have hde' : d < e := by rw [←h₄]; exact atRank_strict (by omega) (by decide)
  have hef : e < f := by rw [←h₆]; exact atRank_strict (by omega) (by decide)
  have g0 {i : ℕ} (hi : i < A.card) (hj : 4 ≤ i) :
      p631Gen (A.filter (· < atRank A i)) (atRank A i) 0 := by
    have h := p631_rank_generation hi (by omega : 0+4 ≤ i) hA
    simpa only [p631Gen,h0] using h
  have g1 {i : ℕ} (hi : i < A.card) (hj : 5 ≤ i) :
      p631Gen (A.filter (· < atRank A i)) (atRank A i) a := by
    have h := p631_rank_generation hi (by omega : 1+4 ≤ i) hB
    simpa only [p631Gen,←h₁] using h
  have g2 {i : ℕ} (hi : i < A.card) (hj : 6 ≤ i) :
      p631Gen (A.filter (· < atRank A i)) (atRank A i) b := by
    have h := p631_rank_generation hi (by omega : 2+4 ≤ i) hC
    simpa only [p631Gen,←h₂] using h
  have cde : d=2*a+b := by omega
  have hp5 : A.filter (· < e)={0,a,b,a+b,2*a+b} := by rw [hpre5,hce,cde]
  have gd5A := g0 (i:=5) (by omega) (by decide)
  have gd5B := g1 (i:=5) (by omega) (by decide)
  change p631Gen (A.filter (· < e)) e 0 at gd5A
  change p631Gen (A.filter (· < e)) e a at gd5B
  rw [hp5] at gd5A gd5B
  have h5 := p631_fifth ha0 hab hb₃ (by omega) gd5A gd5B
  have hp6 := p631_append_prefix (A:=A) (i:=5) (by omega)
  change A.filter (· < atRank A 6)=insert e (A.filter (· < e)) at hp6
  rw [h₆,hp5] at hp6
  have hp6' : A.filter (· < f)={0,a,b,a+b,2*a+b,e} := by
    rw [hp6]
    ext x
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
  have gd6B := g1 (i:=6) (by omega) (by decide)
  have gd6C := g2 (i:=6) (by omega) (by decide)
  rw [h₆,hp6'] at gd6B gd6C
  obtain ⟨heq,hfcase⟩ := p631_sixth ha0 hab hb₂ hb₃ (by omega) hef h5 gd6B gd6C
  have hjoin := p631_join_head hk h₆.symm hp6'
  rcases hfcase with ⟨hfval,hRatio⟩ | hfval
  · left
    refine ⟨hfval,?_⟩
    obtain ⟨ha₂,hb₃'⟩ := p631_ratio hg hRatio
    have h9 : f=9 := by omega
    have h8 : e=8 := by omega
    rw [ha₂,hb₃',h8,h9] at hjoin
    have hh : A.filter (fun x => a ≤ x ∧ x ≤ f) = (A.filter (· ≤ f)).filter (a ≤ ·) := by
      ext x
      simp only [mem_filter]
      tauto
    rw [hh,ha₂,h9,hjoin]
    decide
  · right
    refine ⟨hfval,?_⟩
    have hp7 := p631_append_prefix (A:=A) (i:=6) (by omega)
    rw [h₆,hp6',heq,hfval] at hp7
    have hp7' : A.filter (· < atRank A 7)={0,a,b,a+b,2*a+b,a+2*b,2*a+2*b} := by
      rw [hp7]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
    have gd7A := g0 (i:=7) (by omega) (by decide)
    have gd7B := g1 (i:=7) (by omega) (by decide)
    have gd7C := g2 (i:=7) (by omega) (by decide)
    rw [hp7'] at gd7A gd7B gd7C
    have hlt := atRank_strict (A:=A) (by omega : 7 < A.card) (by decide : 6 < 7)
    rw [h₆,hfval] at hlt
    have h7 := p631_seventh ha0 hab hb₂ hb₃ hlt gd7A gd7B gd7C
    have hp8 : p631Prefix A 8=p631Family a b 3 := by
      rw [show (8:ℕ)=7+1 by decide,p631Prefix_succ,p631Prefix_filter (by omega : 7 < A.card),
        hp7',h7,p631Family_three]
      ext x
      simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
    have hFinal := p631_full_family hk ha0 hab hb₂ hb₃ hp8 (fun i hi hik =>
      ⟨g0 hik (by omega),g1 hik (by omega),g2 hik (by omega)⟩)
    have hcount := end_family_count ha0 hab hb₂ hb₃ (by omega : 3 ≤ A.card-5)
    change 4*(A.card-5)+5 ≤ (R (p631Family a b (A.card-5))).card at hcount
    rw [←hFinal] at hcount
    omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def dvd_gcd_of_shift {A : Finset ℕ} {a₁ d : ℕ} (hS : ∀ x ∈ A.erase 0, a₁ ≤ x)
    (hd : ∀ x ∈ A.erase 0, d ∣ x - a₁) (h1 : d ∣ a₁) : d ∣ A.gcd id := by
  apply Finset.dvd_gcd
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxe : x ∈ A.erase 0 := mem_erase.2 ⟨hx0, hx⟩
    have := (Nat.dvd_add_right h1).2 (hd x hxe)
    rwa [Nat.add_sub_cancel' (hS x hxe)] at this

def p12 : P12 := by
  classical
  intro hG A l a₁ a₂ hk ⟨h0, hl, hle, hgcd⟩ ⟨ha1p, ha12, ha1, ha2, hmin1, hmin2⟩
  have hSa : ∀ x ∈ A.erase 0, a₁ ≤ x :=
    fun x hx => hmin1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hl0 : l ≠ 0 := by intro h; have := hle a₁ ha1; omega
  have ha1l : a₁ ≤ l := hle a₁ ha1
  refine ⟨fun hlarge hsmall => ?_, fun hdiv => ?_⟩
  ·
    set As := A.image (l - ·) with hAs
    have hinj : Set.InjOn (l - ·) ↑A := by
      intro x hx y hy h; have := hle x hx; have := hle y hy; simp only at h; omega
    have hcard : As.card = A.card := card_image_of_injOn hinj
    have hR := card_R_reflect A l hle
    have hgs : As.gcd id = 1 := by
      apply Nat.dvd_one.1
      rw [← hgcd]
      apply Finset.dvd_gcd
      intro a ha
      have h1 : As.gcd id ∣ l - 0 := gcd_dvd (mem_image.2 ⟨0, h0, rfl⟩)
      have h2 : As.gcd id ∣ l - a := gcd_dvd (mem_image.2 ⟨a, ha, rfl⟩)
      have := Nat.dvd_sub h1 h2
      rwa [Nat.sub_zero, Nat.sub_sub_self (hle a ha)] at this
    have hsec : ∀ b ∈ As, b ≠ l → b + 4 < 2 * As.card := by
      intro b hb hbl
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      have ha0 : a ≠ 0 := by intro h; apply hbl; simp [h]
      have := hmin1 a ha ha0; rw [hcard]; omega
    have := hG As l (by omega) ⟨mem_image.2 ⟨l, hl, by simp⟩, mem_image.2 ⟨0, h0, by simp⟩,
      fun b hb => by obtain ⟨a, -, rfl⟩ := mem_image.1 hb; omega, hgs⟩ (by omega) hsec
    rw [hcard, hR] at this; exact this
  · rcases hdiv with hdiv | hdiv
    ·
      set d := ((A.erase 0).image (· - a₁)).gcd id with hd
      have hdx : ∀ x ∈ A.erase 0, d ∣ x - a₁ := fun x hx => gcd_dvd (mem_image.2 ⟨x, hx, rfl⟩)
      set X := (A.erase 0).erase a₁ with hX
      set Y := X.erase l with hY
      have hXmem : ∀ x ∈ X, a₂ ≤ x := fun x hx =>
        hmin2 x (mem_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase (mem_of_mem_erase hx))
          (ne_of_mem_erase hx)
      have hdisj1 : Disjoint (A.erase 0) (X.image (a₁ + ·)) := by
        rw [disjoint_left]
        intro a ha hax
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hax
        have hxe : x ∈ A.erase 0 := mem_of_mem_erase hx
        have hdvd1 := hdx _ ha
        have hdvd2 := hdx _ hxe
        rw [Nat.add_sub_cancel_left] at hdvd1
        have hd1 : d ∣ a₁ := by
          have := Nat.dvd_sub hdvd1 hdvd2
          rwa [Nat.sub_sub_self (hSa x hxe)] at this
        have := dvd_gcd_of_shift hSa hdx hd1
        rw [hgcd] at this
        have : d = 1 := Nat.dvd_one.1 this
        omega
      have hdisj2 : Disjoint (A.erase 0 ∪ X.image (a₁ + ·)) (Y.image (l + ·)) := by
        rw [disjoint_left]
        intro a ha hay
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hay
        have hyX := mem_of_mem_erase hy
        have := hXmem y hyX
        rcases mem_union.1 ha with h | h
        · have := hle _ (mem_of_mem_erase h); omega
        · obtain ⟨x, hx, hxe⟩ := mem_image.1 h
          have := hle x (mem_of_mem_erase (mem_of_mem_erase hx))
          have hyl := ne_of_mem_erase hy
          have := hle y (mem_of_mem_erase (mem_of_mem_erase hyX))
          omega
      have hsub : (A.erase 0 ∪ X.image (a₁ + ·)) ∪ Y.image (l + ·) ⊆ R A := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · rcases mem_union.1 h with h | h
          · exact mem_R.2 ⟨0, h0, s, mem_of_mem_erase h, (ne_of_mem_erase h).symm, by omega⟩
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
            exact mem_R.2 ⟨a₁, ha1, x, mem_of_mem_erase (mem_of_mem_erase hx),
              (ne_of_mem_erase hx).symm, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hy)),
            (ne_of_mem_erase hy).symm, rfl⟩
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
        card_image_of_injective _ (add_right_injective a₁),
        card_image_of_injective _ (add_right_injective l)] at h1
      have hla2 := hle a₂ ha2
      have hlX : l ∈ X := mem_erase.2 ⟨by omega, mem_erase.2 ⟨hl0, hl⟩⟩
      have hcX : X.card = A.card - 2 := by
        rw [hX, card_erase_of_mem (mem_erase.2 ⟨by omega, ha1⟩), card_erase_of_mem h0]; omega
      rw [hY, card_erase_of_mem hlX, hcX, card_erase_of_mem h0] at h1
      omega
    ·
      set d := (A.erase l).gcd id with hd
      have hdisj : Disjoint (R (A.erase l)) ((A.erase l).image (l + ·)) := by
        rw [disjoint_left]
        intro s hs hsl
        obtain ⟨u, hu, v, hv, -, rfl⟩ := mem_R.1 hs
        obtain ⟨y, hy, hyl⟩ := mem_image.1 hsl
        have hdl : d ∣ l := by
          have h1 : d ∣ u + v := dvd_add (gcd_dvd hu) (gcd_dvd hv)
          have h2 : d ∣ y := gcd_dvd hy
          rw [← hyl] at h1
          exact (Nat.dvd_add_left h2).1 h1
        have : d ∣ A.gcd id := by
          apply Finset.dvd_gcd
          intro a ha
          by_cases hal : a = l
          · rw [hal]; exact hdl
          · exact gcd_dvd (mem_erase.2 ⟨hal, ha⟩)
        rw [hgcd] at this; have := Nat.dvd_one.1 this; omega
      have hsub : R (A.erase l) ∪ (A.erase l).image (l + ·) ⊆ R A := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · exact R_mono (erase_subset l A) h
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          exact mem_R.2 ⟨l, hl, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, rfl⟩
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective l),
        card_erase_of_mem hl] at h1
      have h2 := card_R_ge (A.erase l) (by rw [card_erase_of_mem hl]; omega)
      rw [card_erase_of_mem hl] at h2
      omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471

def case3c :
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
    (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B →
      (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 9 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      A.gcd id = 1 → 2 * A.card ≤ l + 2 → 3 * A.card - 7 ≤ (restrictedSumset A).card ∨
        (A.card = 7 ∧ ∃ p q : ℕ, 0 < p ∧ p < q ∧ p.Coprime q ∧
          A = {0, p, q, p + q, 2 * p + q, p + 2 * q, 2 * p + 2 * q})) →
    (∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
      (∀ a ∈ A, a ≠ 0 → a ≠ l → a < 2 * (A.filter (· < a)).card) → 2 * A.card ≤ l + 2 →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∧
      ((restrictedSumset A).card = 3 * A.card - 7 →
        (A.card % 3 = 0 ∧ A = (Finset.range (A.card - 2)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
        (A.card % 3 = 1 ∧ A = (Finset.range (2 * A.card - 1)).filter (· % 3 = 0) ∪
          (Finset.Icc 1 (A.card - 3)).filter (· % 3 = 1)))) →
    ¬ (∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ l → b + 6 < 2 * A.card + a) →
    ¬ (∀ x ∈ A, ∀ y ∈ A, 0 < x → x < y → l + 6 < 2 * A.card + y) →
    (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ y < z ∧ 2 * A.card + z ≤ l + 8) →
    (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, 0 < x ∧ x < y ∧ z ≠ l ∧ 2 * A.card + y ≤ z + 8) →
    (∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
      (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
      B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card) →
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  intro A l hk h0 hl hle hg hlarge hsec hBF hG hBC hF np1 nq2 hq3 hrgn hp16
  have hF' : F := fun B m h3 hN hLD => hF B m h3 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hLD.1 hLD.2
  have hG' : G := fun B m h7 hN h2 hs => hG B m h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2 hs
  have hBC' : BC := fun B m h3 h9 hN h2 => hBC B m h3 h9 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
  have hFact : FactA := factA hF' hG' p12 p6_30
  have hBF' : BF A.card := fun B m h3 hlt h7 hN h2 =>
    hBF B m h3 hlt h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
  rcases case_ctx6 hG' p12 hk ⟨h0,hl,hle,hg⟩ hlarge hsec hBF' np1 nq2 with
      hdone | ⟨a,b,hctx⟩
  · exact hdone

  have h12 := hctx.1.2.2.2.2.1
  obtain ⟨u,hu,v,hv,z,hz,hu0,huv,hzl,hz8⟩ := hrgn
  have hbv : b ≤ v := h12.2.2.2.2.2 v hv (by omega)
    (fun h => by have := h12.2.2.2.2.1 u hu (by omega); omega)
  rcases claim2_long hG' p12 hFact p6_30 hctx ⟨z,hz,hzl,by omega⟩ with hdone | hnf
  · exact hdone
  obtain ⟨x,hx,y,hy,w,hw,hx0,hxy,hyw,hwl⟩ := hq3
  have h3 : 3 ≤ (A.filter (· < w)).card := by
    have hsub : ({0,x,y} : Finset ℕ) ⊆ A.filter (· < w) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_filter.2 ⟨h0,by omega⟩
      · exact mem_filter.2 ⟨hx,by omega⟩
      · exact mem_filter.2 ⟨hy,hyw⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_pair (by omega)] at this
  have hp16' : P16 := fun B m hk hN hLD h5 h8 =>
    hp16 B m hk hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 hLD.1 hLD.2 h5 h8
  exact claim3 hG' p12 hFact hBC' hp16' p6_31 A l a b _ _ hctx hnf
    (by have := atRank3_le hw h3; omega)

end OMA.FL.S2

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H3_R1.H3 := OMA.FL.S2.case3c
