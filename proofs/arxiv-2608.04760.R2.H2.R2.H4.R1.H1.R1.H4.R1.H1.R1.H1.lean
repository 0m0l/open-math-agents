import OMAReductions.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1_H1_R1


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
    · -- |A| = 2: one sum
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

def GenA3 (A : Finset ℕ) (a₁ a₂ α : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → α ≤ a ∧ a - α ∈ R A

def GenI (A : Finset ℕ) (a₁ a₂ : ℕ) : Prop :=
  ∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → a ∈ R (A.erase 0)

def S2 : Finset (Finset ℕ) :=
  {{0, 1, 2, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 8, 12, 13}, {0, 1, 5, 6, 7, 11, 12, 13},
   {0, 3, 4, 7, 8, 9, 12, 13}, {0, 1, 2, 6, 7, 8, 9, 14, 15}, {0, 1, 6, 7, 8, 9, 13, 14, 15},
   {0, 3, 4, 7, 8, 10, 11, 14, 15}, {0, 1, 2, 7, 8, 9, 10, 15, 16, 17},
   {0, 1, 5, 6, 7, 10, 11, 12, 16, 17}, {0, 1, 5, 6, 9, 10, 11, 14, 15},
   {0, 1, 4, 5, 6, 9, 10, 14, 15}, {0, 4, 5, 6, 9, 10, 11, 14, 15}}

def InvT2 : Prop :=
  ∀ A : Finset ℕ, 8 ≤ A.card → 0 ∈ A → Top2 A → (R A).card = 3 * A.card - 7 →
    (∃ m, 1 ≤ m ∧ m + 3 ≤ A.card ∧ A = range (m + 1) ∪ Icc (m + A.card - 1) (2 * A.card - 3)) ∨
    (A.card % 3 = 2 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 1) (2 * A.card - 3)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
    (A.card % 2 = 0 ∧ A = (range (2 * A.card - 3)).filter (fun x => x % 4 = 0) ∪
        (range (2 * A.card - 2)).filter (fun x => x % 4 = 1)) ∨
    (A.card % 3 = 0 ∧ A = (range (2 * A.card - 2)).filter (fun x => x % 3 = 0) ∪
        (Icc (A.card - 1) (2 * A.card - 4)).filter (fun x => x % 3 = (A.card - 1) % 3)) ∨
    A ∈ S2

def P2_2 : Prop := ∀ (A : Finset ℕ) (a₁ a₂ : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ →
  GenI A a₁ a₂ →
  3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      A = {0, 1} ∪ Icc A.card (2 * A.card - 3) ∨ A = {0, 1, 5, 6, 7, 8, 12, 13} ∨
      A = {0, 1, 5, 6, 7, 11, 12, 13} ∨ A = {0, 1, 4, 5, 6, 9, 10, 14, 15} ∨
      A = {0, 1, 6, 7, 8, 9, 13, 14, 15})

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

def P3 : Prop :=
  ∀ (A : Finset ℕ) (a₁ a₂ n₁ n₂ : ℕ), 8 ≤ A.card → 0 ∈ A → Top2 A → A12 A a₁ a₂ → GenI A a₁ a₂ →
    2 * A.card ≤ n₁ → n₁ < n₂ → 2 * A.card + 2 ≤ n₂ →
    3 * A.card - 1 ≤ (R (insert n₂ (insert n₁ A))).card

def P12 : Prop :=
  G → ∀ (A : Finset ℕ) (l a₁ a₂ : ℕ), 8 ≤ A.card → Normal A l → A12 A a₁ a₂ →
    (2 * A.card ≤ l + 2 → l + 4 < 2 * A.card + a₁ → 3 * A.card - 7 ≤ (R A).card) ∧
    (2 ≤ ((A.erase 0).image (· - a₁)).gcd id ∨ 2 ≤ (A.erase l).gcd id →
      3 * A.card - 6 ≤ (R A).card)

def EngineCtx (A : Finset ℕ) (l a₁ a₂ : ℕ) : Prop :=
  10 ≤ A.card ∧ Normal A l ∧ 2 * A.card ≤ l + 2 ∧ (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) ∧
    A12 A a₁ a₂ ∧ GenI A a₁ a₂ ∧ HMax A l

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
namespace ReflectedCut
variable {A : Finset ℕ} (c : ReflectedCut A)

end ReflectedCut
end OMA.FL.S2

namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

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

def restrict_genI {A : Finset ℕ} {a₁ a₂ z : ℕ}
    (ha : A12 A a₁ a₂) (hz : a₂ ≤ z) (hgen : GenI A a₁ a₂) :
    A12 (A.filter (· ≤ z)) a₁ a₂ ∧ GenI (A.filter (· ≤ z)) a₁ a₂ := by
  refine ⟨⟨ha.1,ha.2.1,mem_filter.mpr ⟨ha.2.2.1,by have := ha.2.1; omega⟩,
    mem_filter.mpr ⟨ha.2.2.2.1,hz⟩,
    fun a ha' => ha.2.2.2.2.1 a (mem_filter.mp ha').1,
    fun a ha' => ha.2.2.2.2.2 a (mem_filter.mp ha').1⟩,?_⟩
  intro a hA h0 h1 h2
  obtain ⟨hx,hxz⟩ := mem_filter.mp hA
  obtain ⟨u,hu,v,hv,hne,he⟩ := mem_R.mp (hgen a hx h0 h1 h2)
  obtain ⟨hu₀,hu⟩ := mem_erase.mp hu
  obtain ⟨hv₀,hv⟩ := mem_erase.mp hv
  exact mem_R.mpr ⟨u,mem_erase.mpr ⟨hu₀,mem_filter.mpr ⟨hu,by omega⟩⟩,
    v,mem_erase.mpr ⟨hv₀,mem_filter.mpr ⟨hv,by omega⟩⟩,hne,he⟩

namespace ReflectedCut
variable {A : Finset ℕ} (c : ReflectedCut A)

end ReflectedCut
end OMA.FL.S2
namespace OMA.FL.S2
open Finset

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

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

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

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

structure Claim4TailData (A : Finset ℕ) (x e d f m L : ℕ) : Prop where
  norm : Normal A L
  ordered : x ≤ e ∧ e < d ∧ d < f ∧ f < m ∧ m < L
  top_mem : e ∈ A ∧ d ∈ A ∧ f ∈ A ∧ m ∈ A
  top_cover : ∀ y ∈ A,y≠L → y≠m → y=f ∨ y=d ∨ y ≤ e
  neq : e+m≠d+f
  dense : ∀ a ∈ A,x < a → 3 ≤ (A.filter (a<·)).card → a < 2*(A.filter (·<a)).card
  cross : ∀ a ∈ A,x ≤ a → 5 ≤ (A.filter (a<·)).card →
    m+a ∈ R (((A.erase L).erase m).filter (x ≤ ·))

end OMA.FL.S2
namespace OMA.FL

open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

namespace ReflectedCut
variable {A : Finset ℕ} (c : ReflectedCut A)

end ReflectedCut
end OMA.FL.S2
namespace OMA.FL.S2
open Finset

private def old_sum_le_top {A : Finset ℕ} {L s : ℕ}
    (hmax : ∀ a∈A, a≤L) (hs : s∈R A) : s≤2*L-1 := by
  obtain ⟨a,ha,b,hb,hne,rfl⟩ := mem_R.mp hs
  have := hmax a ha
  have := hmax b hb
  omega

def two_max_growth_five {A : Finset ℕ} {L c n m : ℕ}
    (hmax : ∀ a∈A, a≤L)
    (hthird : ∀ a∈A, a≤c ∨ a=L-1 ∨ a=L)
    (hc : c∈A) (hpred : L-1∈A) (hL : L∈A)
    (hcl : c < L - 1) (hn : L + 1 < n) (hnm : n < m) :
    (R A).card+5 ≤ (R (insert m (insert n A))).card := by
  let extSet := insert m (insert n A)
  let D := R extSet \ R A
  let F : Finset ℕ := {n+(L-1),n+L,m+L,m+n}
  have hAext : A ⊆ extSet := by
    intro a ha
    simp [extSet,ha]
  have hnmem : n∈extSet := by simp [extSet]
  have hmmem : m∈extSet := by simp [extSet]
  have addn (a : ℕ) (ha : a∈A) : n+a∈R extSet :=
    mem_R.mpr ⟨n,hnmem,a,hAext ha,by have := hmax a ha; omega,rfl⟩
  have addm (a : ℕ) (ha : a∈A) : m+a∈R extSet :=
    mem_R.mpr ⟨m,hmmem,a,hAext ha,by have := hmax a ha; omega,rfl⟩
  have hF : F⊆D := by
    intro z hz
    simp only [F,mem_insert,mem_singleton] at hz
    apply mem_sdiff.mpr
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨addn _ hpred,fun h => by have := old_sum_le_top hmax h; omega⟩
    · exact ⟨addn _ hL,fun h => by have := old_sum_le_top hmax h; omega⟩
    · exact ⟨addm _ hL,fun h => by have := old_sum_le_top hmax h; omega⟩
    · exact ⟨mem_R.mpr ⟨m,hmmem,n,hnmem,by omega,rfl⟩,
        fun h => by have := old_sum_le_top hmax h; omega⟩
  have hFcard : F.card=4 := by
    dsimp [F]
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_pair (by omega)]
  have hsub := R_mono hAext
  have hDcard : D.card+(R A).card=(R extSet).card := by
    change (R extSet \ R A).card+(R A).card=(R extSet).card
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    omega
  change _ ≤ (R extSet).card
  by_contra! hsmall
  have hFD : F=D := eq_of_subset_of_card_le hF (by omega)
  have hold (z : ℕ) (hz : z∈R extSet) (hzF : z∉F) : z∈R A := by
    by_contra h
    exact hzF (hFD.symm ▸ mem_sdiff.mpr ⟨hz,h⟩)
  have hmEq : m=n+1 := by
    have hz : m+(L-1) ∈ F := by
      rw [hFD]
      exact mem_sdiff.mpr ⟨addm _ hpred,fun h => by have := old_sum_le_top hmax h; omega⟩
    simp only [F,mem_insert,mem_singleton] at hz
    omega
  have hfirst : n+c∈R A := hold _ (addn _ hc) (by simp only [F,mem_insert,mem_singleton]; omega)
  have forced (t : ℕ) (ht : L<t) (hs : t+c∈R A) : t+c=2*L-1 := by
    obtain ⟨a,ha,b,hb,hne,hab⟩ := mem_R.mp hs
    have haL := hmax a ha
    have hbL := hmax b hb
    rcases hthird a ha with h₁ | h₁ | h₁ <;>
      rcases hthird b hb with h₂ | h₂ | h₂ <;> omega
  have hnc := forced n (by omega) hfirst
  have hsecond : m+c∈R A := hold _ (addm _ hc) (by simp only [F,mem_insert,mem_singleton]; omega)
  have := forced m (by omega) hsecond
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as

private def mem_pairSums {xs : List ℕ} {t : ℕ} :
    t ∈ pairSums xs ↔ ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ x + y = t := by
  induction xs with
  | nil => simp [pairSums]
  | cons a xs ih =>
    rw [pairSums, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨y,hy,rfl⟩ | ⟨x,hx,y,hy,hne,rfl⟩)
      · have hy' := List.mem_filter.mp hy
        exact ⟨a,by simp,y,List.mem_cons_of_mem _ hy'.1,by
          intro h; subst a; simpa using hy'.2, rfl⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,hne,rfl⟩
    · rintro ⟨x,hx,y,hy,hne,he⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · have hy' := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
        exact Or.inl ⟨y, List.mem_filter.mpr ⟨hy', by simpa using hne.symm⟩, he⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl ⟨x,List.mem_filter.mpr ⟨(List.mem_cons.mp hx).resolve_left hne,by simpa using hne⟩,by rwa [add_comm]⟩
        · exact Or.inr ⟨x,hx,y,hy,hne,he⟩

private def pack : List ℕ → ℕ
  | [] => 0
  | a :: as => (1 <<< a) ||| pack as

private def testBit_pack {l : List ℕ} {t : ℕ} : (pack l).testBit t ↔ t ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons a as ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      decide_eq_true_eq]
    constructor
    · rintro (⟨hle, hsub⟩ | hm)
      · exact Or.inl (by omega)
      · exact Or.inr hm
    · rintro (hEq | hm)
      · subst t
        exact Or.inl ⟨le_rfl, Nat.sub_self _⟩
      · exact Or.inr hm

def T3_fast_card (cap : ℕ) (A : Finset ℕ) : ℕ :=
  let mask := pack (pairSums ((List.range cap).filter (fun s ↦ decide (s ∈ A))))
  ((range cap).filter (fun s ↦ mask.testBit s)).card

def T3_fast_card_eq (cap : ℕ) (A : Finset ℕ) (hA : ∀ s ∈ A, s < cap) (hcap : ∀ s ∈ R A, s < cap) :
    T3_fast_card cap A = (R A).card := by
  unfold T3_fast_card
  dsimp only
  congr 1
  ext s
  have hmem (x : ℕ) : x ∈ (List.range cap).filter (fun s ↦ decide (s ∈ A)) ↔ x ∈ A := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨hA x h, h⟩⟩
  simp only [mem_filter, mem_range, testBit_pack, mem_pairSums, hmem, mem_R]
  exact ⟨And.right, fun h ↦ ⟨hcap s (mem_R.mpr h),h⟩⟩

def T3_fast_card_eq_of_bound {cap b : ℕ} {A : Finset ℕ}
    (hb : ∀ a ∈ A, a ≤ b) (hcb : 2*b < cap) :
    T3_fast_card cap A = (R A).card := by
  apply T3_fast_card_eq
  · intro s hs
    have := hb s hs
    omega
  intro s hs
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_R.mp hs
  have := hb x hx
  have := hb y hy
  omega

end OMA.FL.S2

namespace OMA.FL.S2
open Finset

def growth_by_disjoint {A B D : Finset ℕ} (hAB : A⊆B)
    (hD : D⊆R B) (hdis : Disjoint (R A) D) : (R A).card+D.card ≤ (R B).card := by
  have h := card_le_card (union_subset (R_mono hAB) hD)
  rwa [card_union_of_disjoint hdis] at h

private def sum_le {A : Finset ℕ} {L s : ℕ}
    (h : ∀ x ∈ A,x ≤ L) (hs : s ∈ R A) : s ≤ 2*L-1 := by
  obtain ⟨a,ha,b,hb,hn,he⟩ := mem_R.mp hs
  have := h a ha
  have := h b hb
  omega

private def many_translates {A : Finset ℕ} {L n m : ℕ}
    (hmax : ∀ x ∈ A,x ≤ L) (hm : 2*L-1 < m) (hmL : L < m) :
    (R A).card+A.card ≤ (R (insert m (insert n A))).card := by
  let D := A.image (m+·)
  have hsub : A⊆insert m (insert n A) := (subset_insert _ _).trans (subset_insert _ _)
  have hD : D⊆R (insert m (insert n A)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_R.mpr ⟨m,mem_insert_self _ _,a,hsub ha,by have := hmax a ha; omega,rfl⟩
  have hdis : Disjoint (R A) D := by
    rw [disjoint_left]
    intro x hx hd
    have hb := sum_le hmax hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    omega
  have h := growth_by_disjoint hsub hD hdis
  change _ + (A.image (m+·)).card ≤ _ at h
  rwa [card_image_of_injective _ (add_right_injective m)] at h

def six_from_four_top {A : Finset ℕ} {L n m : ℕ}
    (hL : 3 ≤ L) (hmax : ∀ x ∈ A,x ≤ L) (htop : Icc (L-3) L⊆A)
    (hn : L+3 ≤ n) (hm : n < m) :
    (R A).card+6 ≤ (R (insert m (insert n A))).card := by
  let B := insert m (insert n A)
  let D := (Icc (L-3) L).image (n+·)
  let E : Finset ℕ := {m+L,m+n}
  have hAB : A⊆B := (subset_insert _ _).trans (subset_insert _ _)
  have hnB : n ∈ B := by simp [B]
  have hmB : m ∈ B := by simp [B]
  have hDL (s : ℕ) (hs : s ∈ D) : 2*L-1 < s ∧ s ≤ n+L := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
    omega
  have hEL (s : ℕ) (hs : s ∈ E) : n+L < s := by
    simp only [E,mem_insert,mem_singleton] at hs
    omega
  have hD : D⊆R B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_R.mpr ⟨n,hnB,a,hAB (htop ha),by have := (mem_Icc.mp ha).2; omega,rfl⟩
  have hE : E⊆R B := by
    intro x hx
    simp only [E,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_R.mpr ⟨m,hmB,L,hAB (htop (mem_Icc.mpr ⟨by omega,le_rfl⟩)),by omega,rfl⟩
    · exact mem_R.mpr ⟨m,hmB,n,hnB,by omega,rfl⟩
  have hd : Disjoint D E := by
    rw [disjoint_left]
    intro s hs he
    have := (hDL s hs).2
    have := hEL s he
    omega
  have hdis : Disjoint (R A) (D∪E) := by
    rw [disjoint_left]
    intro s hs hf
    have := sum_le hmax hs
    rcases mem_union.mp hf with hh | hh
    · have := (hDL s hh).1
      omega
    · have := hEL s hh
      omega
  have hcardD : D.card=4 := by
    dsimp [D]
    rw [card_image_of_injective _ (add_right_injective n),Nat.card_Icc]
    omega
  have hcardE : E.card=2 := card_pair (by omega)
  have h := growth_by_disjoint hAB (union_subset hD hE) hdis
  rwa [card_union_of_disjoint hd,hcardD,hcardE] at h

private def p3Rows : Finset (Finset ℕ) :=
  {{0,1,5,6,7,8,12,13},{0,1,5,6,7,11,12,13},
   {0,1,4,5,6,9,10,14,15},{0,1,6,7,8,9,13,14,15}}

private def p3_row1 : ∀ n ∈ Icc (2*({0,1,5,6,7,8,12,13} : Finset ℕ).card) (4*({0,1,5,6,7,8,12,13} : Finset ℕ).card-7),
      ∀ m ∈ Icc (2*({0,1,5,6,7,8,12,13} : Finset ℕ).card+2) (4*({0,1,5,6,7,8,12,13} : Finset ℕ).card-7), n < m →
        3*({0,1,5,6,7,8,12,13} : Finset ℕ).card-1 ≤ (R (insert m (insert n ({0,1,5,6,7,8,12,13} : Finset ℕ)))).card := by decide +kernel


private def p3_row2 : ∀ n ∈ Icc (2*({0,1,5,6,7,11,12,13} : Finset ℕ).card) (4*({0,1,5,6,7,11,12,13} : Finset ℕ).card-7),
      ∀ m ∈ Icc (2*({0,1,5,6,7,11,12,13} : Finset ℕ).card+2) (4*({0,1,5,6,7,11,12,13} : Finset ℕ).card-7), n < m →
        3*({0,1,5,6,7,11,12,13} : Finset ℕ).card-1 ≤ (R (insert m (insert n ({0,1,5,6,7,11,12,13} : Finset ℕ)))).card := by decide +kernel


private def p3_row3 : ∀ n ∈ Icc (2*({0,1,4,5,6,9,10,14,15} : Finset ℕ).card) (4*({0,1,4,5,6,9,10,14,15} : Finset ℕ).card-7),
      ∀ m ∈ Icc (2*({0,1,4,5,6,9,10,14,15} : Finset ℕ).card+2) (4*({0,1,4,5,6,9,10,14,15} : Finset ℕ).card-7), n < m →
        3*({0,1,4,5,6,9,10,14,15} : Finset ℕ).card-1 ≤ (R (insert m (insert n ({0,1,4,5,6,9,10,14,15} : Finset ℕ)))).card := by decide +kernel


private def p3_row4 : ∀ n ∈ Icc (2*({0,1,6,7,8,9,13,14,15} : Finset ℕ).card) (4*({0,1,6,7,8,9,13,14,15} : Finset ℕ).card-7),
      ∀ m ∈ Icc (2*({0,1,6,7,8,9,13,14,15} : Finset ℕ).card+2) (4*({0,1,6,7,8,9,13,14,15} : Finset ℕ).card-7), n < m →
        3*({0,1,6,7,8,9,13,14,15} : Finset ℕ).card-1 ≤ (R (insert m (insert n ({0,1,6,7,8,9,13,14,15} : Finset ℕ)))).card := by decide +kernel

private def p3_finite :
    ∀ A ∈ p3Rows, ∀ n ∈ Icc (2*A.card) (4*A.card-7),
      ∀ m ∈ Icc (2*A.card+2) (4*A.card-7), n < m →
        3*A.card-1 ≤ (R (insert m (insert n A))).card := by
  intro A hA
  simp only [p3Rows,mem_insert,mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact p3_row1
  · exact p3_row2
  · exact p3_row3
  · exact p3_row4

private def equality_cases {A : Finset ℕ} {n m : ℕ}
    (hk : 8 ≤ A.card) (ht : Top2 A) (hR : (R A).card=3*A.card-7)
    (hn : 2*A.card ≤ n) (hm : n < m) (hmL : 2*A.card+2 ≤ m)
    (hc : A={0,1}∪Icc A.card (2*A.card-3) ∨ A ∈ p3Rows) :
    3*A.card-1 ≤ (R (insert m (insert n A))).card := by
  let L := 2*A.card-3
  have hA : ∀ x ∈ A,x ≤ L := ht.2.2
  rcases hc with he | hs
  · have htop : Icc (L-3) L⊆A := by
      intro x hx
      rw [he]
      obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx
      exact mem_union_right _ (mem_Icc.mpr ⟨by dsimp [L] at *; omega,hxu⟩)
    have h := six_from_four_top (L:=L) (n:=n) (m:=m) (by dsimp [L]; omega) hA htop
      (by dsimp [L]; omega) hm
    omega
  by_cases hm' : m ≤ 4*A.card-7
  · exact p3_finite A hs n (mem_Icc.mpr ⟨hn,by omega⟩) m (mem_Icc.mpr ⟨hmL,hm'⟩) hm
  have h := many_translates (n:=n) hA (m:=m) (by dsimp [L]; omega) (by dsimp [L]; omega)
  omega

def p3 (hp22 : P2_2) : P3 := by
  intro A a₁ a₂ n m hk h0 ht ha hgen hn hm hml
  obtain ⟨hbound,heq⟩ := hp22 A a₁ a₂ hk h0 ht ha hgen
  by_cases hR : (R A).card=3*A.card-7
  · have hf := heq hR
    exact equality_cases hk ht hR hn hm hml (by
      simp only [p3Rows,mem_insert,mem_singleton]
      exact hf)
  let L := 2*A.card-3
  let i : Fin A.card := ⟨A.card-3,by omega⟩
  let c := entry A i
  have hc : c ∈ A := entry_mem A i
  have hcnt := card_above_entry A i
  change (A.filter (c<·)).card=A.card-(i.val+1) at hcnt
  dsimp [i] at hcnt
  have hct : (A.filter (c<·)).card=2 := by omega
  have hA : ∀ x ∈ A,x ≤ L := ht.2.2
  have hp : L-1 ∈ A := by simpa only [show L-1=2*A.card-4 by dsimp [L]; omega] using ht.1
  have hLmem : L ∈ A := ht.2.1
  have hcl : c<L-1 := by
    by_contra! h
    have hsub : A.filter (c<·)⊆{L} := by
      intro x hx
      obtain ⟨hx,hcx⟩ := mem_filter.mp hx
      have := hA x hx
      exact mem_singleton.mpr (by omega)
    have hh := card_le_card hsub
    rw [hct,card_singleton] at hh
    omega
  have hsub : {L-1,L}⊆A.filter (c<·) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨hp,by omega⟩
    · exact mem_filter.mpr ⟨hLmem,by omega⟩
  have he : {L-1,L}=A.filter (c<·) := eq_of_subset_of_card_le hsub
    (by rw [card_pair (by omega),hct])
  have hthird (x : ℕ) (hx : x ∈ A) : x ≤ c ∨ x=L-1 ∨ x=L := by
    by_cases hh : x ≤ c
    · exact Or.inl hh
    right
    have hx' : x ∈ A.filter (c<·) := mem_filter.mpr ⟨hx,by omega⟩
    simpa only [←he,mem_insert,mem_singleton] using hx'
  have h := two_max_growth_five hA hthird hc hp hLmem hcl (by dsimp [L]; omega) hm
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

private def top_of_terminal_switch (hP3 : P3) {A : Finset ℕ}
    {L m a₁ a₂ s : ℕ} (hk : 10 ≤ A.card) (hN : Normal A L)
    (ha : A12 A a₁ a₂) (hGI : GenI A a₁ a₂)
    (hm : m ∈ A) (hmL : m < L) (hl : 2*A.card ≤ L+2) (hmLarge : 2*A.card ≤ m+4)
    (hs : s=A.card-3) (prev : 2*s-2 ∈ A) (h2 : atRank A s=2*s-1) :
    3*A.card-7 ≤ (R A).card := by
  let t := atRank A s
  let P := A.filter (· ≤ t)
  have ht : t ∈ A := atRank_mem (by omega)
  have h0 : 0 ∈ P := mem_filter.mpr ⟨hN.1,by omega⟩
  have hpc : P.card=s+1 := by
    have h := card_filter_add_card_filter_not (s:=A) (t < ·)
    simp only [not_lt] at h
    have hAbove : (A.filter (t < ·)).card=A.card-(s+1) := atRank_above (by omega)
    change (A.filter (t < ·)).card+P.card=A.card at h
    omega
  have hts : t=2*s-1 := h2
  have htop : Top2 P := by
    refine ⟨?_,?_,?_⟩
    · rw [hpc,show 2*(s+1)-4=2*s-2 by omega]
      exact mem_filter.mpr ⟨prev,by omega⟩
    · rw [hpc,show 2*(s+1)-3=t by omega]
      exact mem_filter.mpr ⟨ht,le_rfl⟩
    · intro x hx
      have h := (mem_filter.mp hx).2
      rw [hpc]
      omega
  have he := (A12_eq_atRank (by omega) hN.1 ha).2
  have ha₂ : a₂ ≤ t := by rw [he]; exact atRank_le_of_le (by omega) (by omega)
  obtain ⟨haP,hGI'⟩ := restrict_genI ha ha₂ hGI
  have hstep := hP3 P a₁ a₂ m L (by omega) h0 htop haP hGI'
    (by omega) hmL (by omega)
  have hSub : insert L (insert m P)⊆A := by
    intro a h
    simp only [mem_insert] at h
    rcases h with rfl | rfl | h
    · exact hN.2.1
    · exact hm
    · exact (mem_filter.mp h).1
  have h := card_le_card (R_mono hSub)
  omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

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

open OMA.S_arxiv_2402_01471

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL OMA.S_arxiv_2402_01471

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

structure P10Origin (A C : Finset ℕ) (a α : ℕ) : Prop where
  shift : C = P10Tail A (a+α)
  orig_small : A12 A a (a+α)
  orig_gen : GenI A a (a+α)
  pos : 0<α
  neq : 2*a≠a+α
  small : A12 C a (2*a)
  gen : GenA3 C a (2*a) α

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

def CritS : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (R A).card

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit : Fact CritS]

def gcd_one_of_consec {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hx1 : x + 1 ∈ A) : A.gcd id = 1 := by
  have h1 : A.gcd id ∣ x := Finset.gcd_dvd hx
  have h2 : A.gcd id ∣ x + 1 := Finset.gcd_dvd hx1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

def top2_bound {A : Finset ℕ} (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (ht : Top2 A) :
    3 * A.card - 7 ≤ (R A).card := by
  obtain ⟨h4, h3, hle⟩ := ht
  exact hcrit.out A (2 * A.card - 3) (by omega) h0 h3 hle
    (gcd_one_of_consec h4 (by rwa [show 2 * A.card - 4 + 1 = 2 * A.card - 3 by omega])) (Or.inr (by omega))

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit : Fact CritS]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in

def S2_p2_2 : ∀ A ∈ S2, ∀ a₁ ∈ A, ∀ a₂ ∈ A, 0 < a₁ → a₁ < a₂ →
    (∀ y ∈ A, y ≠ 0 → a₁ ≤ y) → (∀ y ∈ A, y ≠ 0 → y ≠ a₁ → a₂ ≤ y) →
    (∀ a ∈ A, a ≠ 0 → a ≠ a₁ → a ≠ a₂ → a ∈ R (A.erase 0)) →
    A = {0, 1, 5, 6, 7, 8, 12, 13} ∨ A = {0, 1, 5, 6, 7, 11, 12, 13} ∨
      A = {0, 1, 4, 5, 6, 9, 10, 14, 15} ∨ A = {0, 1, 6, 7, 8, 9, 13, 14, 15} := by
  decide

def mem_R_erase_of_char {A : Finset ℕ} {p : ℕ → Prop} (hA : ∀ x, x ∈ A ↔ p x) {s : ℕ}
    (hs : s ∈ R (A.erase 0)) : ∃ x y, p x ∧ p y ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + y = s := by
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_R.mp hs
  rw [mem_erase] at hx hy
  exact ⟨x, y, (hA x).mp hx.2, (hA y).mp hy.2, hx.1, hy.1, hxy, rfl⟩

def p2_2 (hinv : InvT2) : P2_2 := by
  intro A a₁ a₂ hk h0 ht h12 hgen
  have hb := top2_bound hk h0 ht
  refine ⟨hb, fun heq => ?_⟩
  obtain ⟨ha1pos, h12lt, ha1, ha2, hmin1, hmin2⟩ := h12
  have hcase := hinv A hk h0 ht heq
  set k := A.card with hkdef
  rcases hcase with ⟨m, hm1, hm3, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | ⟨hmod, hA⟩ | hS
  · have memA : ∀ x, x ∈ A ↔ (x ≤ m ∨ (m + k - 1 ≤ x ∧ x ≤ 2 * k - 3)) := by
      intro x; rw [hA]; simp only [mem_union, mem_range, mem_Icc]; omega
    have ha11 : a₁ = 1 := by
      have := hmin1 1 ((memA 1).mpr (Or.inl hm1)) (by omega); omega
    rcases Nat.lt_or_ge m 2 with hm | hm
    · left
      rw [hA, show m = 1 by omega]
      ext x; simp only [mem_union, mem_range, mem_Icc, mem_insert, mem_singleton]; omega
    · exfalso
      have ha22 : a₂ = 2 := by
        have := hmin2 2 ((memA 2).mpr (Or.inl hm)) (by omega) (by omega)
        have := (memA a₂).mp ha2; omega
      have hRθ := hgen (m + k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega⟩))
        (by omega) (by omega) (by omega)
      obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩ := mem_R_erase_of_char memA hRθ
      omega
  · exfalso
    have memA : ∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 3 = 0) ∨
        (k - 1 ≤ x ∧ x ≤ 2 * k - 3 ∧ x % 3 = (k - 1) % 3)) := by
      intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
    have ha13 : a₁ = 3 := by
      have h3 := hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
      have := (memA a₁).mp ha1; omega
    have ha26 : a₂ = 6 := by
      have h6 := hmin2 6 ((memA 6).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
      have := (memA a₂).mp ha2; omega
    have hRr := hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩))
      (by omega) (by omega) (by omega)
    obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩ := mem_R_erase_of_char memA hRr
    omega
  · exfalso
    have memA : ∀ x, x ∈ A ↔ ((x < 2 * k - 3 ∧ x % 4 = 0) ∨ (x < 2 * k - 2 ∧ x % 4 = 1)) := by
      intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter]
    have ha11 : a₁ = 1 := by
      have h1 := hmin1 1 ((memA 1).mpr (Or.inr ⟨by omega, by norm_num⟩)) (by omega); omega
    have ha24 : a₂ = 4 := by
      have h4 := hmin2 4 ((memA 4).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
      have := (memA a₂).mp ha2; omega
    have hR8 := hgen 8 ((memA 8).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega) (by omega)
    obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩ := mem_R_erase_of_char memA hR8
    omega
  · exfalso
    have memA : ∀ x, x ∈ A ↔ ((x < 2 * k - 2 ∧ x % 3 = 0) ∨
        (k - 1 ≤ x ∧ x ≤ 2 * k - 4 ∧ x % 3 = (k - 1) % 3)) := by
      intro x; rw [hA]; simp only [mem_union, mem_range, mem_filter, mem_Icc]; omega
    have ha13 : a₁ = 3 := by
      have h3 := hmin1 3 ((memA 3).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega)
      have := (memA a₁).mp ha1; omega
    have ha26 : a₂ = 6 := by
      have h6 := hmin2 6 ((memA 6).mpr (Or.inl ⟨by omega, by norm_num⟩)) (by omega) (by omega)
      have := (memA a₂).mp ha2; omega
    have hRr := hgen (k - 1) ((memA _).mpr (Or.inr ⟨le_rfl, by omega, rfl⟩))
      (by omega) (by omega) (by omega)
    obtain ⟨x, y, hx, hy, hx0, hy0, hxy, hs⟩ := mem_R_erase_of_char memA hRr
    omega
  · right
    exact S2_p2_2 A hS a₁ ha1 a₂ ha2 ha1pos h12lt hmin1 hmin2 hgen

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit : Fact CritS]

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit : Fact CritS]

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL
variable [hcrit : Fact CritS]

end OMA.FL.S2

namespace OMA.FL.B2
open Finset OMA.FL

def three_gaps_false {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ w₃ : G}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
    (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
    (AI₃ : ∀ x, x ∈ P → w₃ - x ∈ P → x + x = w₃)
    (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
    (CV₃ : ∀ x, x ∈ P ∨ w₃ - x ∈ P)
    {c₁ c₂ : G} (hc₁ : c₁ + c₁ = w₁) (hc₂ : c₂ + c₂ = w₂) : False := by
  have half_mem : ∀ {c w : G}, c + c = w → (∀ x, x ∈ P ∨ w - x ∈ P) → c ∈ P := by
    intro c w hc CV
    rcases CV c with h | h
    · exact h
    · rwa [show w - c = c by rw [← hc]; abel] at h
  have hc₁P := half_mem hc₁ CV₁
  have n2 : w₂ - c₁ ∉ P := fun h => h12 (by rw [← hc₁, AI₂ c₁ hc₁P h])
  have n3 : w₃ - c₁ ∉ P := fun h => h13 (by rw [← hc₁, AI₃ c₁ hc₁P h])
  have y3 : w₃ - (w₂ - c₁) ∈ P := (CV₃ _).resolve_left n2
  have y2 : w₂ - (w₃ - c₁) ∈ P := (CV₂ _).resolve_left n3
  have e1 : w₁ - (w₃ - (w₂ - c₁)) = w₂ - (w₃ - c₁) := by rw [← hc₁]; abel
  have h2 := AI₁ _ y3 (by rw [e1]; exact y2)
  have ht : (w₃ - w₂) + (w₃ - w₂) = 0 := by
    have : (w₃ - (w₂ - c₁)) + (w₃ - (w₂ - c₁)) - (c₁ + c₁) = (w₃ - w₂) + (w₃ - w₂) := by abel
    rw [← this, h2, hc₁, sub_self]
  have hc₂P := half_mem hc₂ CV₂
  have hc₂t : c₂ + (w₃ - w₂) ∈ P := by
    rcases CV₂ (c₂ + (w₃ - w₂)) with h | h
    · exact h
    · have : w₂ - (c₂ + (w₃ - w₂)) = c₂ + (w₃ - w₂) := by
        rw [← sub_eq_zero, show w₂ - (c₂ + (w₃ - w₂)) - (c₂ + (w₃ - w₂)) =
          (w₂ - (c₂ + c₂)) - ((w₃ - w₂) + (w₃ - w₂)) by abel, hc₂, ht]
        abel
      rwa [this] at h
  have e3 : w₃ - c₂ = c₂ + (w₃ - w₂) := by rw [← sub_eq_zero, show w₃ - c₂ - (c₂ + (w₃ - w₂)) = w₂ - (c₂ + c₂) by abel, hc₂, sub_self]
  have := AI₃ c₂ hc₂P (by rw [e3]; exact hc₂t)
  exact h23 (by rw [← hc₂, this])

def zmod_two_torsion {l : ℕ} [NeZero l] (z : ZMod l) (hz : z + z = 0) :
    z.val = 0 ∨ 2 * z.val = l := by
  have hlt := ZMod.val_lt z
  have h := congrArg ZMod.val hz
  rw [ZMod.val_add, ZMod.val_zero] at h
  have hd : l ∣ z.val + z.val := Nat.dvd_of_mod_eq_zero h
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra hge
    push Not at hge
    have : l * 2 ≤ l * c := Nat.mul_le_mul_left l hge
    omega
  interval_cases c <;> omega

def card_halves_le {l : ℕ} [NeZero l] (w : ZMod l) :
    (univ.filter (fun x : ZMod l => x + x = w)).card ≤ (if l % 2 = 0 then 2 else 1) := by
  set F := univ.filter (fun x : ZMod l => x + x = w)
  rcases F.eq_empty_or_nonempty with hF | ⟨x₀, hx₀⟩
  · rw [hF]; split_ifs <;> simp
  · have hx₀' : x₀ + x₀ = w := (mem_filter.mp hx₀).2
    have hsub : F ⊆ (if l % 2 = 0 then ({x₀, x₀ + ((l / 2 : ℕ) : ZMod l)} : Finset (ZMod l))
        else {x₀}) := by
      intro y hy
      have hy' : y + y = w := (mem_filter.mp hy).2
      have htor : (y - x₀) + (y - x₀) = 0 := by
        rw [show (y - x₀) + (y - x₀) = (y + y) - (x₀ + x₀) by abel, hy', hx₀', sub_self]
      have hval : (y - x₀) = ((y - x₀).val : ZMod l) := (ZMod.natCast_zmod_val _).symm
      rcases zmod_two_torsion _ htor with h0 | h2
      · have : y - x₀ = 0 := by rw [hval, h0, Nat.cast_zero]
        have hy0 : y = x₀ := sub_eq_zero.mp this
        split_ifs <;> simp [hy0]
      · have hev : l % 2 = 0 := by omega
        have hl2 : (y - x₀).val = l / 2 := by omega
        have : y = x₀ + ((l / 2 : ℕ) : ZMod l) := by
          rw [← hl2, ZMod.natCast_zmod_val]; abel
        simp [hev, this]
    refine (card_le_card hsub).trans ?_
    split_ifs
    · exact card_le_two
    · simp

def Wset (A : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter (fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)

def Pmod (A : Finset ℕ) (l : ℕ) : Finset (ZMod l) := A.image (fun a : ℕ => (a : ZMod l))

section
variable {A : Finset ℕ} {l : ℕ}

def mem_Wset {w : ℕ} : w ∈ Wset A l ↔ w < l ∧ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A := by
  simp [Wset]

def gap_AI [NeZero l] (hA : ∀ a ∈ A, a ≤ l) {w : ℕ} (hw : w ∈ Wset A l) :
    ∀ x : ZMod l, x ∈ Pmod A l → (w : ZMod l) - x ∈ Pmod A l → x + x = w := by
  obtain ⟨hwl, hwA, hwR, hwR'⟩ := mem_Wset.mp hw
  intro x hx hy
  simp only [Pmod, mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hbw⟩ := hy
  have hsum : ((a + b : ℕ) : ZMod l) = (w : ZMod l) := by push_cast; rw [hbw]; ring
  by_cases hab : a = b
  · subst hab; rw [← hsum]; push_cast; ring
  · exfalso
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hwl] at hsum
    have hal := hA a ha; have hbl := hA b hb
    have hlt : a + b < 2 * l := by omega
    have hq : (a + b) / l < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by have := NeZero.ne l; omega)]; omega
    have hdm := Nat.div_add_mod (a + b) l
    have hR : a + b ∈ R A := mem_R.mpr ⟨a, ha, b, hb, hab, rfl⟩
    interval_cases hqv : (a + b) / l
    · apply hwR; rw [show w = a + b by rw [hsum] at hdm; omega]; exact hR
    · apply hwR'; rw [show w + l = a + b by rw [hsum] at hdm; omega]; exact hR

def card_Pmod_ge [NeZero l] (hA : ∀ a ∈ A, a ≤ l) : A.card - 1 ≤ (Pmod A l).card := by
  have hsub : (A.erase l).image (fun a : ℕ => (a : ZMod l)) ⊆ Pmod A l :=
    image_subset_image (erase_subset _ _)
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod l)) ↑(A.erase l) := by
    intro a ha b hb h
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at ha hb
    have ha' : a < l := lt_of_le_of_ne (hA a ha.1) ha.2
    have hb' : b < l := lt_of_le_of_ne (hA b hb.1) hb.2
    simp only at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
    exact h
  have := card_le_card hsub
  rw [card_image_of_injOn hinj] at this
  have := card_erase_le (s := A) (a := l)
  have h2 : (A.erase l).card ≥ A.card - 1 := by
    rw [card_erase_eq_ite]; split_ifs <;> omega
  omega

def gap_CV_half [NeZero l] (hA : ∀ a ∈ A, a ≤ l) (hl : l + 3 ≤ 2 * A.card)
    {w : ℕ} (hw : w ∈ Wset A l) :
    (∀ x : ZMod l, x ∈ Pmod A l ∨ (w : ZMod l) - x ∈ Pmod A l) ∧
      ∃ c ∈ Pmod A l, c + c = (w : ZMod l) := by
  set P := Pmod A l
  set Q := P.image (fun x => (w : ZMod l) - x)
  set F := univ.filter (fun x : ZMod l => x + x = (w : ZMod l))
  have hQ : Q.card = P.card := card_image_of_injective _ (fun x y h => by simpa using h)
  have hPQ : P ∩ Q ⊆ F := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx.2
    rw [mem_filter]
    refine ⟨mem_univ _, gap_AI hA hw x hx.1 ?_⟩
    rw [← hyx, sub_sub_cancel]; exact hy
  have hU : (P ∪ Q).card ≤ l := by
    have := card_le_univ (P ∪ Q); rwa [ZMod.card] at this
  have hIE := card_union_add_card_inter P Q
  have hF : F.card ≤ (if l % 2 = 0 then 2 else 1) := card_halves_le (w : ZMod l)
  have hPc : A.card - 1 ≤ P.card := card_Pmod_ge hA
  have hFc := card_le_card hPQ
  have hcov : (P ∪ Q).card = l := by
    clear_value P Q F
    split_ifs at hF with hpar <;> omega
  refine ⟨?_, ?_⟩
  · intro x
    have hfull : P ∪ Q = univ := by
      apply eq_univ_of_card; rw [hcov, ZMod.card]
    have hx : x ∈ P ∪ Q := by rw [hfull]; exact mem_univ x
    rcases mem_union.mp hx with h | h
    · exact Or.inl h
    · right
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      rwa [sub_sub_cancel]
  · have hne : (P ∩ Q).Nonempty := by
      rw [← card_pos]; clear_value P Q F; split_ifs at hF <;> omega
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_inter.mp hx).1, (mem_filter.mp (hPQ hx)).2⟩

def Wset_card_le_two (hA : ∀ a ∈ A, a ≤ l) (hl0 : 0 < l) (hl : l + 3 ≤ 2 * A.card) :
    (Wset A l).card ≤ 2 := by
  have : NeZero l := ⟨by omega⟩
  by_contra hc
  push Not at hc
  obtain ⟨w₁, w₂, w₃, h1, h2, h3, h12, h13, h23⟩ := two_lt_card_iff.mp hc
  have cast_ne : ∀ {u v : ℕ}, u ∈ Wset A l → v ∈ Wset A l → u ≠ v → (u : ZMod l) ≠ v := by
    intro u v hu hv huv h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp hu).1,
      Nat.mod_eq_of_lt (mem_Wset.mp hv).1] at h
    exact huv h
  obtain ⟨cv1, c1, -, hc1⟩ := gap_CV_half hA hl h1
  obtain ⟨cv2, c2, -, hc2⟩ := gap_CV_half hA hl h2
  obtain ⟨cv3, -⟩ := gap_CV_half hA hl h3
  exact three_gaps_false (↑(Pmod A l) : Set (ZMod l)) (cast_ne h1 h2 h12) (cast_ne h1 h3 h13)
    (cast_ne h2 h3 h23) (gap_AI hA h1) (gap_AI hA h2) (gap_AI hA h3) cv1 cv2 cv3 hc1 hc2

end

end OMA.FL.B2

namespace OMA.FL.B2
open Finset OMA.FL

section
variable {A : Finset ℕ} {l : ℕ}

end

end OMA.FL.B2
namespace OMA.FL.S2
open Finset OMA.FL.B2

end OMA.FL.S2
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL.B2

end OMA.FL.S2
namespace OMA.FL

open Finset

def localEqualityShape (A : Finset ℕ) : Prop :=
  6 ≤ A.card ∧
      ((A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (3 ∣ ·) ∪
          (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
       (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (3 ∣ ·) ∪
          (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

instance (A : Finset ℕ) : Decidable (localEqualityShape A) := by
  unfold localEqualityShape
  infer_instance

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL.B2

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL.B2

variable {A : Finset ℕ} {L u : ℕ}

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL

open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL
open Finset B2

private def cast_mem_Pmod {A : Finset ℕ} {l : ℕ} [NeZero l]
    (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) {x : ℕ} (hx : x < l) :
    (x : ZMod l) ∈ Pmod A l ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx] at he
    by_cases hl : a = l
    · subst a
      have hx0 : x = 0 := by simpa using he.symm
      simpa [hx0] using h0
    · have hal := lt_of_le_of_ne (hA a ha) hl
      rw [Nat.mod_eq_of_lt hal] at he
      simpa [← he] using ha
  · intro h
    exact mem_image.mpr ⟨x,h,rfl⟩

def even_gap_pair {A : Finset ℕ} {l w x y : ℕ}
    (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l+4=2*A.card) (hw : w ∈ Wset A l)
    (hx : x ≤ l) (hy : y ≤ l) (hs : x+y=w ∨ x+y=w+l) :
    (x ∈ A ∨ y ∈ A) ∧ (x ∈ A → y ∈ A → x=y) := by
  obtain ⟨hwl,hwA,hwR,hwR'⟩ := mem_Wset.mp hw
  have hlo : 0<l := by omega
  letI : NeZero l := ⟨by omega⟩
  have hcast (t : ℕ) (ht : t ≤ l) :
      (t : ZMod l) ∈ Pmod A l ↔ t ∈ A := by
    by_cases h : t=l
    · subst t
      have hz : (0 : ZMod l) ∈ Pmod A l := by
        simpa using (cast_mem_Pmod hA h0 (x:=0) hlo).mpr h0
      simp [hl,hz]
    · exact cast_mem_Pmod hA h0 (lt_of_le_of_ne ht h)
  have hsum : (w : ZMod l)-(x : ZMod l)=(y : ZMod l) := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Nat.cast_add, add_comm y x]
    rcases hs with h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · rcases (gap_CV_half hA (by omega) hw).1 (x : ZMod l) with h | h
    · exact Or.inl ((hcast x hx).mp h)
    · exact Or.inr ((hcast y hy).mp (hsum ▸ h))
  · intro hxA hyA
    by_contra hxy
    have hR := mem_R.mpr ⟨x,hxA,y,hyA,hxy,rfl⟩
    rcases hs with h | h
    · exact hwR (h ▸ hR)
    · exact hwR' (h ▸ hR)

end OMA.FL
namespace OMA.FL
open Finset B2

structure InvEvenCtx (A : Finset ℕ) (l : ℕ) : Prop where
  big : 8 ≤ A.card
  len : l+4=2*A.card
  zero : 0 ∈ A
  one : 1 ∈ A
  two : 2 ∈ A
  top : l ∈ A
  bounded : ∀ x ∈ A, x ≤ l
  eqR : (R A).card=3*A.card-7

namespace InvEvenCtx
variable {A : Finset ℕ} {l : ℕ} (H : InvEvenCtx A l)
include H

def pair {w x y : ℕ} (hw : w ∈ Wset A l) (hx : x ≤ l) (hy : y ≤ l)
    (hs : x+y=w ∨ x+y=w+l) :
    (x ∈ A ∨ y ∈ A) ∧ (x ∈ A → y ∈ A → x=y) :=
  even_gap_pair H.bounded H.zero H.top H.len hw hx hy hs

end InvEvenCtx
end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

end OMA.FL.S2

namespace OMA.FL.S2
open Finset OMA.FL

end OMA.FL.S2
namespace OMA.FL
open Finset

def T3_oddPattern (l d m v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
    ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))

end OMA.FL

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

def gapSet (A : Finset ℕ) (l : ℕ) : Finset ℕ :=
  (range l).filter fun w => w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A

def two_gap_stmt : Prop := ∀ (A : Finset ℕ) (l : ℕ), 5 ≤ A.card → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → l + 3 ≤ 2 * A.card → (gapSet A l).card ≤ 2 

def two_gap_decomp_stmt : Prop := ∀ (A : Finset ℕ) (l : ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    l + 3 = 2 * A.card → (gapSet A l).card = 2 →
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) 

end OMA.FL
namespace OMA.FL
open Finset

def T3_ends (l e a b : ℕ) : Finset ℕ :=
  (range (a + 1)).image (· * e) ∪ (range (b + 1)).image (l - · * e)

def T3_mem_ends {l e a b x : ℕ} :
    x ∈ T3_ends l e a b ↔ (∃ i ≤ a, x = i * e) ∨ (∃ i ≤ b, x = l - i * e) := by
  simp only [T3_ends, mem_union, mem_image, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

def T3_no_double (A : Finset ℕ) (l : ℕ) : Prop :=
  ∀ w < l, w ∉ A → w ∈ R A → w + l ∉ R A

def T3_full_class_zero {A : Finset ℕ} {l c t : ℕ} (hl : 27 ≤ l) (hl3 : l % 3 = 0)
    (hc : c < 3) (hct : c ≠ t) (h₀ : 0 ∈ A)
    (honly : ∀ x ∈ A, x % 3 = c ∨ x % 3 = t)
    (hfull : ∀ x < l, x % 3 = c → x ∈ A) (hdbl : T3_no_double A l) : c = 0 := by
  by_contra h
  have ht : t = 0 := by
    have h0 := honly 0 h₀
    omega
  interval_cases c
  · exact h rfl
  · have h5 : 5 ∉ A := fun hx ↦ by have := honly 5 hx; omega
    have h1 := hfull 1 (by omega) (by decide)
    have h4 := hfull 4 (by omega) (by decide)
    have h7 := hfull 7 (by omega) (by decide)
    have he := hfull (l - 2) (by omega) (by omega)
    have hz : 5 ∈ R A := mem_R.mpr ⟨1, h1, 4, h4, by decide, by decide⟩
    exact hdbl 5 (by omega) h5 hz (mem_R.mpr ⟨7, h7, l - 2, he, by omega, by omega⟩)
  · have h7 : 7 ∉ A := fun hx ↦ by have := honly 7 hx; omega
    have h2 := hfull 2 (by omega) (by decide)
    have h5 := hfull 5 (by omega) (by decide)
    have h8 := hfull 8 (by omega) (by decide)
    have he := hfull (l - 1) (by omega) (by omega)
    have hz : 7 ∈ R A := mem_R.mpr ⟨2, h2, 5, h5, by decide, by decide⟩
    exact hdbl 7 (by omega) h7 hz (mem_R.mpr ⟨8, h8, l - 1, he, by omega, by omega⟩)

end OMA.FL
namespace OMA.FL
open Finset

structure T3FiberCtx (A : Finset ℕ) (l m : ℕ) (U : Finset ℕ) (t : ℕ) : Prop where
  mpos : 0 < m
  multiple : m ∣ l
  lower : 3 * m ≤ l
  tlt : t < m
  texcluded : t ∉ U
  ul : U ⊆ range m
  full : ∀ x < l, x % m ∈ U → x ∈ A
  only : ∀ x ∈ A, x < l → x % m ∈ U ∨ x % m = t
  bound : ∀ x ∈ A, x ≤ l
  pair : ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x % m = t ∧ y % m = t
  covered : ∀ w < l, w % m ≠ (t + t) % m → w ∈ A ∨ w ∈ R A ∨ w + l ∈ R A
  nodouble : T3_no_double A l

namespace T3FiberCtx

variable {A : Finset ℕ} {l m : ℕ} {U : Finset ℕ} {t : ℕ}

private def lift_full (H : T3FiberCtx A l m U t) {u j : ℕ}
    (hu : u ∈ U) (hj : m ∣ j) (hb : u + j < l) : u + j ∈ A := by
  apply H.full _ hb
  have h : u + j ≡ u [MOD m] := Nat.add_modEq_left_iff.mpr hj
  have hr : (u+j) % m = u := (show (u+j) % m = u % m from h).trans
    (Nat.mod_eq_of_lt (mem_range.mp (H.ul hu)))
  rwa [hr]

private def nonmem_of_residue (H : T3FiberCtx A l m U t) {x : ℕ}
    (hxl : x < l) (hxU : x % m ∉ U) (hxt : x % m ≠ t) : x ∉ A := by
  intro hx
  exact (H.only x hx hxl).elim hxU hxt

def cross_residues (H : T3FiberCtx A l m U t) {u v : ℕ}
    (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) : (u + v) % m ∈ U ∨ (u + v) % m = t := by
  have hul := mem_range.mp (H.ul hu)
  have hvl := mem_range.mp (H.ul hv)
  have hl := H.lower
  have huv : u+v < l := by omega
  by_contra! h
  have huA := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have hvA := H.full v (by omega) (by rwa [Nat.mod_eq_of_lt hvl])
  have h₁ := H.lift_full hu (dvd_refl m) (by omega : u+m < l)
  have h₂ := H.lift_full hv (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega : v+(l-m) < l)
  have hdiff : u+m ≠ v+(l-m) := by omega
  exact H.nodouble (u+v) huv (H.nonmem_of_residue huv h.1 h.2)
    (mem_R.mpr ⟨u,huA,v,hvA,hne,rfl⟩) (mem_R.mpr ⟨_,h₁,_,h₂,hdiff,by omega⟩)

def cross_thin (H : T3FiberCtx A l m U t) {u : ℕ}
    (hu : u ∈ U) : (u+t) % m ∈ U ∨ (u+t) % m = t := by
  obtain ⟨x,hx,y,hy,hxy,hyl,hxr,hyr⟩ := H.pair
  have hul := mem_range.mp (H.ul hu)
  have hl := H.lower
  have hm := H.mpos
  have hmod : x ≡ y [MOD m] := hxr.trans hyr.symm
  have hdiv := hmod.dvd'
  have hgap : m ≤ y-x := Nat.le_of_dvd (by omega) hdiv
  have hs : u+x < l := by omega
  have hres : (u+x)%m = (u+t)%m := by
    have hxt : x ≡ t [MOD m] := hxr.trans (Nat.mod_eq_of_lt H.tlt).symm
    exact (Nat.ModEq.refl u).add hxt
  by_contra! h
  have hn : u+x ∉ A := H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
  have huA := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have hi := H.lift_full hu (Nat.dvd_sub H.multiple hdiv)
    (by omega : u+(l-(y-x)) < l)
  have hu_ne : u ≠ x := by
    intro eq
    have h' : u = t := by
      rw [← eq, Nat.mod_eq_of_lt hul] at hxr
      exact hxr
    exact H.texcluded (h' ▸ hu)
  have hi_ne : u+(l-(y-x)) ≠ y := by
    intro he
    have r : (u+(l-(y-x)))%m = u := by
      have hh : u+(l-(y-x)) ≡ u [MOD m] := Nat.add_modEq_left_iff.mpr (Nat.dvd_sub H.multiple hdiv)
      exact (show (u+(l-(y-x)))%m = u%m from hh).trans (Nat.mod_eq_of_lt hul)
    rw [he, hyr] at r
    exact H.texcluded (r.symm ▸ hu)
  exact H.nodouble (u+x) hs hn (mem_R.mpr ⟨u,huA,x,hx,hu_ne,rfl⟩)
    (mem_R.mpr ⟨_,hi,y,hy,hi_ne,by omega⟩)

def double_residues (H : T3FiberCtx A l m U t) (h5 : 5 * m ≤ l) {u : ℕ}
    (hu : u ∈ U) : (u+u) % m ∈ U ∨ (u+u) % m = t := by
  have hul := mem_range.mp (H.ul hu)
  have hm := H.mpos
  have hs : u+u+m < l := by omega
  have hres : (u+u+m) % m = (u+u) % m := Nat.add_modEq_left_iff.mpr (dvd_refl _)
  by_contra! h
  have hn := H.nonmem_of_residue hs (hres ▸ h.1) (hres ▸ h.2)
  have h₀ := H.full u (by omega) (by rwa [Nat.mod_eq_of_lt hul])
  have h₁ := H.lift_full hu (dvd_refl m) (by omega : u+m < l)
  have h₂ := H.lift_full hu (dvd_mul_left m 2) (by omega : u+2*m < l)
  have h₃ := H.lift_full hu (Nat.dvd_sub H.multiple (dvd_refl m)) (by omega : u+(l-m) < l)
  exact H.nodouble (u+u+m) hs hn (mem_R.mpr ⟨_,h₀,_,h₁,by omega,by omega⟩)
    (mem_R.mpr ⟨_,h₂,_,h₃,by omega,by omega⟩)

def diagonal_cover (H : T3FiberCtx A l m U t) {w : ℕ}
    (hwl : w < m) (hwU : w ∉ U) (hwt : w ≠ t) (hw2t : w ≠ (t+t)%m) :
    ∃ u ∈ U, (u+u)%m = w := by
  have hl := H.lower
  have hwmod := Nat.mod_eq_of_lt hwl
  have hwl' : w < l := by omega
  have hc := H.covered w hwl' (by rwa [hwmod])
  have hnot : w ∉ A := H.nonmem_of_residue hwl' (hwmod.symm ▸ hwU) (hwmod.symm ▸ hwt)
  have hs : ∃ s ∈ R A, s % m = w := by
    rcases hc with h | h | h
    · exact (hnot h).elim
    · exact ⟨w,h,hwmod⟩
    · refine ⟨w+l,h,?_⟩
      exact (show (w+l)%m=w%m from Nat.add_modEq_left_iff.mpr H.multiple).trans hwmod
  obtain ⟨s,hs,hsm⟩ := hs
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_R.mp hs
  have hx' := H.bound x hx
  have hy' := H.bound y hy
  have hxlt : x < l := by
    by_contra! h
    have hxEq : x=l := by omega
    have hyl : y < l := by omega
    have hm0 : (l+y)%m=y%m := Nat.add_modEq_right_iff.mpr H.multiple
    rw [hxEq,hm0] at hsm
    exact (H.only y hy hyl).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
  have hylt : y < l := by
    by_contra! h
    have hyEq : y=l := by omega
    have hm0 : (x+l)%m=x%m := Nat.add_modEq_left_iff.mpr H.multiple
    rw [hyEq,hm0] at hsm
    exact (H.only x hx hxlt).elim (fun e ↦ hwU (hsm ▸ e)) (fun e ↦ hwt (hsm.symm.trans e))
  have he : (x%m+y%m)%m=w := by rw [← Nat.add_mod, hsm]
  rcases H.only x hx hxlt with hxU | hxt <;> rcases H.only y hy hylt with hyU | hyt
  · by_cases hh : x%m=y%m
    · exact ⟨_,hxU,by rwa [← hh] at he⟩
    · exact ((H.cross_residues hxU hyU hh).elim (fun h ↦ hwU (he ▸ h))
        (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hyt] at he
    exact ((H.cross_thin hxU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hxt,add_comm] at he
    exact ((H.cross_thin hyU).elim (fun h ↦ hwU (he ▸ h)) (fun h ↦ hwt (he.symm.trans h))).elim
  · rw [hxt,hyt] at he
    exact (hw2t he.symm).elim

def ratio_lt_five (H : T3FiberCtx A l m U t) (hm : 5 ≤ m)
    (hU : U.card = (m-1)/2) : l < 5*m := by
  by_contra! h
  let E := U ∪ {t,(t+t)%m}
  have hcard : E.card < m := by
    have hle : E.card ≤ U.card + 2 := by
      refine (card_union_le ..).trans (add_le_add_right ?_ _)
      exact (card_insert_le ..).trans (by simp)
    omega
  have hnot : ¬ range m ⊆ E := by
    intro hsub
    have hh := card_le_card hsub
    rw [card_range] at hh
    omega
  obtain ⟨w,hw,hwE⟩ := not_subset.mp hnot
  simp only [E,mem_union,mem_insert,mem_singleton,not_or] at hwE
  obtain ⟨u,hu,rfl⟩ := H.diagonal_cover (mem_range.mp hw) hwE.1 hwE.2.1 hwE.2.2
  exact (H.double_residues h hu).elim hwE.1 hwE.2.1

end T3FiberCtx
end OMA.FL
namespace OMA.FL

open Finset

def T3_residue_classes_small {m : ℕ} [NeZero m] (hm : Odd m)
    (U : Finset (ZMod m)) {v : ZMod m} (hv : v ≠ 0)
    (hshift : ∀ u ∈ U, u ≠ 0 → u + v ∈ U)
    (hdouble : ∀ u ∈ U, u ≠ 0 → u + u ∉ U)
    (hadd : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → u + w ∈ U ∨ u + w = v) :
    U.card ≤ 2 := by
  classical
  let H : AddSubgroup (ZMod m) := AddSubgroup.zmultiples v
  have hvH : v ∈ H := AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
  have hnH (j : ℕ) : j • v ∈ H := H.nsmul_mem hvH j
  have hperiod (x : ZMod m) : m • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have fwd {x : ZMod m} (hx : x ∈ U) (n : ℕ)
      (havoid : ∀ i < n, x + i • v ≠ 0) : x + n • v ∈ U := by
    induction n with
    | zero => simpa using hx
    | succ i ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hshift _ (ih (fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)))
        (havoid i (Nat.lt_succ_self i))
  have avoids {x : ZMod m} (hx : x ∉ H) (j : ℕ) : x + j • v ≠ 0 := by
    intro h
    apply hx
    have hn := H.neg_mem (hnH j)
    convert hn using 1
    exact eq_neg_of_add_eq_zero_left h
  have backwards {x : ZMod m} (hx : x ∉ H) (hnext : x + v ∈ U) : x ∈ U := by
    have hnext' : x + v ∉ H := fun h ↦ hx (by simpa using H.sub_mem h hvH)
    have hf := fwd hnext (m - 1) (fun j _ ↦ avoids hnext' j)
    have hsum : v + (m - 1) • v = 0 := by
      rw [← succ_nsmul', show m - 1 + 1 = m by have := NeZero.ne m; omega, hperiod]
    rw [add_assoc, hsum, add_zero] at hf
    exact hf
  have half_in {x : ZMod m} (hx : x + x ∈ H) : x ∈ H := by
    obtain ⟨r, hr⟩ := hm
    have hm' : m = r + r + 1 := by omega
    have hp : (r + r + 1) • x = 0 := (congrArg (fun t : ℕ ↦ t • x) hm').symm.trans (hperiod x)
    rw [add_nsmul, add_nsmul, one_nsmul] at hp
    have haux : x = -(r • (x + x)) := by
      rw [nsmul_add]
      exact eq_neg_of_add_eq_zero_right hp
    rw [haux]
    exact H.neg_mem (H.nsmul_mem hx r)
  have hinside : ∀ u ∈ U, u ∈ H := by
    intro u hu
    by_contra huH
    have hu0 : u ≠ 0 := by intro h; exact huH (h ▸ H.zero_mem)
    have hu2H : u + u ∉ H := fun h ↦ huH (half_in h)
    have huneq : u ≠ u + v := by
      intro h
      apply hv
      exact add_left_cancel (h.symm.trans (add_zero u).symm)
    have hsum := hadd u hu (u + v) (hshift u hu hu0) huneq
    rw [← add_assoc] at hsum
    rcases hsum with hs | hs
    · exact hdouble u hu hu0 (backwards hu2H hs)
    · apply hu2H
      have he : u + u = 0 := add_right_cancel (hs.trans (zero_add v).symm)
      exact he ▸ H.zero_mem
  have hreach {x : ZMod m} (hx : x ∈ H) : ∃ j : ℕ, x + j • v = 0 := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    refine ⟨((-z : ℤ) : ZMod m).val, ?_⟩
    rw [← hz, zsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, Int.cast_neg, neg_mul,
      add_neg_cancel]
  have hsub : U ⊆ ({0, -v} : Finset (ZMod m)) := by
    intro x hx
    let j := Nat.find (hreach (hinside x hx))
    have hj : x + j • v = 0 := Nat.find_spec (hreach (hinside x hx))
    by_cases hj' : j < 2
    · have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with h | h
      · simp only [h, zero_nsmul, add_zero] at hj
        simp [hj]
      · simp only [h, one_nsmul] at hj
        simp [eq_neg_of_add_eq_zero_left hj]
    · have hav : ∀ i < j, x + i • v ≠ 0 := fun i hi h ↦
        (not_le_of_gt hi) (Nat.find_min' (hreach (hinside x hx)) h)
      have h1 := fwd hx (j - 1) (fun i hi ↦ hav i (by omega))
      have h2 := fwd hx (j - 2) (fun i hi ↦ hav i (by omega))
      have hj1 : x + (j - 1) • v = -v := by
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc, ← succ_nsmul, show j - 1 + 1 = j by omega, hj]
      have hj2 : x + (j - 2) • v = -v + -v := by
        rw [← neg_add]
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc, ← two_nsmul, ← add_nsmul, show j - 2 + 2 = j by omega, hj]
      rw [hj1] at h1
      rw [hj2] at h2
      exact (hdouble (-v) h1 (neg_ne_zero.mpr hv) h2).elim
  exact (card_le_card hsub).trans (card_insert_le .. |>.trans (by simp))

end OMA.FL
namespace OMA.FL
open Finset

namespace T3FiberCtx
variable {A : Finset ℕ} {l m : ℕ} {U : Finset ℕ} {t : ℕ}

private def mod_two_cases {m x : ℕ} (hx : x < 2*m) :
    x % m = x ∨ x % m + m = x := by
  by_cases h : x < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

def card_full_le_two (H : T3FiberCtx A l m U t) (hm : Odd m) (h₀ : 0 ∈ U)
    (ht : 0 < t) (h2t : (t+t)%m ∉ U) (hU : U.card = (m-1)/2) : U.card ≤ 2 := by
  let t₂ := (t+t)%m
  let E := insert t (insert t₂ U)
  let D := range m \ E
  let P := (U.erase 0).image (fun u ↦ (u+u)%m)
  have hmp := H.mpos
  have htm := H.tlt
  have ht₂ : t₂ < m := Nat.mod_lt _ hmp
  have htt : t ≠ t₂ := by
    have h := mod_two_cases (m := m) (x := t+t) (by omega)
    change t₂ = t + t ∨ t₂ + m = t + t at h
    omega
  have hE : E ⊆ range m := by
    intro u hu
    simp only [E, mem_insert] at hu
    rcases hu with rfl | rfl | hu
    · exact mem_range.mpr htm
    · exact mem_range.mpr ht₂
    · exact H.ul hu
  have hEc : E.card = U.card + 2 := by
    dsimp [E]
    rw [card_insert_of_notMem, card_insert_of_notMem h2t]
    simp [mem_insert, htt, H.texcluded]
  have hDc : D.card = U.card - 1 := by
    dsimp [D]
    rw [card_sdiff_of_subset hE, card_range, hEc]
    obtain ⟨r,hr⟩ := hm
    omega
  have hP : P.card = U.card - 1 := by
    dsimp [P]
    rw [card_image_of_injOn, card_erase_of_mem h₀]
    intro x hx y hy e
    have hx' := mem_range.mp (H.ul (mem_of_mem_erase hx))
    have hy' := mem_range.mp (H.ul (mem_of_mem_erase hy))
    have ex := mod_two_cases (m := m) (x := x+x) (by omega)
    have ey := mod_two_cases (m := m) (x := y+y) (by omega)
    change (x+x)%m = (y+y)%m at e
    obtain ⟨r,hr⟩ := hm
    omega
  have hDsub : D ⊆ P := by
    intro w hw
    obtain ⟨hwl,hwn⟩ := mem_sdiff.mp hw
    simp only [E, mem_insert, not_or] at hwn
    obtain ⟨u,hu,he⟩ := H.diagonal_cover (mem_range.mp hwl) hwn.2.2 hwn.1 hwn.2.1
    have hu0 : u ≠ 0 := by
      intro e
      subst u
      have hw0 : w = 0 := by simpa using he.symm
      exact hwn.2.2 (hw0 ▸ h₀)
    exact mem_image.mpr ⟨u, mem_erase.mpr ⟨hu0,hu⟩, he⟩
  have hDP : D = P := eq_of_subset_of_card_le hDsub (by omega)
  have hnot (u : ℕ) (hu : u ∈ U) (hu0 : u ≠ 0) : (u+u)%m ∉ U := by
    have hp : (u+u)%m ∈ P := mem_image.mpr ⟨u,mem_erase.mpr ⟨hu0,hu⟩,rfl⟩
    rw [← hDP] at hp
    have hh := (mem_sdiff.mp hp).2
    simp only [E, mem_insert, not_or] at hh
    exact hh.2.2
  let : NeZero m := ⟨by omega⟩
  let V := U.image (Nat.cast : ℕ → ZMod m)
  let v : ZMod m := t
  have hv : v ≠ 0 := by
    intro hv0
    have := congrArg ZMod.val hv0
    change (t : ZMod m).val = (0 : ZMod m).val at this
    rw [ZMod.val_natCast_of_lt htm, ZMod.val_zero] at this
    omega
  have hV (z : ZMod m) : z ∈ V ↔ z.val ∈ U := by
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (H.ul hu))]
    · intro h
      exact mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val z⟩
  have valadd (x y : ZMod m) : (x+y).val = (x.val+y.val)%m := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hvval : v.val = t := ZMod.val_natCast_of_lt htm
  have hshift : ∀ u ∈ V, u ≠ 0 → u + v ∈ V := by
    intro u hu hu0
    have hui := (hV u).mp hu
    have hult := mem_range.mp (H.ul hui)
    have hp : u.val ≠ 0 := by
      intro h
      apply hu0
      have := ZMod.natCast_zmod_val u
      simp [h] at this
      exact this.symm
    apply (hV (u+v)).mpr
    rw [valadd, hvval]
    rcases H.cross_thin hui with h | h
    · exact h
    · have hcases := mod_two_cases (m := m) (x := u.val+t) (by omega)
      omega
  have hdouble : ∀ u ∈ V, u ≠ 0 → u + u ∉ V := by
    intro u hu hu0 ht'
    have huval : u.val ≠ 0 := by
      intro he
      apply hu0
      have := ZMod.natCast_zmod_val u
      simp [he] at this
      exact this.symm
    have := (hV (u+u)).mp ht'
    rw [valadd] at this
    exact hnot _ ((hV u).1 hu) huval this
  have hadd : ∀ u ∈ V, ∀ w ∈ V, u ≠ w → u+w ∈ V ∨ u+w = v := by
    intro u hu w hw hne
    have hneval : u.val ≠ w.val := by
      intro h
      apply hne
      simpa using congrArg (Nat.cast : ℕ → ZMod m) h
    rcases H.cross_residues ((hV u).1 hu) ((hV w).1 hw) hneval with h | h
    · exact Or.inl ((hV _).2 (by rwa [valadd]))
    · right
      have hh : (u+w).val = v.val := by rw [valadd, hvval, h]
      simpa using congrArg (Nat.cast : ℕ → ZMod m) hh
  have hvc : V.card = U.card := by
    dsimp [V]
    apply card_image_of_injOn
    intro x hx y hy h
    have h₁ := mem_range.mp (H.ul hx)
    have h₂ := mem_range.mp (H.ul hy)
    exact (ZMod.val_natCast_of_lt h₁).symm.trans ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt h₂))
  rw [← hvc]
  exact T3_residue_classes_small hm V hv hshift hdouble hadd

end T3FiberCtx
end OMA.FL
namespace OMA.FL
open Finset

private def reduction_mod {a n m : ℕ} (h : m ∣ n) : (a%n)%m = a%m :=
  (Nat.mod_modEq a n).of_dvd h

def T3_fiber_pattern {A : Finset ℕ} {l w₁ w₂ v m : ℕ} {U : Finset ℕ}
    (hw : w₁ < w₂) (hwl : w₂ < l) (hW : gapSet A l = {w₁,w₂})
    (hv : v < l) (hhalf : (2*v)%l = w₂)
    (hm : 0 < m) (hlm : m ∣ l) (hdm : m ∣ w₂-w₁) (hl3 : 3*m ≤ l)
    (hU : U ⊆ range m) (ht : v%m ∉ U)
    (hbound : ∀ x ∈ A, x ≤ l)
    (hA : A = T3_oddPattern l (w₂-w₁) m v U) (hdbl : T3_no_double A l) :
    T3FiberCtx A l m U (v%m) ∧ ((v%m)+(v%m))%m ∉ U := by
  let d := w₂-w₁
  have hlo : 0 < l := by omega
  have hmod (i : ℕ) : ((v+i*d)%l)%m = v%m := by
    rw [reduction_mod hlm]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hdm i) : v+i*d ≡ v [MOD m])
  have hfull (x : ℕ) (hx : x < l) (hxu : x%m ∈ U) : x ∈ A := by
    rw [hA,T3_oddPattern]
    apply mem_insert_of_mem
    apply mem_union_left
    refine mem_image.mpr ⟨(x%m,x/m),mem_product.mpr ⟨hxu,mem_range.mpr ?_⟩,?_⟩
    · rwa [Nat.div_lt_iff_lt_mul hm, Nat.div_mul_cancel hlm]
    · simpa only [Nat.mul_comm (x / m) m] using Nat.mod_add_div x m
  have honly (x : ℕ) (hx : x ∈ A) (hxl : x < l) : x%m ∈ U ∨ x%m = v%m := by
    rw [hA,T3_oddPattern,mem_insert] at hx
    rcases mem_union.mp (hx.resolve_left hxl.ne) with hx | hx
    · obtain ⟨⟨u,j⟩,h,rfl⟩ := mem_image.mp hx
      obtain ⟨hu,_⟩ := mem_product.mp h
      left
      change (u+j*m)%m ∈ U
      have he : (u+j*m)%m = u%m := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
      rwa [he,Nat.mod_eq_of_lt (mem_range.mp (hU hu))]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Or.inr (hmod i)
  have hratio : 3 ≤ l/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  have thin_mem (i : ℕ) (hi : i < (l/m+1)/2) : (v+i*d)%l ∈ A := by
    rw [hA,T3_oddPattern]
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have h0 := thin_mem 0 (by omega)
  rw [zero_mul,add_zero,Nat.mod_eq_of_lt hv] at h0
  have h1 := thin_mem 1 (by omega)
  rw [one_mul] at h1
  have hne : (v+d)%l ≠ v := by
    intro he
    have hm' : v+d ≡ v [MOD l] := he.trans (Nat.mod_eq_of_lt hv).symm
    have hdv := Nat.add_modEq_left_iff.mp hm'
    have := Nat.le_of_dvd (show 0 < d by dsimp [d]; omega) hdv
    dsimp [d] at this
    omega
  have hlo₁ : (v+d)%l < l := Nat.mod_lt _ hlo
  have h1mod : ((v+d)%l)%m = v%m := by simpa using hmod 1
  have hpair : ∃ x ∈ A, ∃ y ∈ A, x < y ∧ y < l ∧ x%m = v%m ∧ y%m = v%m := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_,h1,v,h0,h,hv,h1mod,rfl⟩
    · exact ⟨v,h0,_,h1,h,hlo₁,rfl,h1mod⟩
  have hw₂ : w₂%m = ((v%m)+(v%m))%m := by
    rw [← hhalf,reduction_mod hlm,← Nat.add_mod,two_mul]
  have hw₁ : w₁%m = w₂%m := by
    have hh : w₁+(w₂-w₁) ≡ w₁ [MOD m] := Nat.add_modEq_left_iff.mpr hdm
    rw [show w₁+(w₂-w₁) = w₂ by omega] at hh
    exact hh.symm
  have hw₂W : w₂ ∈ gapSet A l := by rw [hW]; simp
  have hw₂A : w₂ ∉ A := (mem_filter.mp hw₂W).2.1
  refine ⟨⟨hm,hlm,hl3,Nat.mod_lt _ hm,ht,hU,hfull,honly,hbound,hpair,?_,hdbl⟩,?_⟩
  · intro w hwl hwmod
    by_contra! h
    have hmem : w ∈ gapSet A l := mem_filter.mpr ⟨mem_range.mpr hwl,h⟩
    rw [hW] at hmem
    simp only [mem_insert,mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hwmod (hw₁.trans hw₂)
    · exact hwmod hw₂
  · intro h
    exact hw₂A (hfull _ hwl (hw₂.symm ▸ h))

def T3_pattern_zero_full {A : Finset ℕ} {l w₁ w₂ v m : ℕ} {U : Finset ℕ}
    (hm : 0 < m) (hlm : l = 3*m) (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hwl : w₂ < l)
    (hdm : m ∣ w₂-w₁) (hv : v < l) (hhalf : (2*v)%l = w₂)
    (h0 : 0 ∈ A) (hA : A = T3_oddPattern l (w₂-w₁) m v U) : 0 ∈ U := by
  by_contra h
  let d := w₂-w₁
  have hlo : 0 < l := by omega
  have hr : l/m = 3 := by rw [hlm, mul_comm, Nat.mul_div_cancel_left _ hm]
  rw [hA,T3_oddPattern,hr,mem_insert] at h0
  rcases mem_union.mp (h0.resolve_left (by omega)) with hf | ht
  · obtain ⟨⟨u,j⟩,hu,he⟩ := mem_image.mp hf
    have hU := (mem_product.mp hu).1
    change u+j*m = 0 at he
    have hu0 : u = 0 := by omega
    exact h (hu0 ▸ hU)
  · obtain ⟨i,hi,he⟩ := mem_image.mp ht
    change (v+i*d)%l = 0 at he
    have hil : i < 2 := by simpa using mem_range.mp hi
    have hv0 : v≠0 := by
      intro h
      rw [h, mul_zero, Nat.zero_mod] at hhalf
      omega
    have hi1 : i = 1 := by
      have hi0 : i≠0 := by
        intro hi0
        rw [hi0, zero_mul, add_zero, Nat.mod_eq_of_lt hv] at he
        exact hv0 he
      omega
    rw [hi1,one_mul] at he
    have hvd : v+d = l := by
      have hdl : d < l := by dsimp [d]; omega
      by_cases hr' : v+d < l
      · rw [Nat.mod_eq_of_lt hr'] at he
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
        omega
    have hmv : m ∣ v := by
      have hml : m ∣ l := by rw [hlm]; exact dvd_mul_left _ _
      have := Nat.dvd_sub hml hdm
      rwa [show l-d = v by omega] at this
    obtain ⟨j,hj⟩ := hmv
    have hj' : j < 3 := by
      apply (Nat.lt_of_mul_lt_mul_left (a := m))
      rw [← hj, mul_comm m 3, ← hlm]
      exact hv
    have hvCases : v = m ∨ v = 2*m := by
      interval_cases j <;> simp_all [mul_two, two_mul] <;> omega
    have hsum : d = w₂ := by
      rcases hvCases with he' | he'
      · rw [he',Nat.mod_eq_of_lt (by omega)] at hhalf
        omega
      · rw [he',Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hhalf
        omega
    dsimp [d] at hsum
    omega

end OMA.FL
namespace OMA.FL
open Finset

def T3_eq_no_double {A : Finset ℕ} {l : ℕ} (hcard : 3 ≤ A.card)
    (hl : l + 3 = 2 * A.card) (h0 : 0 ∈ A) (htop : l ∈ A)
    (hbound : ∀ a ∈ A, a ≤ l)
    (hW : ((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card ≤ 2)
    (hR : (R A).card = 3 * A.card - 7) :
    ((range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)).card = 2 ∧ T3_no_double A l := by
  let D := range l \ A
  let L := D.filter (· ∈ R A)
  let U := D.filter (fun w ↦ w + l ∈ R A)
  let W := (range l).filter (fun w ↦ w ∉ A ∧ w ∉ R A ∧ w + l ∉ R A)
  let B := A.erase 0
  let C := A.erase l
  let E := C.erase 0
  have hl0 : 0 < l := by omega
  have hC : range l ∩ A = C := by
    ext x
    simp only [mem_inter, mem_range, mem_erase, C]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨h.ne, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨lt_of_le_of_ne (hbound x hx) h, hx⟩
  have hDcard : D.card = l + 1 - A.card := by
    have h := card_sdiff_add_card_inter (s := range l) (t := A)
    change D.card + (range l ∩ A).card = (range l).card at h
    rw [hC, card_range, show C.card = A.card - 1 by exact card_erase_of_mem htop] at h
    omega
  have hW_eq : W = D \ (L ∪ U) := by
    ext w
    simp [W, D, L, U, mem_sdiff, mem_filter, mem_range, not_or]
    tauto
  have hDU := card_sdiff_add_card_eq_card
    (show L ∪ U ⊆ D from union_subset (filter_subset ..) (filter_subset ..))
  rw [← hW_eq, hDcard] at hDU
  have hLU := card_union_add_card_inter L U
  let S := B ∪ L
  let T := (E ∪ U).image (· + l)
  have hSB : Disjoint B L := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase hx)
  have hTE : Disjoint E U := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (mem_filter.mp hx').1).2 (mem_of_mem_erase (mem_of_mem_erase hx))
  have hS : S ⊆ R A := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hn, hx⟩ := mem_erase.mp h
      exact mem_R.mpr ⟨0, h0, x, hx, hn.symm, by simp⟩
    · exact (mem_filter.mp h).2
  have hT : T ⊆ R A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hy with h | h
    · obtain ⟨_, hy⟩ := mem_erase.mp h
      obtain ⟨hn, hy⟩ := mem_erase.mp hy
      exact mem_R.mpr ⟨y, hy, l, htop, hn, rfl⟩
    · exact (mem_filter.mp h).2
  have hST : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyt, hxy⟩ := mem_image.mp hy
    have hy0 : y ≠ 0 := by
      intro hyz
      subst y
      rcases mem_union.mp hyt with he | hu
      · exact (mem_erase.mp he).1 rfl
      · exact (mem_sdiff.mp (mem_filter.mp hu).1).2 h0
    have hxl : x ≤ l := by
      rcases mem_union.mp hx with hx | hx
      · exact hbound _ (mem_of_mem_erase hx)
      · exact (mem_range.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).le
    omega
  have hBcard : B.card = A.card - 1 := card_erase_of_mem h0
  have hEcard : E.card = A.card - 2 := by
    dsimp [E, C]
    have hh : 0 ∈ A.erase l := mem_erase.mpr ⟨hl0.ne, h0⟩
    rw [card_erase_of_mem hh, card_erase_of_mem htop]
    omega
  have hScard : S.card = A.card - 1 + L.card := by
    rw [show S = B ∪ L from rfl, card_union_of_disjoint hSB, hBcard]
  have hTcard : T.card = A.card - 2 + U.card := by
    rw [show T = (E ∪ U).image (· + l) from rfl,
      card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h),
      card_union_of_disjoint hTE, hEcard]
  have htotal := card_le_card (union_subset hS hT)
  rw [card_union_of_disjoint hST, hScard, hTcard, hR] at htotal
  change W.card ≤ 2 at hW
  have hempty : (L ∩ U).card = 0 := by omega
  refine ⟨show W.card = 2 by omega, ?_⟩
  intro w hwl hwa hw hwu
  have hwd : w ∈ D := mem_sdiff.mpr ⟨mem_range.mpr hwl, hwa⟩
  have hmem : w ∈ L ∩ U := mem_inter.mpr ⟨mem_filter.mpr ⟨hwd, hw⟩, mem_filter.mpr ⟨hwd, hwu⟩⟩
  have := card_pos.mpr ⟨w, hmem⟩
  omega

end OMA.FL
namespace OMA.FL

def T3_wrap_no_change {l d a : ℕ} (hd : 0 < d) (hdl : d < l) (ha : 6 ≤ a)
    (hpair : ∀ (i j u v : ℕ), i ≤ a → j ≤ a → u ≤ a → v ≤ a →
      i ≠ j → u ≠ v → a < i + j → i + j = u + v →
        i * d % l + j * d % l = u * d % l + v * d % l) :
    (∀ i, 1 ≤ i → i ≤ a → i * d % l = i * d) ∨
      (∀ i, 1 ≤ i → i ≤ a → i * d % l + i * (l - d) = l) := by
  let r (i : ℕ) := i * d % l
  have hcompare (j : ℕ) (hj : 1 ≤ j) (hja : j + 3 ≤ a) :
      r a + r j = r (a - 1) + r (j + 1) :=
    hpair a j (a - 1) (j + 1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hlast : r (a - 1) + r 2 = r (a - 2) + r 3 :=
    hpair (a - 1) 2 (a - 2) 3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hstep (j : ℕ) (hj : 1 ≤ j) (hja : j < a) :
      r (j + 1) + r (a - 1) = r j + r a := by
    by_cases h : j + 3 ≤ a
    · have := hcompare j hj h
      omega
    by_cases h' : j = a - 1
    · subst j
      rw [show a - 1 + 1 = a by omega, add_comm]
    · have hj' : j = a - 2 := by omega
      subst j
      rw [show a - 2 + 1 = a - 1 by omega]
      have h₂ := hcompare 2 (by decide) (by omega)
      change r a + r 2 = r (a - 1) + r 3 at h₂
      omega
  have hr1 : r 1 = d := by simp [r, Nat.mod_eq_of_lt hdl]
  have hmod : r a = r (a - 1) + d ∨ r a + l = r (a - 1) + d := by
    have hlt : r (a - 1) < l := Nat.mod_lt _ (by omega)
    have heq : r a = (r (a - 1) + d) % l := by
      dsimp [r]
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.add_mul, one_mul,
        Nat.add_mod, Nat.mod_eq_of_lt hdl]
    rw [heq]
    by_cases h : r (a - 1) + d < l
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hmod with h | h
  · left
    intro i hi hia
    change r i = i * d
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · simpa [hj] using hr1
      · have hs := hstep j (by omega) (by omega)
        have he := ih (by omega) (by omega)
        rw [Nat.succ_mul]
        omega
  · right
    intro i hi hia
    change r i + i * (l - d) = l
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · rw [hj, zero_add, one_mul, hr1]
        omega
      · have hs := hstep j (by omega) (by omega)
        have he := ih (by omega) (by omega)
        rw [Nat.succ_mul]
        omega

end OMA.FL
namespace OMA.FL
open Finset

def T3_modEnds (l d a b : ℕ) : Finset ℕ :=
  (range (a + 1)).image (fun i ↦ i * d % l) ∪
  (range (b + 1)).image (fun i ↦ l - i * d % l)

private def mem_modEnds {l d a b x : ℕ} :
    x ∈ T3_modEnds l d a b ↔
      (∃ i ≤ a, i * d % l = x) ∨ (∃ i ≤ b, l - i * d % l = x) := by
  simp only [T3_modEnds, mem_union, mem_image, mem_range, Nat.lt_succ_iff]

private def mod_compl {l d i : ℕ} (hl : 0 < l) (hd : d ≤ l)
    (hr : i * d % l ≠ 0) : i * (l - d) % l = l - i * d % l := by
  have he : i * (l - d) + i * d = i * l := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  have hs : (i * (l - d) % l + i * d % l) % l = 0 := by
    rw [← Nat.add_mod, he, Nat.mul_mod_left]
  have ha := Nat.mod_lt (i * (l - d)) hl
  have hb := Nat.mod_lt (i * d) hl
  by_cases h : i * (l - d) % l + i * d % l < l
  · rw [Nat.mod_eq_of_lt h] at hs
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
    omega

def T3_modEnds_swap {l d a b : ℕ} (_hd : 0 < d) (hdl : d < l)
    (ha : a < l) (hb : b < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l)) :
    T3_modEnds l d a b = T3_modEnds l (l - d) b a := by
  have hlo : 0 < l := by omega
  have hn (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) : i * d % l ≠ 0 := by
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hs (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) :
      i * (l - d) % l = l - i * d % l := mod_compl hlo hdl.le (hn i hi hi0)
  ext x
  simp only [mem_modEnds]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · by_cases h0 : i = 0
      · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inr ⟨i, hi, by rw [hs i (by omega) h0]; have := Nat.mod_lt (i * d) hlo; omega⟩
    · by_cases h0 : i = 0
      · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inl ⟨i, hi, hs i (by omega) h0⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · by_cases h0 : i = 0
      · exact Or.inl ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inr ⟨i, hi, (hs i (by omega) h0).symm⟩
    · by_cases h0 : i = 0
      · exact Or.inr ⟨0, Nat.zero_le _, by simp [h0]⟩
      · exact Or.inl ⟨i, hi, by rw [hs i (by omega) h0]; have := Nat.mod_lt (i * d) hlo; omega⟩

private def eq_of_same_residue {l u v : ℕ} (hl : 0 < l) (hu : u < 2 * l) (hv : v < 2 * l)
    (hr : u % l = v % l) : u = v ∨
      (u = u % l ∧ v = u % l + l) ∨ (v = u % l ∧ u = u % l + l) := by
  have split (x : ℕ) (hx : x < 2 * l) : x = x % l ∨ x = x % l + l := by
    by_cases xh : x < l
    · exact Or.inl (Nat.mod_eq_of_lt xh).symm
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have h1 := split u hu
  have h2 := split v hv
  omega

private def T3_modEnds_ordered {l d a b : ℕ} (hl : l = 2 * (a + b) + 1)
    (ha : 6 ≤ a) (hab : b ≤ a) (hd : 0 < d) (hdl : d < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l))
    (hn : T3_no_double (T3_modEnds l d a b) l) :
    ∃ e s t : ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
      T3_modEnds l d a b = T3_ends l e s t := by
  have hlo : 0 < l := by omega
  have hnonzero (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) : i * d % l ≠ 0 := by
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hpair (i j u v : ℕ) (hi : i ≤ a) (hj : j ≤ a) (hu : u ≤ a) (hv : v ≤ a)
      (hij : i ≠ j) (huv : u ≠ v) (hs : a < i+j) (he : i+j = u+v) :
      i*d%l + j*d%l = u*d%l + v*d%l := by
    let w := (i+j)*d%l
    have hwlt : w < l := Nat.mod_lt _ hlo
    have hw : w ∉ T3_modEnds l d a b := by
      intro hw
      rcases mem_modEnds.mp hw with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
      · have hh : t = i+j := hinj (by exact show t < l by omega)
          (by exact show i+j < l by omega) ht'
        omega
      · by_cases h0 : t = 0
        · simp [h0] at ht'
          omega
        · have htt : (l - t) * d % l = l - t*d%l := by
            have hm : (l - t) * d + t*d = l*d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hmod : ((l - t)*d%l + t*d%l)%l = 0 := by
              rw [← Nat.add_mod, hm, Nat.mul_mod_right]
            have hlt := Nat.mod_lt ((l - t)*d) hlo
            have hlt' := Nat.mod_lt (t*d) hlo
            have ht0 := hnonzero t (by omega) h0
            by_cases hh : (l - t)*d%l + t*d%l < l
            · rw [Nat.mod_eq_of_lt hh] at hmod
              omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
              omega
          have hh : l - t = i+j := hinj (by exact show l - t < l by omega)
            (by exact show i+j < l by omega) (htt.trans ht')
          omega
    have hmem (p : ℕ) (hp : p ≤ a) :
        p*d%l ∈ T3_modEnds l d a b := mem_modEnds.mpr (Or.inl ⟨p, hp, rfl⟩)
    have hne (p q : ℕ) (hp : p ≤ a) (hq : q ≤ a) (hpq : p ≠ q) : p*d%l ≠ q*d%l :=
      fun hh ↦ hpq (hinj (by exact show p < l by omega) (by exact show q < l by omega) hh)
    have h₁ : i*d%l + j*d%l ∈ R (T3_modEnds l d a b) :=
      mem_R.mpr ⟨_, hmem i hi, _, hmem j hj, hne i j hi hj hij, rfl⟩
    have h₂ : u*d%l + v*d%l ∈ R (T3_modEnds l d a b) :=
      mem_R.mpr ⟨_, hmem u hu, _, hmem v hv, hne u v hu hv huv, rfl⟩
    have hmod₁ : (i*d%l + j*d%l)%l = w := by rw [← Nat.add_mod, ← Nat.add_mul]
    have hmod₂ : (u*d%l + v*d%l)%l = w := by rw [← Nat.add_mod, ← Nat.add_mul, ← he]
    by_contra hneq
    have hs₁ : i*d%l + j*d%l < 2*l := by
      have := Nat.mod_lt (i*d) hlo
      have := Nat.mod_lt (j*d) hlo
      omega
    have hs₂ : u*d%l + v*d%l < 2*l := by
      have := Nat.mod_lt (u*d) hlo
      have := Nat.mod_lt (v*d) hlo
      omega
    have hrepr := eq_of_same_residue hlo hs₁ hs₂ (hmod₁.trans hmod₂.symm)
    rw [hmod₁] at hrepr
    rcases hrepr with e | ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · exact hneq e
    · exact hn w hwlt hw (e₁ ▸ h₁) (e₂ ▸ h₂)
    · exact hn w hwlt hw (e₁ ▸ h₂) (e₂ ▸ h₁)
  rcases T3_wrap_no_change hd hdl ha hpair with h | h
  · have hda : a*d < l := by
      rw [← h a (by omega) le_rfl]
      exact Nat.mod_lt _ hlo
    have hdb : b*d < l := (Nat.mul_le_mul_right _ hab).trans_lt hda
    have hd4 : d ≤ 4 := by
      by_contra! hd'
      have hh : a*5 ≤ a*d := Nat.mul_le_mul_left _ hd'
      omega
    refine ⟨d, a, b, hd, hd4, rfl, hda, hdb, ?_⟩
    have hh (i : ℕ) (hi : i ≤ a) : i*d%l = i*d :=
      Nat.mod_eq_of_lt ((Nat.mul_le_mul_right _ hi).trans_lt hda)
    ext x
    simp only [mem_modEnds, T3_mem_ends]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact Or.inl ⟨i, hi, (he.symm.trans (hh i hi))⟩
      · exact Or.inr ⟨i, hi, by rw [← hh i (hi.trans hab)]; exact he.symm⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact Or.inl ⟨i, hi, (hh i hi).trans he.symm⟩
      · exact Or.inr ⟨i, hi, by rw [hh i (hi.trans hab), he]⟩
  · let e := l-d
    have he : 0 < e := by dsimp [e]; omega
    have hea : a*e < l := by
      have hh := h a (by omega) le_rfl
      have hn0 := hnonzero a (by omega) (by omega)
      change a*d%l + a*e = l at hh
      omega
    have heb : b*e < l := (Nat.mul_le_mul_right _ hab).trans_lt hea
    have he4 : e ≤ 4 := by
      by_contra! he'
      have hh : a*5 ≤ a*e := Nat.mul_le_mul_left _ he'
      omega
    refine ⟨e, b, a, he, he4, by omega, heb, hea, ?_⟩
    have hh (i : ℕ) (hi : i ≤ a) (hi0 : i ≠ 0) : i*d%l = l-i*e := by
      have h' := h i (by omega) hi
      change i*d%l + i*e = l at h'
      omega
    ext x
    simp only [mem_modEnds, T3_mem_ends]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · by_cases h0 : i = 0
        · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · exact Or.inr ⟨i, hi, (he.symm.trans (hh i hi h0))⟩
      · by_cases h0 : i = 0
        · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · rw [hh i (hi.trans hab) h0] at he
          exact Or.inl ⟨i, hi, by have := (Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea; omega⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · by_cases h0 : i = 0
        · exact Or.inl ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · refine Or.inr ⟨i, hi, ?_⟩
          rw [hh i (hi.trans hab) h0]
          have := (Nat.mul_le_mul_right e (hi.trans hab)).trans_lt hea
          omega
      · by_cases h0 : i = 0
        · exact Or.inr ⟨0, Nat.zero_le _, by simpa [h0] using he.symm⟩
        · exact Or.inl ⟨i, hi, (hh i hi h0).trans he.symm⟩

def T3_modEnds_large {l d a b : ℕ} (hl : l = 2 * (a + b) + 1)
    (hab : 11 ≤ a + b) (hd : 0 < d) (hdl : d < l)
    (hinj : Set.InjOn (fun i : ℕ ↦ i * d % l) (Set.Iio l))
    (hn : T3_no_double (T3_modEnds l d a b) l) :
    ∃ e s t : ℕ, 1 ≤ e ∧ e ≤ 4 ∧ s + t = a + b ∧ s * e < l ∧ t * e < l ∧
      T3_modEnds l d a b = T3_ends l e s t := by
  by_cases h : b ≤ a
  · exact T3_modEnds_ordered hl (by omega) h hd hdl hinj hn
  have hswap := T3_modEnds_swap hd hdl (by omega) (by omega) hinj (a := a) (b := b)
  rw [hswap] at hn ⊢
  have hlo : 0 < l := by omega
  have hc (i : ℕ) (hi : i < l) (hi0 : i ≠ 0) :
      i * (l - d) % l = l - i * d % l := by
    apply mod_compl hlo hdl.le
    intro h
    exact hi0 (hinj hi hlo (by simpa using h))
  have hnew : Set.InjOn (fun i : ℕ ↦ i * (l - d) % l) (Set.Iio l) := by
    intro i hi j hj heq
    change i < l at hi
    change j < l at hj
    change i * (l - d) % l = j * (l - d) % l at heq
    by_cases hi0 : i = 0
    · by_contra hne
      have hj0 : j ≠ 0 := by omega
      rw [hi0, zero_mul, Nat.zero_mod, hc j hj hj0] at heq
      have := Nat.mod_lt (j * d) hlo
      omega
    by_cases hj0 : j = 0
    · rw [hj0, zero_mul, Nat.zero_mod, hc i hi hi0] at heq
      have := Nat.mod_lt (i * d) hlo
      omega
    · rw [hc i hi hi0, hc j hj hj0] at heq
      have h₁ := Nat.mod_lt (i * d) hlo
      have h₂ := Nat.mod_lt (j * d) hlo
      apply hinj hi hj
      change i * d % l = j * d % l
      omega
  have h' := T3_modEnds_ordered (show l = 2 * (b + a) + 1 by omega) (by omega)
    (show a ≤ b by omega) (show 0 < l - d by omega) (show l - d < l by omega) hnew hn
  simpa only [Nat.add_comm b a] using h'

end OMA.FL
namespace OMA.FL
open Finset

def T3_mul_mod_inj {l d : ℕ} (hl : 0 < l) (hc : d.Coprime l) :
    Set.InjOn (fun i : ℕ ↦ i*d%l) (Set.Iio l) := by
  intro x hx y hy h
  change x*d ≡ y*d [MOD l] at h
  have h' := h.cancel_right_div_gcd hl
  rw [Nat.gcd_comm, show d.gcd l = 1 from hc, Nat.div_one] at h'
  change x % l = y % l at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

private def mod_add_sub_index {l v d i t : ℕ} (hi : t ≤ i)
    (hz : (v + t*d)%l = 0) : (v+i*d)%l = (i-t)*d%l := by
  calc
    _ = (v+t*d+(i-t)*d)%l := by
      rw [add_assoc, ← Nat.add_mul, show t + (i - t) = i by omega]
    _ = _ := by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod]

private def mod_sub_add_index {l v d i t : ℕ} (hl : 0 < l) (hi : i < t)
    (hz : (v + t*d)%l = 0) (hne : (t-i)*d%l ≠ 0) :
    (v+i*d)%l = l - (t-i)*d%l := by
  have he : v+i*d+(t-i)*d = v+t*d := by
    rw [add_assoc, ← Nat.add_mul, show i + (t - i) = t by omega]
  have hm : ((v+i*d)%l + (t-i)*d%l)%l = 0 := by rwa [← Nat.add_mod, he]
  have h₁ := Nat.mod_lt (v+i*d) hl
  have h₂ := Nat.mod_lt ((t-i)*d) hl
  by_cases h : (v+i*d)%l + (t-i)*d%l < l
  · rw [Nat.mod_eq_of_lt h] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega

def T3_rebase_rotation {A : Finset ℕ} {l q d v : ℕ} (hl : l+3=2*q) (hq : 3 ≤ q)
    (h₀ : 0 ∈ A) (hinj : Set.InjOn (fun i : ℕ ↦ i*d%l) (Set.Iio l))
    (hA : A = T3_oddPattern l d 1 v ∅) :
    ∃ a b, a+b=q-2 ∧ A = T3_modEnds l d a b := by
  have hlo : 0 < l := by omega
  have hrot : A = insert l ((range (q-1)).image (fun i ↦ (v+i*d)%l)) := by
    rw [hA]
    simp [T3_oddPattern, show (l+1)/2 = q-1 by omega]
  have hz : 0 ∈ (range (q-1)).image (fun i ↦ (v+i*d)%l) := by
    rw [hrot,mem_insert] at h₀
    exact h₀.resolve_left (by omega)
  obtain ⟨b,hb,hbz⟩ := mem_image.mp hz
  have hbr : b < q-1 := mem_range.mp hb
  let a := q-2-b
  have hsum : a+b=q-2 := by dsimp [a]; omega
  have hnonzero (z : ℕ) (hz : 0 < z) (hzl : z < l) : z*d%l ≠ 0 := by
    intro h
    have he : z=0 := hinj hzl hlo (by simpa using h)
    omega
  refine ⟨a,b,hsum,?_⟩
  rw [hrot]
  ext x
  simp only [mem_insert, mem_image, mem_range, T3_modEnds, mem_union]
  constructor
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact Or.inr ⟨0,by omega,by simp⟩
    · by_cases hib : b ≤ i
      · exact Or.inl ⟨i-b,by omega,(mod_add_sub_index hib hbz).symm⟩
      · have hj0 := hnonzero (b-i) (by omega) (by omega)
        exact Or.inr ⟨b-i,by omega,(mod_sub_add_index hlo (by omega) hbz hj0).symm⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact Or.inr ⟨b+i,by omega,by simpa using mod_add_sub_index (show b ≤ b+i by omega) hbz⟩
    · by_cases hi0 : i=0
      · exact Or.inl (by simp [hi0])
      · have hj0 := hnonzero i (by omega) (by omega)
        have he := mod_sub_add_index hlo (show b-i < b by omega) hbz
          (by rwa [show b-(b-i)=i by omega])
        rw [show b-(b-i)=i by omega] at he
        exact Or.inr ⟨b-i,by omega,he⟩

end OMA.FL
namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset

def InvOddCore (A : Finset ℕ) (l : ℕ) : Prop :=
  (∃ e a b : ℕ, 1 ≤ e ∧ e ≤ 4 ∧ a+b+2=A.card ∧ a*e<l ∧ b*e<l ∧
    A = T3_ends l e a b) ∨
  (∃ t : ℕ, 0<t ∧ t<3 ∧ 3 ∣ l ∧ (∀ x ∈ A, x%3=0 ∨ x%3=t) ∧
    ∀ x < l, x%3=0 → x ∈ A)

private def inv_odd_of_pattern {A : Finset ℕ} {l w₁ w₂ v : ℕ} {U : Finset ℕ}
    (hq : 13 ≤ A.card) (hl : l + 3 = 2*A.card)
    (h₀ : 0 ∈ A) (htop : l ∈ A) (hbound : ∀ x ∈ A, x ≤ l)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hw₂ : w₂ < l) (hW : gapSet A l = {w₁,w₂})
    (hv : v < l) (hhalf : (2*v)%l = w₂)
    (hU : U ⊆ range (Nat.gcd (w₂-w₁) l))
    (hcU : U.card = (Nat.gcd (w₂-w₁) l-1)/2)
    (hnU : v%Nat.gcd (w₂-w₁) l ∉ U)
    (hA : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U)
    (hR : (R A).card = 3*A.card-7) (hdbl : T3_no_double A l) :
    InvOddCore A l := by
  let d := w₂-w₁
  let m := Nat.gcd d l
  have hdp : 0 < d := by dsimp [d]; omega
  have hdl : d < l := by dsimp [d]; omega
  have hlp : 0 < l := by omega
  have hm : 0 < m := Nat.gcd_pos_of_pos_right _ hlp
  have hmd : m ∣ d := Nat.gcd_dvd_left ..
  have hml : m ∣ l := Nat.gcd_dvd_right ..
  have hmlt : m < l := (Nat.le_of_dvd hdp hmd).trans_lt hdl
  have hfac : l/m*m = l := Nat.div_mul_cancel hml
  have hlodd : Odd l := ⟨A.card-2, by omega⟩
  obtain ⟨hratioOdd,hmOdd⟩ := Nat.odd_mul.mp (hfac.symm ▸ hlodd)
  have hratio : 3 ≤ l/m := by
    have h2 : 2 ≤ l/m := by
      by_contra! hh
      have hle := Nat.mul_le_mul_right m (show l/m ≤ 1 by omega)
      rw [hfac,one_mul] at hle
      omega
    obtain ⟨x,hx⟩ := hratioOdd
    omega
  have hlm : 3*m ≤ l := (Nat.mul_le_mul_right m hratio).trans_eq hfac
  obtain ⟨H,h2U⟩ := T3_fiber_pattern hw hw₂ hW hv hhalf hm hml hmd hlm hU hnU hbound hA hdbl
  have hmc : m < 5 := by
    by_contra! hh
    have hl5 := H.ratio_lt_five hh hcU
    have hratio5 : l/m < 5 := (Nat.div_lt_iff_lt_mul hm).mpr hl5
    have hr3 : l/m = 3 := by obtain ⟨x,hx⟩ := hratioOdd; omega
    have hlf : l = 3*m := by rw [hr3] at hfac; exact hfac.symm
    have h0U := T3_pattern_zero_full hm hlf hw₁ hw hw₂ hmd hv hhalf h₀ hA
    have htpos : 0 < v%m := by
      by_contra! ht'
      exact hnU (show v%m = 0 by omega ▸ h0U)
    have hhU := H.card_full_le_two hmOdd h0U htpos h2U hcU
    change U.card = (m-1)/2 at hcU
    obtain ⟨x,hx⟩ := hmOdd
    omega
  have hmCases : m = 1 ∨ m = 3 := by obtain ⟨x,hx⟩ := hmOdd; omega
  rcases hmCases with hm1 | hm3
  · have hA' : A = T3_oddPattern l d 1 v ∅ := by
      change U.card = (m-1)/2 at hcU
      rw [hm1] at hcU
      have he : U=∅ := card_eq_zero.mp (by simpa using hcU)
      change A = T3_oddPattern l d m v U at hA
      rw [hA,hm1,he]
    have hinj := T3_mul_mod_inj hlp (show Nat.Coprime d l from hm1)
    obtain ⟨a,b,hab,hmod⟩ := T3_rebase_rotation hl (by omega) h₀ hinj hA'
    have heq : l = 2*(a+b)+1 := by omega
    rw [hmod] at hdbl
    obtain ⟨e,s,t,he,he4,hst,hs,ht,hshape⟩ :=
      T3_modEnds_large heq (by omega) hdp hdl hinj hdbl
    exact Or.inl ⟨e,s,t,he,he4,by omega,hs,ht,hmod.trans hshape⟩
  · change U.card = (m-1)/2 at hcU
    rw [hm3] at hcU
    obtain ⟨c,hc⟩ := card_eq_one.mp (by simpa using hcU)
    have hcU' : c ∈ U := by rw [hc]; simp
    have hcm : c < 3 := by
      have := mem_range.mp (hU hcU')
      change c < m at this
      rwa [hm3] at this
    have hthree : 3 ∣ l := hm3 ▸ hml
    have hl3 : l%3 = 0 := Nat.mod_eq_zero_of_dvd hthree
    have hl27 : 27 ≤ l := by omega
    let t := v%m
    have hct : c ≠ t := by
      intro he
      apply hnU
      change t ∈ U
      simpa only [he] using hcU'
    have honly (x : ℕ) (hx : x ∈ A) : x%3 = c ∨ x%3 = t := by
      by_cases hxl : x < l
      · have hh := H.only x hx hxl
        change x%m ∈ U ∨ x%m = t at hh
        simpa only [hm3,hc,mem_singleton] using hh
      · have hxe : x = l := by have := hbound x hx; omega
        have hh := H.only 0 h₀ hlp
        change 0%m ∈ U ∨ 0%m = t at hh
        simpa only [hxe,hl3,Nat.zero_mod,hc,mem_singleton] using hh
    have hfull (x : ℕ) (hxl : x < l) (hx : x%3 = c) : x ∈ A := by
      apply H.full x hxl
      change x%m ∈ U
      rw [hm3,hx]
      exact hcU'
    have hc0 := T3_full_class_zero hl27 hl3 hcm hct h₀ honly hfull hdbl
    have only0 (x : ℕ) (hx : x ∈ A) : x%3 = 0 ∨ x%3 = t := by simpa only [hc0] using honly x hx
    have full0 (x : ℕ) (hxl : x < l) (hx : x%3 = 0) : x ∈ A := hfull x hxl (hx.trans hc0.symm)
    have htpos : 0 < t := by omega
    have htlt : t < 3 := by
      dsimp [t]
      rw [hm3]
      exact Nat.mod_lt _ (by decide)
    exact Or.inr ⟨t,htpos,htlt,hthree,only0,full0⟩

def inv_odd_core
    (hTwoGap : two_gap_stmt) (hDecomp : two_gap_decomp_stmt) {A : Finset ℕ} {l : ℕ} (hq : 13 ≤ A.card)
    (hl : l+3 = 2*A.card) (h₀ : 0 ∈ A) (htop : l ∈ A) (hbound : ∀ x ∈ A, x ≤ l)
    (hg : A.gcd id = 1) (hR : (R A).card = 3*A.card-7) :
    InvOddCore A l := by
  have hgap := hTwoGap A l (by omega) h₀ htop hbound hg hl.le
  obtain ⟨hcard,hdbl⟩ := T3_eq_no_double (by omega) hl h₀ htop hbound hgap hR
  obtain ⟨w₁,w₂,v,U,hw,hw₂,hW,hv,hhalf,hU,hUc,hUs,hA⟩ :=
    hDecomp A l h₀ htop hbound hl hcard
  have hw₁ : 0 < w₁ := by
    have hh : w₁ ∈ gapSet A l := by rw [hW]; simp
    have hn : w₁ ∉ A := (mem_filter.mp hh).2.1
    by_contra! h
    have he : w₁ = 0 := by omega
    exact hn (he.symm ▸ h₀)
  have hA' : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U := hA
  exact inv_odd_of_pattern hq hl h₀ htop hbound hw₁ hw hw₂ hW hv hhalf hU hUc hUs hA' hR hdbl

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL

def OddTop2Family (A : Finset ℕ) (k : ℕ) : Prop :=
    (∃ m, 1 ≤ m ∧ m + 3 ≤ k ∧ A = range (m + 1) ∪ Icc (m + k - 1) (2 * k - 3)) ∨
    (k % 3 = 2 ∧ A = (range (2 * k - 3)).filter (fun x => x % 3 = 0) ∪
        (Icc (k - 1) (2 * k - 3)).filter (fun x => x % 3 = (k - 1) % 3)) ∨
    (k % 2 = 0 ∧ A = (range (2 * k - 3)).filter (fun x => x % 4 = 0) ∪
        (range (2 * k - 2)).filter (fun x => x % 4 = 1)) ∨
    (k % 3 = 0 ∧ A = (range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
        (Icc (k - 1) (2 * k - 4)).filter (fun x => x % 3 = (k - 1) % 3)) ∨
    A ∈ S2

private def mem_ends_iff {l e a b x : ℕ} (he : 0 < e) (hb : b*e < l) :
    x ∈ T3_ends l e a b ↔
      (x ≤ a*e ∧ x%e=0) ∨ (x ≤ l ∧ l-x ≤ b*e ∧ (l-x)%e=0) := by
  rw [T3_mem_ends]
  have hmul (j : ℕ) (h : j ≤ b) : j*e < l :=
    (Nat.mul_le_mul_right e h).trans_lt hb
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact Or.inl ⟨Nat.mul_le_mul_right e hi, by simp⟩
    · have hil := hmul i hi
      exact Or.inr ⟨Nat.sub_le .., by
        rw [show l-(l-i*e)=i*e by omega]; exact Nat.mul_le_mul_right e hi, by
        rw [show l-(l-i*e)=i*e by omega]; simp⟩
  · rintro (⟨hx,hmod⟩ | ⟨hx,hy,hmod⟩)
    · exact Or.inl ⟨x/e, (Nat.div_le_iff_le_mul_of_dvd he.ne' (Nat.dvd_of_mod_eq_zero hmod)).mpr hx, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
    · exact Or.inr ⟨(l-x)/e, (Nat.div_le_iff_le_mul_of_dvd he.ne' (Nat.dvd_of_mod_eq_zero hmod)).mpr hy, by
        rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; omega⟩

private def interval_three_shape {A : Finset ℕ} {l t p : ℕ}
    (hl : 3 ∣ l) (hl0 : l ∈ A) (hA : ∀ x ∈ A, x ≤ l)
    (ht : 0 < t) (htp : p % 3 = t) (hp : p ∈ A)
    (hpmax : ∀ x ∈ A, x%3=t → x ≤ p)
    (hall : ∀ x ∈ A, x%3=0 ∨ x%3=t)
    (hfull : ∀ x < l, x%3=0 → x ∈ A) (hn : T3_no_double A l) :
    ∃ q, q % 3 = t ∧ q ≤ p ∧ q + 3 * A.card = p + l + 6 ∧
      (∀ x, x ∈ A ↔ (x ≤ l ∧ x%3=0) ∨ (q ≤ x ∧ x ≤ p ∧ x%3=t)) := by
  let C := A.filter (fun x => x%3=t)
  have hC : C.Nonempty := ⟨p,mem_filter.mpr ⟨hp,htp⟩⟩
  let q := C.min' hC
  have hqC := min'_mem C hC
  obtain ⟨hqA,hqt⟩ := mem_filter.mp hqC
  have hqp := min'_le C p (mem_filter.mpr ⟨hp,htp⟩)
  have hpl : p < l := by
    have := hA p hp
    have := Nat.mod_eq_zero_of_dvd hl
    omega
  have hshape (x : ℕ) : x ∈ A ↔ (x ≤ l ∧ x%3=0) ∨ (q ≤ x ∧ x ≤ p ∧ x%3=t) := by
    constructor
    · intro hx
      rcases hall x hx with h | h
      · exact Or.inl ⟨hA x hx,h⟩
      · exact Or.inr ⟨min'_le C x (mem_filter.mpr ⟨hx,h⟩),hpmax x hx h,h⟩
    · rintro (⟨hx,h⟩ | ⟨hxq,hxp,hxt⟩)
      · rcases lt_or_eq_of_le hx with h' | rfl
        · exact hfull x h' h
        · exact hl0
      · by_contra h
        have hxq' : q < x := by by_contra! hh; exact h (show q=x by omega ▸ hqA)
        have hxp' : x < p := by by_contra! hh; exact h (show p=x by omega ▸ hp)
        have ha : x-q ∈ A := hfull _ (by omega) (by omega)
        have hb : x+l-p ∈ A := hfull _ (by omega) (by
          have := Nat.mod_eq_zero_of_dvd hl
          omega)
        exact hn x (by omega) h
          (mem_R.mpr ⟨q,hqA,x-q,ha,by omega,by omega⟩)
          (mem_R.mpr ⟨p,hp,x+l-p,hb,by
            intro he
            have := Nat.mod_eq_zero_of_dvd hl
            omega,by omega⟩)
  let E := (range (l/3+1)).image (fun i => 3*i)
  let F := (range ((p-q)/3+1)).image (fun i => q+3*i)
  have hE (x : ℕ) : x ∈ E ↔ x ≤ l ∧ x%3=0 := by
    simp only [E,mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h
      exact ⟨x/3,by omega,by omega⟩
  have hF (x : ℕ) : x ∈ F ↔ q ≤ x ∧ x ≤ p ∧ x%3=t := by
    simp only [F,mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h
      exact ⟨(x-q)/3,by omega,by omega⟩
  have hEF : A=E∪F := Finset.ext (fun x => by rw [mem_union,hE,hF,hshape])
  have hdisj : Disjoint E F := by
    rw [disjoint_left]
    intro x hx hy
    have := (hE x).mp hx
    have := (hF x).mp hy
    omega
  have hEc : E.card=l/3+1 := by
    rw [card_image_of_injective _ (fun a b h => by omega),card_range]
  have hFc : F.card=(p-q)/3+1 := by
    rw [card_image_of_injective _ (fun a b h => by omega),card_range]
  have hc : A.card=l/3+1+((p-q)/3+1) := by
    rw [hEF,card_union_of_disjoint hdisj,hEc,hFc]
  have hl3 := Nat.mod_eq_zero_of_dvd hl
  exact ⟨q,hqt,hqp,by omega,hshape⟩

private def odd_no_singleton_endpoint {l b : ℕ} (hl : l=2*b+1) (hb : 1 ≤ b)
    (hg : (gapSet (T3_ends l 1 0 b) l).card=2) : False := by
  have hs : gapSet (T3_ends l 1 0 b) l ⊆ {1} := by
    intro x hx
    simp only [gapSet,mem_filter,mem_range] at hx
    obtain ⟨hxl,hxA,_,hxR⟩ := hx
    have hmem (u : ℕ) (h₁ : l-b ≤ u) (h₂ : u ≤ l) : u ∈ T3_ends l 1 0 b := by
      apply (mem_ends_iff (by decide) (by omega)).mpr
      exact Or.inr ⟨h₂,by omega,by omega⟩
    have hx0 : 0<x := by
      by_contra! h
      rw [show x=0 by omega] at hxA
      exact hxA (T3_mem_ends.mpr (Or.inl ⟨0,by omega,by simp⟩))
    have hxb : x<l-b := by by_contra! h; exact hxA (hmem x h hxl.le)
    by_contra hh
    have hx1 : x≠1 := by simpa using hh
    exact hxR (mem_R.mpr ⟨l-b,hmem _ le_rfl (by omega),x+b,
      hmem _ (by omega) (by omega),by omega,by omega⟩)
  have h := card_le_card hs
  rw [hg,card_singleton] at h
  omega

private def odd_no_full_even {l a : ℕ} (hl : l=2*a+1) (ha : 2 ≤ a)
    (hg : (gapSet (T3_ends l 2 a 0) l).card=2) : False := by
  have hs : gapSet (T3_ends l 2 a 0) l ⊆ {l-2} := by
    intro x hx
    simp only [gapSet,mem_filter,mem_range] at hx
    obtain ⟨hxl,hxA,_,hxR⟩ := hx
    have hmem (u : ℕ) (hu : u ≤ l-1) (hm : u%2=0) : u ∈ T3_ends l 2 a 0 := by
      apply (mem_ends_iff (by decide) (by omega)).mpr
      exact Or.inl ⟨by omega,hm⟩
    have hm : x%2=1 := by
      by_contra h
      exact hxA (hmem x (by omega) (by omega))
    by_contra hh
    have hx2 : x≠l-2 := by simpa using hh
    exact hxR (mem_R.mpr ⟨l-1,hmem _ le_rfl (by omega),x+1,
      hmem _ (by omega) (by omega),by omega,by omega⟩)
  have h := card_le_card hs
  rw [hg,card_singleton] at h
  omega

private def ends_top2 {A : Finset ℕ} {k l e a b : ℕ} (hk : 13 ≤ k)
    (hc : A.card=k) (hl : l+3=2*k) (hab : a+b+2=k)
    (he : 1 ≤ e) (he4 : e ≤ 4) (ha : a*e<l) (hb : b*e<l)
    (hA : A=T3_ends l e a b) (h1 : l-1 ∈ A) (hgap : (gapSet A l).card=2) :
    OddTop2Family A k := by
  have hmem (x : ℕ) : x ∈ A ↔
      (x ≤ a*e ∧ x%e=0) ∨ (x ≤ l ∧ l-x ≤ b*e ∧ (l-x)%e=0) := by
    rw [hA,mem_ends_iff he hb]
  have h := (hmem (l-1)).mp h1
  unfold OddTop2Family
  interval_cases e
  · have hb1 : 1 ≤ b := by omega
    have ha1 : 1 ≤ a := by
      by_contra! hh
      have hzero : a=0 := by omega
      rw [hA,hzero] at hgap
      exact odd_no_singleton_endpoint (by omega) (by omega) hgap
    refine Or.inl ⟨a,ha1,by omega,?_⟩
    ext x
    rw [hmem]
    simp only [mem_union,mem_range,mem_Icc]
    omega
  · have hb0 : b=0 := by omega
    rw [hA,hb0] at hgap
    exact False.elim (odd_no_full_even (by omega) (by omega) hgap)
  · have hal : 3*a=l-1 := by omega
    refine Or.inr (Or.inl ⟨by omega,?_⟩)
    ext x
    rw [hmem]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    omega
  · have hl4 : l=4*a+1 := by omega
    have hba : b=a := by omega
    refine Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩))
    ext x
    rw [hmem]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    omega

def odd_large_top2 {A : Finset ℕ} {l : ℕ}
    (hq : 13 ≤ A.card) (hl : l+3=2*A.card) (hbound : ∀ x ∈ A,x ≤ l)
    (htop : l ∈ A) (h1 : l-1 ∈ A) (hgap : (gapSet A l).card=2)
    (hdbl : T3_no_double A l) (hcore : InvOddCore A l) : OddTop2Family A A.card := by
  rcases hcore with ⟨e,a,b,he,he4,hab,ha,hb,hA⟩ | ⟨t,ht,ht3,h3,honly,hfull⟩
  · exact ends_top2 hq rfl hl hab he he4 ha hb hA h1 hgap
  · have hl3 := Nat.mod_eq_zero_of_dvd h3
    have ht2 : (l-1)%3=t := by have := honly _ h1; omega
    obtain ⟨q,hqt,hqp,hqk,hshape⟩ := interval_three_shape h3 htop hbound ht ht2 h1
      (fun x hx ht' => by have := hbound x hx; omega) honly hfull hdbl
    unfold OddTop2Family
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,?_⟩)))
    ext x
    rw [hshape]
    simp only [mem_union,mem_filter,mem_range,mem_Icc]
    omega

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

def OddTop2Candidates (k : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 (k - 3)).image (fun m => range (m + 1) ∪ Icc (m + k - 1) (2 * k - 3)) ∪
  (if k % 3 = 2 then {(range (2 * k - 3)).filter (fun x => x % 3 = 0) ∪
        (Icc (k - 1) (2 * k - 3)).filter (fun x => x % 3 = (k - 1) % 3)} else ∅) ∪
  (if k % 2 = 0 then {(range (2 * k - 3)).filter (fun x => x % 4 = 0) ∪
        (range (2 * k - 2)).filter (fun x => x % 4 = 1)} else ∅) ∪
  (if k % 3 = 0 then {(range (2 * k - 2)).filter (fun x => x % 3 = 0) ∪
        (Icc (k - 1) (2 * k - 4)).filter (fun x => x % 3 = (k - 1) % 3)} else ∅) ∪ S2

private def mem_if_singleton {p : Prop} [Decidable p] {A B : Finset ℕ} :
    A ∈ (if p then ({B} : Finset (Finset ℕ)) else ∅) ↔ p ∧ A = B := by
  by_cases h : p <;> simp [h]

def InvOddFinite (k : ℕ) : Prop :=
  let l := 2 * k - 3
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = k → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * k - 7 → A ∈ OddTop2Candidates k)

def oddTop2Family_of_finite {A : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (h : A ∈ OddTop2Candidates k) : OddTop2Family A k := by
  simp only [OddTop2Candidates,mem_union,mem_if_singleton,mem_image,mem_Icc] at h
  rcases h with ((((⟨m,hm,hA⟩ | h) | h) | h) | h)
  · exact Or.inl ⟨m,hm.1,by omega,hA.symm⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def tableRange8 (lo hi : ℕ) : Prop :=
  let l := 2 * 8 - 3
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = 8 → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 8 - 7 → A ∈ OddTop2Candidates 8)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_1_4 : tableRange8 1 4 := by
  unfold tableRange8
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_4_7 : tableRange8 4 7 := by
  unfold tableRange8
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_7_10 : tableRange8 7 10 := by
  unfold tableRange8
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table8_10_13 : tableRange8 10 13 := by
  unfold tableRange8
  decide +kernel

def invOddFinite8 : InvOddFinite 8 := by
  intro w hw
  have hw' := mem_Ico.mp hw
  change 1 ≤ w ∧ w < 13 at hw'
  by_cases h4 : w < 4
  · exact table8_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h7 : w < 7
  · exact table8_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h10 : w < 10
  · exact table8_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
  exact table8_10_13 w (mem_Ico.mpr ⟨by omega,by omega⟩)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def tableRange9 (lo hi : ℕ) : Prop :=
  let l := 2 * 9 - 3
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = 9 → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 9 - 7 → A ∈ OddTop2Candidates 9)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_1_4 : tableRange9 1 4 := by
  unfold tableRange9
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_4_7 : tableRange9 4 7 := by
  unfold tableRange9
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_7_10 : tableRange9 7 10 := by
  unfold tableRange9
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_10_13 : tableRange9 10 13 := by
  unfold tableRange9
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table9_13_15 : tableRange9 13 15 := by
  unfold tableRange9
  decide +kernel

def invOddFinite9 : InvOddFinite 9 := by
  intro w hw
  have hw' := mem_Ico.mp hw
  change 1 ≤ w ∧ w < 15 at hw'
  by_cases h4 : w < 4
  · exact table9_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h7 : w < 7
  · exact table9_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h10 : w < 10
  · exact table9_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h13 : w < 13
  · exact table9_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
  exact table9_13_15 w (mem_Ico.mpr ⟨by omega,by omega⟩)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def tableRange10 (lo hi : ℕ) : Prop :=
  let l := 2 * 10 - 3
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = 10 → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 10 - 7 → A ∈ OddTop2Candidates 10)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_1_4 : tableRange10 1 4 := by
  unfold tableRange10
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_4_7 : tableRange10 4 7 := by
  unfold tableRange10
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_7_10 : tableRange10 7 10 := by
  unfold tableRange10
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_10_13 : tableRange10 10 13 := by
  unfold tableRange10
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_13_16 : tableRange10 13 16 := by
  unfold tableRange10
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table10_16_17 : tableRange10 16 17 := by
  unfold tableRange10
  decide +kernel

def invOddFinite10 : InvOddFinite 10 := by
  intro w hw
  have hw' := mem_Ico.mp hw
  change 1 ≤ w ∧ w < 17 at hw'
  by_cases h4 : w < 4
  · exact table10_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h7 : w < 7
  · exact table10_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h10 : w < 10
  · exact table10_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h13 : w < 13
  · exact table10_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
  by_cases h16 : w < 16
  · exact table10_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
  exact table10_16_17 w (mem_Ico.mpr ⟨by omega,by omega⟩)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def tableRange11 (lo hi : ℕ) : Prop :=
  let l := 2 * 11 - 3
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = 11 → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 11 - 7 → A ∈ OddTop2Candidates 11)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_1_4 : tableRange11 1 4 := by
  unfold tableRange11
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_4_7 : tableRange11 4 7 := by
  unfold tableRange11
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_7_10 : tableRange11 7 10 := by
  unfold tableRange11
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_10_13 : tableRange11 10 13 := by
  unfold tableRange11
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_13_16 : tableRange11 13 16 := by
  unfold tableRange11
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table11_16_19 : tableRange11 16 19 := by
  unfold tableRange11
  decide +kernel

def invOddFinite11 : InvOddFinite 11 := by
  intro w hw
  have hw' := mem_Ico.mp hw
  change 1 ≤ w ∧ w < 19 at hw'
  by_cases h4 : w < 4
  · exact table11_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h7 : w < 7
  · exact table11_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h10 : w < 10
  · exact table11_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h13 : w < 13
  · exact table11_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
  by_cases h16 : w < 16
  · exact table11_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
  exact table11_16_19 w (mem_Ico.mpr ⟨by omega,by omega⟩)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def tableRange12 (lo hi : ℕ) : Prop :=
  let l := 2 * 12 - 3
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = 12 → 0 ∈ A →
      (l-1 ∈ A → T3_fast_card (2*l+1) A = 3 * 12 - 7 → A ∈ OddTop2Candidates 12)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_1_4 : tableRange12 1 4 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_4_7 : tableRange12 4 7 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_7_10 : tableRange12 7 10 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_10_13 : tableRange12 10 13 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_13_16 : tableRange12 13 16 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_16_19 : tableRange12 16 19 := by
  unfold tableRange12
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
private def table12_19_21 : tableRange12 19 21 := by
  unfold tableRange12
  decide +kernel

def invOddFinite12 : InvOddFinite 12 := by
  intro w hw
  have hw' := mem_Ico.mp hw
  change 1 ≤ w ∧ w < 21 at hw'
  by_cases h4 : w < 4
  · exact table12_1_4 w (mem_Ico.mpr ⟨by omega,h4⟩)
  by_cases h7 : w < 7
  · exact table12_4_7 w (mem_Ico.mpr ⟨by omega,h7⟩)
  by_cases h10 : w < 10
  · exact table12_7_10 w (mem_Ico.mpr ⟨by omega,h10⟩)
  by_cases h13 : w < 13
  · exact table12_10_13 w (mem_Ico.mpr ⟨by omega,h13⟩)
  by_cases h16 : w < 16
  · exact table12_13_16 w (mem_Ico.mpr ⟨by omega,h16⟩)
  by_cases h19 : w < 19
  · exact table12_16_19 w (mem_Ico.mpr ⟨by omega,h19⟩)
  exact table12_19_21 w (mem_Ico.mpr ⟨by omega,by omega⟩)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.FL

private def T3_modular_half {l w v : ℕ} (hl : Odd l) (hv : v < l)
    (h : (2*v)%l = w) : v = if w%2 = 0 then w/2 else (w+l)/2 := by
  obtain ⟨t,ht⟩ := hl
  by_cases hc : 2*v < l
  · rw [Nat.mod_eq_of_lt hc] at h
    simp only [if_pos (show w%2 = 0 by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    simp only [if_neg (show w%2≠0 by omega)]
    omega

private def odd_pattern_finite {A : Finset ℕ} {l w₁ w₂ v : ℕ} {U : Finset ℕ}
    (hq : 8 ≤ A.card) (hq' : A.card ≤ 12) (hl : l+3=2*A.card)
    (h0 : 0 ∈ A) (hbound : ∀ x ∈ A,x≤l) (hR : (R A).card = 3*A.card-7)
    (hw₁ : 0<w₁) (hw : w₁<w₂) (hw₂ : w₂<l) (hv : v<l) (hhalf : 2*v%l=w₂)
    (hU : U ⊆ range (Nat.gcd (w₂-w₁) l)) (hcU : U.card=(Nat.gcd (w₂-w₁) l-1)/2)
    (hnU : v%Nat.gcd (w₂-w₁) l ∉ U)
    (hA : A = T3_oddPattern l (w₂-w₁) (Nat.gcd (w₂-w₁) l) v U) :
    (l-1 ∈ A → OddTop2Family A A.card) := by
  have hfinite : InvOddFinite A.card := by
    have h : A.card=8 ∨ A.card=9 ∨ A.card=10 ∨ A.card=11 ∨ A.card=12 := by omega
    rcases h with h | h | h | h | h <;> rw [h]
    · exact invOddFinite8
    · exact invOddFinite9
    · exact invOddFinite10
    · exact invOddFinite11
    · exact invOddFinite12
  have hOdd : Odd l := ⟨A.card-2,by omega⟩
  have hcanon := T3_modular_half hOdd hv hhalf
  unfold InvOddFinite at hfinite
  dsimp only at hfinite
  rw [show 2*A.card-3=l by omega] at hfinite
  have htab := hfinite w₁ (mem_Ico.mpr ⟨hw₁,by omega⟩) w₂ (mem_Ico.mpr ⟨hw,hw₂⟩)
  rw [← hcanon] at htab
  have hUm : U ⊆ (range (Nat.gcd (w₂-w₁) l)).erase (v%Nat.gcd (w₂-w₁) l) := by
    intro u hu
    exact mem_erase.mpr ⟨fun h => hnU (h ▸ hu),hU hu⟩
  have htab := htab U (mem_powersetCard.mpr ⟨hUm,hcU⟩)
  rw [← hA] at htab
  have hf : T3_fast_card (2*l+1) A = 3*A.card-7 := by
    rw [T3_fast_card_eq_of_bound hbound (by omega),hR]
  exact fun h => oddTop2Family_of_finite (by omega) (htab rfl h0 h hf)

private def odd_classification
    (hTwoGap : two_gap_stmt) (hDecomp : two_gap_decomp_stmt)
    {A : Finset ℕ} {l : ℕ} (hq : 8≤A.card) (hl : l+3=2*A.card)
    (h0 : 0∈ A) (hTop : l∈ A) (hbound : ∀ x ∈ A,x≤l)
    (hg : A.gcd id=1) (hR : (R A).card=3*A.card-7) :
    (l-1 ∈ A → OddTop2Family A A.card) := by
  have hgap := hTwoGap A l (by omega) h0 hTop hbound hg hl.le
  obtain ⟨hwCard,hnd⟩ := T3_eq_no_double (by omega) hl h0 hTop hbound hgap hR
  by_cases hh : A.card≤12
  · obtain ⟨w₁,w₂,v,U,hw,hw₂,hW,hv,hhalf,hU,hUc,hUs,hA⟩ :=
      hDecomp A l h0 hTop hbound hl hwCard
    have hw₁ : 0<w₁ := by
      have hm : w₁ ∈ gapSet A l := by rw [hW]; simp
      have hn : w₁ ∉ A := (mem_filter.mp hm).2.1
      by_contra! h
      exact hn (show w₁=0 by omega ▸ h0)
    exact odd_pattern_finite hq hh hl h0 hbound hR hw₁ hw hw₂ hv hhalf hU hUc hUs hA
  · have hc := inv_odd_core hTwoGap hDecomp (by omega) hl h0 hTop hbound hg hR
    exact fun h => odd_large_top2 (by omega) hl hbound hTop h hwCard hnd hc

private def adjacent_gcd {A : Finset ℕ} {u : ℕ} (h : u∈ A) (h' : u+1∈ A) :
    A.gcd id=1 := by
  have hd := Nat.dvd_sub (Finset.gcd_dvd (f:=id) h') (Finset.gcd_dvd (f:=id) h)
  change A.gcd id ∣ u+1-u at hd
  rw [show u+1-u=1 by omega] at hd
  exact Nat.dvd_one.mp hd

def inv_t2_from
    (hTwoGap : two_gap_stmt) (hDecomp : two_gap_decomp_stmt) : InvT2 := by
  intro A hq h0 ⟨h1,hTop,hbound⟩ hR
  let l := 2*A.card-3
  have hl : l+3=2*A.card := by dsimp [l]; omega
  have hg := adjacent_gcd h1 (show (2*A.card-4)+1 ∈ A by
    rwa [show 2*A.card-4+1=2*A.card-3 by omega])
  have h1' : l-1∈ A := by rwa [show l-1=2*A.card-4 by omega]
  exact (odd_classification hTwoGap hDecomp hq hl h0 hTop hbound hg hR) h1'

end OMA.FL.S2

namespace OMA.FL.B2
open Finset

section Abstract
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)

include AI₁ CV₂ in

def step_in {x : G} (hx : x ∈ P) (hne : x + x ≠ w₁) : x + (w₂ - w₁) ∈ P := by
  have h1 : w₁ - x ∉ P := fun h => hne (AI₁ x hx h)
  rcases CV₂ (w₁ - x) with h | h
  · exact absurd h h1
  · rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel] at h

include AI₂ CV₁ in

def step_out {x : G} (hx : x ∉ P) (hne : (w₁ - x) + (w₁ - x) ≠ w₂) :
    x + (w₂ - w₁) ∉ P := by
  intro h
  have h1 : w₁ - x ∈ P := (CV₁ x).resolve_left hx
  exact hne (AI₂ _ h1 (by rwa [show w₂ - (w₁ - x) = x + (w₂ - w₁) by abel]))

def half_mem_of_CV {c w : G} (hc : c + c = w) (CV : ∀ x, x ∈ P ∨ w - x ∈ P) : c ∈ P := by
  rcases CV c with h | h
  · exact h
  · rwa [show w - c = c by rw [← hc]; abel] at h

include AI₂ CV₁ in

def end_out (h12 : w₁ ≠ w₂) {c : G} (hc : c + c = w₁) : c + (w₂ - w₁) ∉ P := by
  intro h
  have hcP := half_mem_of_CV P hc CV₁
  exact h12 (by rw [← hc]; exact AI₂ c hcP (by rwa [show w₂ - c = c + (w₂ - w₁) by rw [← hc]; abel]))

include AI₁ CV₂ in

def start_out (h12 : w₁ ≠ w₂) {v : G} (hv : v + v = w₂) : v - (w₂ - w₁) ∉ P := by
  intro h
  have hvP := half_mem_of_CV P hv CV₂
  exact h12 (by rw [← hv]; exact (AI₁ v hvP (by rwa [show w₁ - v = v - (w₂ - w₁) by rw [← hv]; abel])).symm)

def half_iff {v : G} (hv : v + v = w₂) (t : ℕ) :
    (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ ↔ (2 * t + 1) • (w₂ - w₁) = 0 := by
  constructor
  · intro h
    have : (2 * t + 1) • (w₂ - w₁) = (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) - w₁ - (v + v - w₂) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel
  · intro h
    have : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) = w₁ + (v + v - w₂) + (2 * t + 1) • (w₂ - w₁) := by
      rw [add_smul, mul_smul, two_smul, one_smul]; abel
    rw [this, h, hv]; abel

end Abstract

section Arcs
variable {G : Type*} [AddCommGroup G] (P : Set G) {w₁ w₂ : G}
  (AI₁ : ∀ x, x ∈ P → w₁ - x ∈ P → x + x = w₁)
  (AI₂ : ∀ x, x ∈ P → w₂ - x ∈ P → x + x = w₂)
  (CV₁ : ∀ x, x ∈ P ∨ w₁ - x ∈ P) (CV₂ : ∀ x, x ∈ P ∨ w₂ - x ∈ P)
  (h12 : w₁ ≠ w₂) (hn : 0 < addOrderOf (w₂ - w₁))

def nsmul_d_eq_zero_iff (k : ℕ) : k • (w₂ - w₁) = 0 ↔ (addOrderOf (w₂ - w₁)) ∣ k :=
  addOrderOf_dvd_iff_nsmul_eq_zero.symm

include AI₁ CV₂ in

def arc_mem_upto {v : G} (hv : v + v = w₂) (T : ℕ)
    (hT : ∀ t < T, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1) : ∀ t ≤ T, v + t • (w₂ - w₁) ∈ P := by
  intro t ht
  induction t with
  | zero => simpa using half_mem_of_CV P hv CV₂
  | succ t ih =>
    have hmem := ih (by omega)
    have hne : (v + t • (w₂ - w₁)) + (v + t • (w₂ - w₁)) ≠ w₁ := by
      rw [Ne, half_iff hv t, nsmul_d_eq_zero_iff]; exact hT t (by omega)
    have := step_in P AI₁ CV₂ hmem hne
    rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in

def order_odd {v : G} (hv : v + v = w₂) : Odd (addOrderOf (w₂ - w₁)) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have hT : ∀ t < (addOrderOf (w₂ - w₁)) - 1, ¬ (addOrderOf (w₂ - w₁)) ∣ 2 * t + 1 := by
    intro t _ hdvd
    have := (even_iff_two_dvd.mp hodd).trans hdvd
    omega
  have hmem := arc_mem_upto P AI₁ CV₂ hv ((addOrderOf (w₂ - w₁)) - 1) hT ((addOrderOf (w₂ - w₁)) - 1) le_rfl
  have hstart := start_out P AI₁ CV₂ h12 hv
  apply hstart
  have : ((addOrderOf (w₂ - w₁)) - 1) • (w₂ - w₁) = -(w₂ - w₁) := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel hn, addOrderOf_nsmul_eq_zero]
  rwa [this, ← sub_eq_add_neg] at hmem

include AI₁ CV₂ h12 hn in

def arc_mem {v : G} (hv : v + v = w₂) : ∀ t ≤ ((addOrderOf (w₂ - w₁)) - 1) / 2, v + t • (w₂ - w₁) ∈ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  apply arc_mem_upto P AI₁ CV₂ hv
  intro t ht hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  obtain ⟨j, hj⟩ := hodd
  omega

include AI₁ AI₂ CV₁ CV₂ h12 hn in

def arc_out {v : G} (hv : v + v = w₂) :
    ∀ t, ((addOrderOf (w₂ - w₁)) - 1) / 2 < t → t < (addOrderOf (w₂ - w₁)) → v + t • (w₂ - w₁) ∉ P := by
  have hodd := order_odd P AI₁ CV₂ h12 hn hv
  obtain ⟨j, hj⟩ := hodd
  intro t ht1 ht2
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hbase : t = ((addOrderOf (w₂ - w₁)) - 1) / 2
    · subst hbase
      have hc : (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) + (v + (((addOrderOf (w₂ - w₁)) - 1) / 2) • (w₂ - w₁)) = w₁ := by
        rw [half_iff hv, nsmul_d_eq_zero_iff]
        rw [show 2 * (((addOrderOf (w₂ - w₁)) - 1) / 2) + 1 = (addOrderOf (w₂ - w₁)) by omega]
      have := end_out P AI₂ CV₁ h12 hc
      rw [succ_nsmul, ← add_assoc]; exact this
    · have hprev := ih (by omega) (by omega)
      have hne : (w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁))) ≠ w₂ := by
        intro h
        have h2 : (2 * t + 2) • (w₂ - w₁) = 0 := by
          have : (2 * t + 2) • (w₂ - w₁) = -(((w₁ - (v + t • (w₂ - w₁))) + (w₁ - (v + t • (w₂ - w₁)))) - w₂) - ((v + v) - w₂) := by
            rw [add_smul, mul_smul, two_smul, two_smul]; abel
          rw [this, h, hv]; abel
        rw [nsmul_d_eq_zero_iff] at h2
        have hcop : Nat.Coprime (addOrderOf (w₂ - w₁)) 2 :=
          Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
        have : (addOrderOf (w₂ - w₁)) ∣ t + 1 := hcop.dvd_of_dvd_mul_right (by rw [show (t + 1) * 2 = 2 * t + 2 by ring]; exact h2)
        have := Nat.le_of_dvd (by omega) this
        omega
      have := step_out P AI₂ CV₁ hprev hne
      rwa [succ_nsmul, ← add_assoc]

include AI₁ CV₂ h12 hn in

def coset_mem {v₀ : G} (hv₀ : v₀ + v₀ = w₂) {x : G} (hx : x ∈ P)
    (hoff : ∀ v, v + v = w₂ → ∀ t : ℕ, x ≠ v + t • (w₂ - w₁)) :
    ∀ t : ℕ, x + t • (w₂ - w₁) ∈ P := by
  obtain ⟨j, hj⟩ := order_odd P AI₁ CV₂ h12 hn hv₀
  have hnd : (addOrderOf (w₂ - w₁)) • (w₂ - w₁) = 0 := addOrderOf_nsmul_eq_zero _
  intro t
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    have hne : (x + t • (w₂ - w₁)) + (x + t • (w₂ - w₁)) ≠ w₁ := by
      intro hc
      set c := x + t • (w₂ - w₁) with hcdef
      set s := ((addOrderOf (w₂ - w₁)) - 1) / 2
      have h2s : (2 * s + 1) • (w₂ - w₁) = 0 := by
        rw [show 2 * s + 1 = (addOrderOf (w₂ - w₁)) by omega]; exact hnd
      have hv : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = w₂ := by
        have : (c - s • (w₂ - w₁)) + (c - s • (w₂ - w₁)) = (c + c) - w₁ + w₂ - (2 * s + 1) • (w₂ - w₁) := by
          rw [add_smul, mul_smul, two_smul, one_smul]; abel
        rw [this, hc, h2s]; abel
      apply hoff _ hv (s + ((addOrderOf (w₂ - w₁)) - 1) * t)
      have hnt : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = 0 := by rw [mul_comm, mul_smul, hnd, smul_zero]
      have : c - s • (w₂ - w₁) + (s + ((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) = x + ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) := by
        rw [hcdef, add_smul]
        have : ((addOrderOf (w₂ - w₁)) * t) • (w₂ - w₁) = (((addOrderOf (w₂ - w₁)) - 1) * t) • (w₂ - w₁) + t • (w₂ - w₁) := by
          rw [← add_smul]; congr 1
          rcases Nat.eq_zero_or_pos t with h | h
          · subst h; simp
          · have : 1 ≤ (addOrderOf (w₂ - w₁)) := hn
            nlinarith [Nat.sub_add_cancel this]
        rw [this]; abel
      rw [this, hnt, add_zero]
    have := step_in P AI₁ CV₂ ih hne
    rwa [succ_nsmul, ← add_assoc]

end Arcs

section Interface
variable {A : Finset ℕ} {l : ℕ}

def two_gap_setup (hA : ∀ a ∈ A, a ≤ l) (hlk : l + 3 ≤ 2 * A.card) (hl0 : 0 < l)
    {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l) (h12 : w₁ ≠ w₂) :
    haveI : NeZero l := ⟨by omega⟩
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₁) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) → (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l)) → x + x = w₂) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₁ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (∀ x, x ∈ (↑(Pmod A l) : Set (ZMod l)) ∨ (w₂ : ZMod l) - x ∈ (↑(Pmod A l) : Set (ZMod l))) ∧
    (w₁ : ZMod l) ≠ w₂ ∧ 0 < addOrderOf ((w₂ : ZMod l) - w₁) ∧ ∃ v : ZMod l, v + v = w₂ := by
  haveI : NeZero l := ⟨by omega⟩
  obtain ⟨cv1, -⟩ := gap_CV_half hA hlk h1
  obtain ⟨cv2, v, -, hv⟩ := gap_CV_half hA hlk h2
  refine ⟨fun x hx hy => gap_AI hA h1 x hx hy, fun x hx hy => gap_AI hA h2 x hx hy,
    fun x => cv1 x, fun x => cv2 x, ?_, addOrderOf_pos _, v, hv⟩
  intro h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_Wset.mp h1).1,
    Nat.mod_eq_of_lt (mem_Wset.mp h2).1] at h
  exact h12 h

def two_gap_order_odd (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) : Odd (addOrderOf ((w₂ : ZMod l) - w₁)) := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  exact order_odd _ AI1 CV2 hne hn hv

def two_gap_arc_mem (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, t ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 →
      v + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht
  exact arc_mem _ AI1 CV2 hne hn hv t ht

def two_gap_arc_out (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂ : ZMod l) - w₁) →
      v + t • ((w₂ : ZMod l) - w₁) ∉ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, -⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro v hv t ht1 ht2
  exact arc_out _ AI1 AI2 CV1 CV2 hne hn hv t ht1 ht2

def two_gap_coset (hA : ∀ a ∈ A, a ≤ l) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hlk : l + 3 ≤ 2 * A.card) {w₁ w₂ : ℕ} (h1 : w₁ ∈ Wset A l) (h2 : w₂ ∈ Wset A l)
    (h12 : w₁ ≠ w₂) :
    ∀ x ∈ Pmod A l, (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁)) → ∀ t : ℕ, x + t • ((w₂ : ZMod l) - w₁) ∈ Pmod A l := by
  have hl0 : 0 < l := by have := (mem_Wset.mp h1).1; omega
  obtain ⟨AI1, AI2, CV1, CV2, hne, hn, v, hv⟩ := two_gap_setup hA hlk hl0 h1 h2 h12
  intro x hx hoff t
  exact coset_mem _ AI1 CV2 hne hn hv hx hoff t

end Interface

end OMA.FL.B2

namespace OMA.FL
open Finset

def OrbitPrims (A : Finset ℕ) (l w₁ w₂ : ℕ) : Prop :=
  Odd (addOrderOf ((w₂ : ZMod l) - w₁)) ∧
  (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ, t ≤ (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 →
      v + t • ((w₂ : ZMod l) - w₁) ∈ B2.Pmod A l) ∧
  (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      (addOrderOf ((w₂ : ZMod l) - w₁) - 1) / 2 < t → t < addOrderOf ((w₂ : ZMod l) - w₁) →
      v + t • ((w₂ : ZMod l) - w₁) ∉ B2.Pmod A l) ∧
  (∀ x ∈ B2.Pmod A l, (∀ v : ZMod l, v + v = (w₂ : ZMod l) → ∀ t : ℕ,
      x ≠ v + t • ((w₂ : ZMod l) - w₁)) → ∀ t : ℕ, x + t • ((w₂ : ZMod l) - w₁) ∈ B2.Pmod A l)

def mem_of_pmod (A : Finset ℕ) (l x : ℕ) (h0 : 0 ∈ A) (hle : ∀ a ∈ A, a ≤ l) (hx : x < l)
    (hP : (x : ZMod l) ∈ B2.Pmod A l) : x ∈ A := by
  simp only [B2.Pmod, mem_image] at hP
  obtain ⟨a, ha, hax⟩ := hP
  rw [ZMod.natCast_eq_natCast_iff'] at hax
  have hal := hle a ha
  rcases lt_or_eq_of_le hal with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hx] at hax; rwa [← hax]
  · subst h; rw [Nat.mod_self, Nat.mod_eq_of_lt hx] at hax; rw [← hax]; exact h0

def pmod_of_mem (A : Finset ℕ) (l x : ℕ) (hx : x ∈ A) : (x : ZMod l) ∈ B2.Pmod A l := by
  simp only [B2.Pmod, mem_image]; exact ⟨x, hx, rfl⟩

def half_unique {l : ℕ} (hl : Odd l) {v v' w : ZMod l} (hv : v + v = w) (hv' : v' + v' = w) :
    v = v' := by
  have h2 : IsUnit (2 : ZMod l) := by
    rw [show (2 : ZMod l) = ((2 : ℕ) : ZMod l) by norm_num, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_two_left.2 hl
  have : (2 : ZMod l) * v = 2 * v' := by rw [two_mul, two_mul, hv, hv']
  exact h2.mul_left_cancel this

def gcd_mem_multiples {l : ℕ} [NeZero l] (dn : ℕ) :
    ∃ s : ℕ, ((Nat.gcd dn l : ℕ) : ZMod l) = s • (dn : ZMod l) := by
  have hg : ((Nat.gcd dn l : ℕ) : ℤ) = dn * Nat.gcdA dn l + l * Nat.gcdB dn l := Nat.gcd_eq_gcd_ab dn l
  refine ⟨(Nat.gcdA dn l : ZMod l).val, ?_⟩
  have hcast : ((Nat.gcd dn l : ℕ) : ZMod l) = (dn : ZMod l) * (Nat.gcdA dn l : ZMod l) := by
    have := congrArg (fun z : ℤ => (z : ZMod l)) hg
    push_cast at this; rw [this, ZMod.natCast_self, zero_mul, add_zero]
  rw [hcast, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

def decomp_of_prims (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A) (hle : ∀ a ∈ A, a ≤ l)
    (hlk : l + 3 = 2 * A.card) (hW : (gapSet A l).card = 2)
    (hprims : ∀ w₁ w₂, w₁ ∈ gapSet A l → w₂ ∈ gapSet A l → w₁ < w₂ → OrbitPrims A l w₁ w₂) :
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) := by
  classical
  obtain ⟨x, y, hxy, hxyW⟩ := card_eq_two.1 hW
  obtain ⟨w₁, w₂, h12, hWeq⟩ : ∃ w₁ w₂, w₁ < w₂ ∧ gapSet A l = {w₁, w₂} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hxyW⟩
    · exact ⟨y, x, h, by rw [hxyW, pair_comm]⟩
  have hw₁ : w₁ ∈ gapSet A l := by rw [hWeq]; simp
  have hw₂ : w₂ ∈ gapSet A l := by rw [hWeq]; simp
  have hw₂l : w₂ < l := by
    have := (mem_filter.1 hw₂).1; exact mem_range.1 this
  obtain ⟨hodd, harc, hout, hcos⟩ := hprims w₁ w₂ hw₁ hw₂ h12
  have hlpos : 0 < l := by omega
  haveI : NeZero l := ⟨by omega⟩
  have hlodd : Odd l := ⟨A.card - 2, by omega⟩
  set dn := w₂ - w₁ with hdn
  have hdnpos : 0 < dn := by omega
  have hdnl : dn < l := by omega
  have hd : ((w₂ : ZMod l) - w₁) = (dn : ZMod l) := by rw [hdn, Nat.cast_sub h12.le]
  set m := Nat.gcd dn l with hm
  have hmpos : 0 < m := Nat.gcd_pos_of_pos_left _ hdnpos
  have hmdl : m ∣ l := Nat.gcd_dvd_right dn l
  have hmdd : m ∣ dn := Nat.gcd_dvd_left dn l
  set h := l / m with hh
  have hlmh : l = m * h := (Nat.mul_div_cancel' hmdl).symm
  have hn : addOrderOf ((w₂ : ZMod l) - w₁) = h := by
    rw [hd, ZMod.addOrderOf_coe dn (by omega), Nat.gcd_comm]
  rw [hn] at hodd harc hout
  simp only [hd] at harc hout hcos
  have hh3 : 3 ≤ h := by
    obtain ⟨j, hj⟩ := hodd
    have hne1 : h ≠ 1 := by
      intro h1
      have : addOrderOf (dn : ZMod l) = 1 := by rw [← hd, hn, h1]
      rw [AddMonoid.addOrderOf_eq_one_iff, ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd hdnpos this) (by omega)
    omega
  set vn := (w₂ * ((l + 1) / 2)) % l with hvn
  have hvnl : vn < l := Nat.mod_lt _ hlpos
  have h2v : ((2 * vn : ℕ) : ZMod l) = (w₂ : ZMod l) := by
    have : 2 * ((l + 1) / 2) = l + 1 := by obtain ⟨j, hj⟩ := hlodd; omega
    rw [ZMod.natCast_eq_natCast_iff', hvn, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      show 2 * (w₂ * ((l + 1) / 2)) = w₂ * l + w₂ by rw [mul_left_comm, this]; ring]
    simp [Nat.add_mod]
  have hvhalf : (vn : ZMod l) + (vn : ZMod l) = (w₂ : ZMod l) := by
    rw [← h2v]; push_cast; ring
  have h2vmod : (2 * vn) % l = w₂ := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2v
    rwa [Nat.mod_eq_of_lt hw₂l] at this
  have toA : ∀ z, z < l → (z : ZMod l) ∈ B2.Pmod A l → z ∈ A := fun z hz hP =>
    mem_of_pmod A l z h0 hle hz hP
  obtain ⟨s, hs⟩ := gcd_mem_multiples (l := l) dn
  have coset : ∀ a, a < l → (∀ t : ℕ, (a : ZMod l) + t • (dn : ZMod l) ∈ B2.Pmod A l) →
      ∀ i, i < h → a % m + i * m ∈ A := by
    intro a ha hall i hi
    have hamh : a / m < h := by
      rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at ha; linarith [mul_comm h m]
    have hlt : a % m + i * m < l := by
      have := Nat.mod_lt a hmpos
      rw [hlmh]; nlinarith
    apply toA _ hlt
    have hkey : ((a % m + i * m : ℕ) : ZMod l) = (a : ZMod l) + ((i + h - a / m) * s) • (dn : ZMod l) := by
      rw [mul_nsmul', ← hs, nsmul_eq_mul]
      have e1 : a % m + a / m * m = a := Nat.mod_add_div' a m
      have e3 : (i + h - a / m) * m + (a / m) * m = (i + h) * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have e4 : (i + h) * m = i * m + h * m := Nat.add_mul i h m
      have enat : a % m + i * m + h * m = a + (i + h - a / m) * m := by omega
      have e2 : ((h * m : ℕ) : ZMod l) = 0 := by rw [mul_comm, ← hlmh, ZMod.natCast_self]
      have := congrArg (fun z : ℕ => (z : ZMod l)) enat
      simp only [Nat.cast_add, Nat.cast_mul] at this
      rw [show ((h : ZMod l) * (m : ZMod l)) = ((h * m : ℕ) : ZMod l) by push_cast; ring, e2, add_zero] at this
      push_cast
      rw [this]
      try (congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring)
    rw [hkey]; exact hall _
  have arcmem : ∀ i, i < (h + 1) / 2 → (vn + i * dn) % l ∈ A := by
    intro i hi
    apply toA _ (Nat.mod_lt _ hlpos)
    have : (((vn + i * dn) % l : ℕ) : ZMod l) = (vn : ZMod l) + i • (dn : ZMod l) := by
      rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
    rw [this]; exact harc _ hvhalf i (by obtain ⟨j, hj⟩ := hodd; omega)
  set U := (range m).filter (fun u => ∀ i, i < h → u + i * m ∈ A) with hU
  have hmodl : ∀ z, z % l % m = z % m := fun z => Nat.mod_mod_of_dvd z hmdl
  have arcres : ∀ i, (vn + i * dn) % l % m = vn % m := by
    intro i; rw [hmodl]
    obtain ⟨c, hc⟩ := hmdd
    rw [hc, show vn + i * (m * c) = vn + m * (i * c) by ring, Nat.add_mul_mod_self_left]
  have hcosI : ∀ u ∈ U, ∀ i, i < h → u + i * m ∈ A := fun u hu => (mem_filter.1 hu).2
  have hvU : vn % m ∉ U := by
    intro hv
    set t₀ := (h + 1) / 2
    have ht₀ : t₀ < h := by omega
    set y := (vn + t₀ * dn) % l
    have hyl : y < l := Nat.mod_lt _ hlpos
    have hyA : y ∈ A := by
      have e : y = y % m + (y / m) * m := (Nat.mod_add_div' y m).symm
      rw [e, show y % m = vn % m from arcres t₀]
      apply hcosI _ hv
      rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hyl; linarith [mul_comm h m]
    have hyP := pmod_of_mem A l y hyA
    have : ((y : ℕ) : ZMod l) = (vn : ZMod l) + t₀ • (dn : ZMod l) := by
      simp only [y]; rw [ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
    rw [this] at hyP
    exact hout _ hvhalf t₀ (by obtain ⟨j, hj⟩ := hodd; omega) ht₀ hyP
  set C := (U ×ˢ range h).image fun p : ℕ × ℕ => p.1 + p.2 * m with hC
  set Arc := (range ((h + 1) / 2)).image fun i => (vn + i * dn) % l with hArc
  have hAeq : A = insert l (C ∪ Arc) := by
    ext a
    simp only [mem_insert, mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · intro ha
      by_cases hal : a = l
      · exact Or.inl hal
      right
      have hal' : a < l := lt_of_le_of_ne (hle a ha) hal
      have haP := pmod_of_mem A l a ha
      by_cases hon : ∃ v' : ZMod l, v' + v' = (w₂ : ZMod l) ∧ ∃ t : ℕ, (a : ZMod l) = v' + t • (dn : ZMod l)
      · obtain ⟨v', hv', t, hat⟩ := hon
        have hvv : v' = (vn : ZMod l) := half_unique hlodd hv' hvhalf
        subst hvv
        have hnord : addOrderOf (dn : ZMod l) = h := by rw [← hd, hn]
        set t' := t % h
        have ht' : (a : ZMod l) = (vn : ZMod l) + t' • (dn : ZMod l) := by
          rw [hat, show t' = t % addOrderOf (dn : ZMod l) by rw [hnord], mod_addOrderOf_nsmul]
        have ht'h : t' < h := Nat.mod_lt _ (by omega)
        by_cases hsmall : t' < (h + 1) / 2
        · right
          refine ⟨t', hsmall, ?_⟩
          have : (((vn + t' * dn) % l : ℕ) : ZMod l) = (a : ZMod l) := by
            rw [ht', ZMod.natCast_mod, nsmul_eq_mul]; push_cast; ring
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt hal'] at this
          exact this
        · exfalso
          rw [ht'] at haP
          exact hout _ hvhalf t' (by obtain ⟨j, hj⟩ := hodd; omega) ht'h haP
      · push Not at hon
        have hall := hcos _ haP (fun v' hv' t h' => hon v' hv' t h')
        left
        refine ⟨a % m, a / m, ⟨?_, ?_⟩, Nat.mod_add_div' a m⟩
        · exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hmpos), coset a hal' hall⟩
        · rw [Nat.div_lt_iff_lt_mul hmpos]; rw [hlmh] at hal'; linarith [mul_comm h m]
    · rintro (rfl | ⟨u, i, ⟨hu, hi⟩, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact hl
      · exact hcosI u hu i hi
      · exact arcmem i hi
  have hCcard : C.card = U.card * h := by
    rw [hC, card_image_of_injOn, card_product, card_range]
    intro p hp q hq hpq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hq
    have hpu : p.1 < m := mem_range.1 (mem_filter.1 hp.1).1
    have hqu : q.1 < m := mem_range.1 (mem_filter.1 hq.1).1
    simp only at hpq
    have h1 : p.1 = q.1 := by
      have := congrArg (· % m) hpq; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpu,
        Nat.mod_eq_of_lt hqu] at this; exact this
    have h2 : p.2 = q.2 := by
      rw [h1] at hpq; exact Nat.eq_of_mul_eq_mul_right hmpos (by omega)
    exact Prod.ext h1 h2
  have hArccard : Arc.card = (h + 1) / 2 := by
    rw [hArc, card_image_of_injOn, card_range]
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only at hij
    have hc := congrArg (fun z : ℕ => (z : ZMod l)) hij
    simp only [ZMod.natCast_mod] at hc
    push_cast at hc
    have : i • (dn : ZMod l) = j • (dn : ZMod l) := by
      rw [nsmul_eq_mul, nsmul_eq_mul]; linear_combination hc
    have hnord : addOrderOf (dn : ZMod l) = h := by rw [← hd, hn]
    exact nsmul_injOn_Iio_addOrderOf (by rw [hnord]; simp; omega) (by rw [hnord]; simp; omega) this
  have hdisj : Disjoint C Arc := by
    rw [disjoint_left]
    intro z hz hz'
    simp only [hC, hArc, mem_image, mem_product, mem_range, Prod.exists] at hz hz'
    obtain ⟨u, i, ⟨hu, hi⟩, rfl⟩ := hz
    obtain ⟨j, hj, hj'⟩ := hz'
    have hum : u < m := mem_range.1 (mem_filter.1 hu).1
    have := congrArg (· % m) hj'
    simp only [arcres, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hum] at this
    exact hvU (this ▸ hu)
  have hlnot : l ∉ C ∪ Arc := by
    simp only [mem_union, hC, hArc, mem_image, mem_product, mem_range, Prod.exists, not_or]
    constructor
    · rintro ⟨u, i, ⟨hu, hi⟩, he⟩
      have hum : u < m := mem_range.1 (mem_filter.1 hu).1
      rw [hlmh] at he; nlinarith
    · rintro ⟨j, -, he⟩
      have := Nat.mod_lt (vn + j * dn) hlpos; omega
  have hcardA : A.card = 1 + U.card * h + (h + 1) / 2 := by
    conv_lhs => rw [hAeq]
    rw [card_insert_of_notMem hlnot, card_union_of_disjoint hdisj, hCcard, hArccard]; ring
  have hUcard : U.card = (m - 1) / 2 := by
    obtain ⟨j, hj⟩ := hodd
    have h2 : (h + 1) / 2 = j + 1 := by omega
    rw [h2] at hcardA
    have e : (2 * U.card + 1) * h = m * h := by
      have : l + 3 = 2 * (1 + U.card * h + (j + 1)) := by rw [← hcardA]; exact hlk
      rw [hlmh] at this; nlinarith
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < h) e
    omega
  refine ⟨w₁, w₂, vn, U, h12, hw₂l, hWeq, hvnl, h2vmod, filter_subset _ _, hUcard, hvU, ?_⟩
  exact hAeq

def two_gap_decomp_proved : ∀ (A : Finset ℕ) (l : ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    l + 3 = 2 * A.card → (gapSet A l).card = 2 →
    ∃ w₁ w₂ v : ℕ, ∃ U : Finset ℕ, w₁ < w₂ ∧ w₂ < l ∧ gapSet A l = {w₁, w₂} ∧ v < l ∧
      (2 * v) % l = w₂ ∧ U ⊆ range (Nat.gcd (w₂ - w₁) l) ∧
      U.card = (Nat.gcd (w₂ - w₁) l - 1) / 2 ∧ v % Nat.gcd (w₂ - w₁) l ∉ U ∧
      A = insert l (((U ×ˢ range (l / Nat.gcd (w₂ - w₁) l)).image
              fun p => p.1 + p.2 * Nat.gcd (w₂ - w₁) l) ∪
            ((range ((l / Nat.gcd (w₂ - w₁) l + 1) / 2)).image fun i => (v + i * (w₂ - w₁)) % l)) := by
  intro A l h0 hl hle hlk hW
  apply decomp_of_prims A l h0 hl hle hlk hW
  intro w₁ w₂ h1 h2 h12
  have hlk' : l + 3 ≤ 2 * A.card := le_of_eq hlk
  exact ⟨B2.two_gap_order_odd hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_arc_mem hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_arc_out hle h0 hl hlk' h1 h2 h12.ne,
    B2.two_gap_coset hle h0 hl hlk' h1 h2 h12.ne⟩

end OMA.FL
namespace OMA.FL.S2
open Finset OMA.FL

private def inv_two_gap : two_gap_stmt := by
  intro A l hk h0 hl hbound hg hlen
  have hc : A.card ≤ (range (l+1)).card :=
    card_le_card (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (hbound a ha)))
  rw [card_range] at hc
  exact B2.Wset_card_le_two hbound (by omega) hlen

def inv_t2 : InvT2 :=
  inv_t2_from inv_two_gap two_gap_decomp_proved

end OMA.FL.S2
namespace OMA.FL
open Finset B2

namespace InvEvenCtx
variable {A : Finset ℕ} {l : ℕ} (H : InvEvenCtx A l)

include H

end InvEvenCtx
end OMA.FL
namespace OMA.FL
open Finset B2

namespace InvEvenCtx
variable {A : Finset ℕ} {l : ℕ} (H : InvEvenCtx A l)
include H

end InvEvenCtx
end OMA.FL

namespace OMA.FL
open Finset

end OMA.FL
namespace OMA.FL
open Finset B2

namespace S2
open OMA.FL

end S2
end OMA.FL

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
  · -- (i) reflection and G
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
    · -- (ii)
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
    · -- (iii)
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

private def c4_filter_count {A : Finset ℕ} (hk : 10 ≤ A.card) :
    (A.filter (fun x => 2 * A.card ≤ x + 6)).card ≤ 2 ↔
      atRank A (A.card - 3) + 6 < 2 * A.card := by
  let r := atRank A (A.card - 3)
  have hr : r ∈ A := atRank_mem (by omega)
  have habove : (A.filter (r < ·)).card = 2 := by
    have h := atRank_above (A := A) (i := A.card - 3) (by omega)
    change (A.filter (r < ·)).card = _ at h
    omega
  constructor
  · intro h
    change r + 6 < 2 * A.card
    by_contra! hh
    have hs : insert r (A.filter (r < ·)) ⊆ A.filter (fun x => 2 * A.card ≤ x + 6) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hr,hh⟩
      · obtain ⟨hx,hrx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,by omega⟩
    have hle := card_le_card hs
    rw [card_insert_of_notMem (by simp), habove] at hle
    omega
  · intro hh
    change r + 6 < 2 * A.card at hh
    have hs : A.filter (fun x => 2 * A.card ≤ x + 6) ⊆ A.filter (r < ·) := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,by omega⟩
    exact (card_le_card hs).trans_eq habove

def region :
  ∀ (A : Finset ℕ) (l : ℕ), 10 ≤ A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) → (∀ (B : Finset ℕ) (m : ℕ), 3 ≤ B.card → B.card < A.card → B.card ≠ 7 → 0 ∈ B → m ∈ B → (∀ b ∈ B, b ≤ m) → B.gcd id = 1 → 2 * B.card ≤ m + 2 → 3 * B.card - 7 ≤ (restrictedSumset B).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (restrictedSumset A).card) → (A.filter (fun x => 2 * A.card ≤ x + 6)).card ≤ 2 → (2 * A.card - 8 ∈ A ∧ 2 * A.card - 7 ∈ A) → 3 * A.card - 7 ≤ (restrictedSumset A).card := by
  intro A l hk h0 hl hle hg hlarge hsec hBF hcrit hG hshort ht
  haveI : Fact CritS := ⟨hcrit⟩
  have hG' : G := fun B m h7 hN h2 hs => hG B m h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2 hs
  have hBF' : BF A.card := fun B m h3 hlt h7 hN h2 =>
    hBF B m h3 hlt h7 hN.1 hN.2.1 hN.2.2.1 hN.2.2.2 h2
  have hN : Normal A l := ⟨h0,hl,hle,hg⟩
  rcases engine_setup hG' p12 A l hk hN hlarge hsec hBF' with hdone | ⟨a,b,hctx,_,_,_⟩
  · exact hdone
  have hrd := (c4_filter_count hk).mp hshort
  obtain ⟨u,hu,hul,huL⟩ := hsec
  let m := atRank A (A.card-2)
  have hM := max_pair_data hN (by omega) (a:=u) ⟨u,hu,hul,le_rfl⟩
  change m ∈ A ∧ m < l ∧ u ≤ m ∧ _ at hM
  have htRank : atRank A (A.card-3) = 2*A.card-7 := by
    have hb : 2*A.card-7 ≤ atRank A (A.card-3) :=
      atRank_high_cover ht.2 (by omega) (fun j hj hj' he => by
        have hd : j=A.card-2 ∨ j=A.card-1 := by omega
        rcases hd with rfl | rfl
        · change 2*A.card-7=m at he
          have := hM.2.2.1
          omega
        · rw [atRank_max_of_mem hl hle] at he
          omega)
    omega
  have hprev : 2*(A.card-3)-2∈A := by
    rw [show 2*(A.card-3)-2=2*A.card-8 by omega]
    exact ht.1
  exact top_of_terminal_switch (p3 (p2_2 inv_t2)) hk hN hctx.2.2.2.2.1
    hctx.2.2.2.2.2.1 hM.1 hM.2.1 hlarge (by have := hM.2.2.1; omega)
    rfl hprev (by rw [htRank]; omega)

end OMA.FL.S2

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2_H4_R1_H1_R1_H4_R1_H1_R1.H1 := OMA.FL.S2.region
