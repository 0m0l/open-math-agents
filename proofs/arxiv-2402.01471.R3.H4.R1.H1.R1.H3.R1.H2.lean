import OMAReductions.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H3_R1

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

end OMA.FL

namespace OMA.FL.S2
open Finset OMA.FL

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

def E : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
    3 * A.card - 7 ≤ (R A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

def F : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → Normal A l → LD A l →
    3 * A.card - 7 ≤ (R A).card ∧
    ((R A).card = 3 * A.card - 7 →
      (A.card % 3 = 0 ∧ A = (range (A.card - 2)).filter (· % 3 = 0) ∪
        (Icc 1 (2 * A.card - 2)).filter (· % 3 = 1)) ∨
      (A.card % 3 = 1 ∧ A = (range (2 * A.card - 1)).filter (· % 3 = 0) ∪
        (Icc 1 (A.card - 3)).filter (· % 3 = 1)))

def P16 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 ≤ A.card → Normal A l → LD A l →
    A.filter (· ≤ 5) = {0, 1, 3, 5} → ¬ (A.filter (· ≤ 8) = {0, 1, 3, 5, 6, 8}) →
    3 * A.card - 5 ≤ (R A).card

end OMA.FL.S2
namespace OMA.FL

open Finset

def foldAt (b x : ℕ) : ℕ := min x (b - x)

def foldAt_le_half {b x : ℕ} (hx : x ≤ b) : foldAt b x ≤ b / 2 := by
  unfold foldAt
  rcases le_total x (b - x) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

def foldAt_eq_or_sum {b x y : ℕ} (hx : x ≤ b) (hy : y ≤ b)
    (h : foldAt b x = foldAt b y) : x = y ∨ x + y = b := by
  unfold foldAt at h
  rcases le_total x (b - x) with h₁ | h₁ <;>
    rcases le_total y (b - y) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_left h₁, min_eq_right h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_left h₂] at h
    omega
  · rw [min_eq_right h₁, min_eq_right h₂] at h
    omega

def foldAt_injOn {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    Set.InjOn (foldAt b) (↑(A.filter (· ≤ b)) : Set ℕ) := by
  intro x hx y hy heq
  have hx' := mem_filter.mp (show x ∈ A.filter (· ≤ b) from hx)
  have hy' := mem_filter.mp (show y ∈ A.filter (· ≤ b) from hy)
  rcases foldAt_eq_or_sum hx'.2 hy'.2 heq with h | h
  · exact h
  · by_contra hne
    exact hb (mem_R.mpr ⟨x, hx'.1, y, hy'.1, hne, h⟩)

def card_le_half_of_missing {A : Finset ℕ} {b : ℕ} (hb : b ∉ R A) :
    (A.filter (· ≤ b)).card ≤ b / 2 + 1 := by
  have hsub : (A.filter (· ≤ b)).image (foldAt b) ⊆ range (b / 2 + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  simpa [card_image_of_injOn (foldAt_injOn (A := A) hb)] using card_le_card hsub

def card_subset_card {A : Finset ℕ} {x y : ℕ} (h : x ≤ y) :
    (A.filter (· < x)).card ≤ (A.filter (· ≤ y)).card :=
  card_le_card (fun _ hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.le.trans h⟩)

def DensePrefix (A : Finset ℕ) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ A.card → i + 1 ≤ (A.filter (· < 2 * i)).card

def densePrefix_erase {A : Finset ℕ} {l : ℕ} (hl : l ∈ A)
    (hlarge : 2 * A.card ≤ l + 2) (hd : LocallyDense A) :
    DensePrefix (A.erase l) := by
  intro i hi hic
  rw [card_erase_of_mem hl] at hic
  have hcount := hd i hi (by omega)
  have heq : (A.erase l).filter (· < 2 * i) = A.filter (· < 2 * i) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, hx⟩
      exact ⟨ha, hx⟩
    · rintro ⟨ha, hx⟩
      exact ⟨⟨by omega, ha⟩, hx⟩
  rwa [heq]

def missing_even {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ} (hb : b ∉ R A)
    (htop : b + 2 ≤ 2 * A.card) : b % 2 = 0 := by
  by_contra hodd
  have hc := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    have he : 2 * (b / 2 + 1) = b + 1 := by omega
    simp only [he, Nat.lt_succ_iff]
  rw [heq] at hc
  have hupper := card_le_half_of_missing hb
  omega

def missing_card_eq {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).card = b / 2 + 1 := by
  have hEven := missing_even hd hb htop
  have hcount := hd (b / 2) (by omega) (by omega)
  have hle : 2 * (b / 2) ≤ b := by omega
  exact le_antisymm (card_le_half_of_missing hb)
    (hcount.trans (card_subset_card (A := A) hle))

def missing_fold_image {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    (A.filter (· ≤ b)).image (foldAt b) = range (b / 2 + 1) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by have := foldAt_le_half (mem_filter.mp hy).2; omega)
  · rw [card_range, card_image_of_injOn (foldAt_injOn (A := A) hb),
      missing_card_eq hd hb hpos htop]

def missing_pair_hit {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) : x ∈ A ∨ b - x ∈ A := by
  have hm : foldAt b x ∈ range (b / 2 + 1) :=
    mem_range.mpr (by have := foldAt_le_half hx; omega)
  rw [← missing_fold_image hd hb hpos htop] at hm
  obtain ⟨y, hy, heq⟩ := mem_image.mp hm
  have hya := mem_filter.mp hy
  rcases foldAt_eq_or_sum hx hya.2 heq.symm with h | h
  · exact Or.inl (h ▸ hya.1)
  · have : b - x = y := by omega
    exact Or.inr (this ▸ hya.1)

def missing_pair_iff {A : Finset ℕ} (hd : DensePrefix A) {b x : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card)
    (hx : x ≤ b) (hne : 2 * x ≠ b) : x ∈ A ↔ b - x ∉ A := by
  constructor
  · intro hxa hba
    apply hb
    exact mem_R.mpr ⟨x, hxa, b - x, hba, by omega, by omega⟩
  · intro h
    exact (missing_pair_hit hd hb hpos htop hx).resolve_right h

def missing_half_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 2 ≤ 2 * A.card) :
    b / 2 ∈ A := by
  have he := missing_even hd hb htop
  have hh : b - b / 2 = b / 2 := by omega
  simpa [hh] using missing_pair_hit hd hb hpos htop (x := b / 2) (by omega)

def missing_succ_mem {A : Finset ℕ} (hd : DensePrefix A) {b : ℕ}
    (hb : b ∉ R A) (hpos : 0 < b) (htop : b + 4 ≤ 2 * A.card) :
    b + 1 ∈ A := by
  by_contra h
  have he := missing_even hd hb (by omega)
  have hcount := hd (b / 2 + 1) (by omega) (by omega)
  have heq : A.filter (· < 2 * (b / 2 + 1)) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    by_cases hh : x = b + 1
    · subst x
      simp [h]
    · exact and_congr_right (fun _ => by omega)
  rw [heq, missing_card_eq hd hb hpos (by omega)] at hcount
  omega

def missing_gap {A : Finset ℕ} (hd : DensePrefix A) {b c : ℕ}
    (hb : b ∉ R A) (hc : c ∉ R A) (hb0 : 0 < b)
    (hbc : b < c) (htop : c + 2 ≤ 2 * A.card) :
    2 * b + 2 ≤ c := by
  have hbe := missing_even hd hb (by omega)
  have hce := missing_even hd hc htop
  by_contra hh
  have hmid : c / 2 ≤ b := by omega
  have hcm := missing_half_mem hd hc (by omega) htop
  let holes := (range (b + 1)).filter (· ∉ A)
  have hholes : holes.card = b / 2 := by
    have hsplit := card_filter_add_card_filter_not (s := range (b + 1)) (p := (· ∈ A))
    have heq : (range (b + 1)).filter (· ∈ A) = A.filter (· ≤ b) := by
      ext x
      simp only [mem_filter, mem_range, Nat.lt_succ_iff]
      exact and_comm
    rw [heq, missing_card_eq hd hb hb0 (by omega), card_range] at hsplit
    change b / 2 + 1 + holes.card = b + 1 at hsplit
    omega
  let right := (A.filter (· ≤ c)).filter (c - b ≤ ·)
  have himage : (insert (c / 2) holes).image (c - ·) = right := by
    ext x
    simp only [mem_image, mem_insert, mem_filter, mem_range, Nat.lt_succ_iff, holes, right]
    constructor
    · rintro ⟨y, hy | ⟨hy, hyn⟩, rfl⟩
      · subst y
        have heq : c - c / 2 = c / 2 := by omega
        change (c - c / 2 ∈ A ∧ c - c / 2 ≤ c) ∧ c - b ≤ c - c / 2
        rw [heq]
        exact ⟨⟨hcm, by omega⟩, by omega⟩
      · have hneq : 2 * (c - y) ≠ c := by
          intro he
          exact hyn (show y ∈ A from (show y = c / 2 by omega) ▸ hcm)
        have hmem := (missing_pair_iff hd hc (by omega) htop (x := c - y)
          (by omega) hneq).mpr (by simpa [Nat.sub_sub_self (show y ≤ c by omega)] using hyn)
        change (c - y ∈ A ∧ c - y ≤ c) ∧ c - b ≤ c - y
        exact ⟨⟨hmem, by omega⟩, by omega⟩
    · rintro ⟨⟨hx, hxc⟩, hxlow⟩
      refine ⟨c - x, ?_, Nat.sub_sub_self hxc⟩
      by_cases h : 2 * x = c
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, (missing_pair_iff hd hc (by omega) htop hxc h).mp hx⟩
  have hinj : Set.InjOn (c - ·) (↑(insert (c / 2) holes) : Set ℕ) := by
    intro x hx y hy he
    change c - x = c - y at he
    change x ∈ insert (c / 2) holes at hx
    change y ∈ insert (c / 2) holes at hy
    simp only [mem_insert, holes, mem_filter, mem_range] at hx hy
    rcases hx with rfl | ⟨hx, _⟩ <;> rcases hy with rfl | ⟨hy, _⟩ <;> omega
  have hright : right.card = b / 2 + 1 := by
    rw [← himage, card_image_of_injOn hinj, card_insert_of_notMem, hholes]
    simp [holes, hcm]
  have hsplit := card_filter_add_card_filter_not (s := A.filter (· ≤ c)) (p := (c - b ≤ ·))
  have hleft : (A.filter (· ≤ c)).filter (fun x => ¬ c - b ≤ x) =
      A.filter (· < c - b) := by
    ext x
    simp only [mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, _⟩, hxl⟩
      exact ⟨hx, hxl⟩
    · rintro ⟨hx, hxl⟩
      exact ⟨⟨hx, by omega⟩, hxl⟩
  rw [hleft, missing_card_eq hd hc (by omega) htop] at hsplit
  change right.card + (A.filter (· < c - b)).card = c / 2 + 1 at hsplit
  rw [hright] at hsplit
  have hstrict := hd ((c - b) / 2) (by omega) (by omega)
  have he : 2 * ((c - b) / 2) = c - b := by omega
  rw [he] at hstrict
  omega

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

def local_dense_of_LD {A : Finset ℕ} {l : ℕ} (hA : Normal A l) (hd : LD A l) :
    LocallyDense A := by
  intro i hi hk
  let j : Fin A.card := ⟨i,by omega⟩
  have ha := entry_mem A j
  have hc := card_below_entry A j
  have hcu := card_above_entry A j
  have hnon0 : entry A j≠0 := by
    intro he
    simp [he,j] at hc
    omega
  have hnmax : entry A j≠l := by
    intro he
    have hnone : A.filter (l<·)=∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      intro ⟨hx,hx'⟩
      exact (not_lt_of_ge (hA.2.2.1 x hx)) hx'
    rw [he,hnone,card_empty] at hcu
    dsimp [j] at hcu
    omega
  have hh := hd.1 (entry A j) ha hnon0 hnmax
  rw [hc] at hh
  dsimp [j] at hh hc
  have hsub : insert (entry A j) (A.filter (· < entry A j)) ⊆ A.filter (·<2*i) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨ha,hh⟩
    · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hx'.trans hh⟩
  have hcard := card_le_card hsub
  rwa [card_insert_of_notMem (by simp),hc] at hcard

def dense_data {A : Finset ℕ} {l : ℕ} (hk : 3≤A.card) (hA : Normal A l) (hd : LD A l) :
    DensePrefix (A.erase l) ∧ 0∈A.erase l ∧ 2*(A.erase l).card≤l ∧
      (∀ x∈A.erase l, x<2*(A.erase l).card-2) := by
  have hden := densePrefix_erase hA.2.1 hd.2 (local_dense_of_LD hA hd)
  have hc := card_erase_of_mem hA.2.1
  have hpos : 2≤(A.erase l).card := by omega
  refine ⟨hden,mem_erase.mpr ⟨by have := hd.2; omega,hA.1⟩,by have := hd.2; omega,?_⟩
  intro x hx
  have hcnt := hden ((A.erase l).card-1) (by omega) (by omega)
  have he : (A.erase l).filter (· < 2*((A.erase l).card-1))=A.erase l :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hh := (mem_filter.mp (show x∈(A.erase l).filter (· < 2*((A.erase l).card-1)) by rwa [he])).2
  omega

end OMA.FL.S2
namespace OMA.FL
open Finset

def middle (A : Finset ℕ) (b c : ℕ) : Finset ℕ :=
  A.filter (fun x => b < x ∧ x + b < c)

def foldAt_middle_image {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).image (foldAt c) = Icc (b + 1) (c / 2) := by
  have hbe := missing_even hd hb hbtop
  have hcardb := missing_card_eq hd hb hb0 hbtop
  have hsub : (middle A b c).image (foldAt c) ⊆ Icc (b + 1) (c / 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hx₁, hx₂⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa, _, hx₂⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa, by omega⟩
  have hs := card_filter_add_card_filter_not (s := A.filter (fun x => x < c - b))
    (p := (· ≤ b))
  have hleft : (A.filter (fun x => x < c - b)).filter (· ≤ b) = A.filter (· ≤ b) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hxb⟩
      exact ⟨hx, hxb⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨⟨hx, by omega⟩, hxb⟩
  have hright : (A.filter (fun x => x < c - b)).filter (fun x => ¬ x ≤ b) =
      middle A b c := by
    ext x
    simp only [middle, mem_filter, not_le]
    constructor
    · rintro ⟨⟨hx, hxc⟩, hxb⟩
      exact ⟨hx,hxb,by omega⟩
    · rintro ⟨hx,hxb,hxc⟩
      exact ⟨⟨hx,by omega⟩,hxb⟩
  rw [hleft, hright, hcardb] at hs
  have hdensity := hd ((c - b) / 2) (by omega) (by omega)
  have hbound : (A.filter (fun x => x < 2 * ((c - b) / 2))).card ≤
      (A.filter (fun x => x < c - b)).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩
  apply eq_of_subset_of_card_le hsub
  rw [Nat.card_Icc, card_image_of_injOn hinj]
  omega

def missing_middle_pair_hit {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) : x ∈ A ∨ c - x ∈ A := by
  have hmem : foldAt c x ∈ Icc (b + 1) (c / 2) :=
    mem_Icc.mpr ⟨by unfold foldAt; exact le_min (by omega) (by omega),
      foldAt_le_half (by omega)⟩
  rw [← foldAt_middle_image hd hb hc hb0 hbtop hbc hctop] at hmem
  obtain ⟨y, hy, he⟩ := mem_image.mp hmem
  obtain ⟨hya, _, hyc⟩ := mem_filter.mp hy
  rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with h | h
  · exact Or.inl (h ▸ hya)
  · have : c - x = y := by omega
    exact Or.inr (this ▸ hya)

def missing_middle_pair_iff {A : Finset ℕ} {b c x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b)
    (hx₁ : b < x) (hx₂ : x + b < c) (hne : 2 * x ≠ c) :
    x ∈ A ↔ c - x ∉ A := by
  constructor
  · intro hx hc'
    exact hc (mem_R.mpr ⟨x,hx,c-x,hc',by omega,by omega⟩)
  · intro h
    exact (missing_middle_pair_hit hd hb hc hb0 hbtop hbc hctop hx₁ hx₂).resolve_right h

end OMA.FL
namespace OMA.FL

open Finset

def R_insert_eq (A : Finset ℕ) (l : ℕ) (hl : l ∉ A) :
    R (insert l A) = R A ∪ A.image (l + ·) := by
  ext s
  constructor
  · rintro hs
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_R.mp hs
    rcases mem_insert.mp ha with h | ha
    · subst a
      have hba := (mem_insert.mp hb).resolve_left (Ne.symm hab)
      exact mem_union_right _ (mem_image.mpr ⟨b,hba,rfl⟩)
    · rcases mem_insert.mp hb with h | hb
      · subst b
        exact mem_union_right _ (mem_image.mpr ⟨a,ha,Nat.add_comm l a⟩)
      · exact mem_union_left _ (mem_R.mpr ⟨a,ha,b,hb,hab,rfl⟩)
  · intro hs
    rcases mem_union.mp hs with hs | hs
    · exact R_mono (subset_insert _ _) hs
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      exact mem_R.mpr ⟨l, mem_insert_self _ _, a, mem_insert_of_mem ha,
        fun h => hl (h ▸ ha), rfl⟩

def lowSums (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) ∩ R A

def lowMissing (A : Finset ℕ) : Finset ℕ := (Icc 1 (2 * A.card - 2)) \ R A

def lowSums_card_add_missing (A : Finset ℕ) :
    (lowSums A).card + (lowMissing A).card = 2 * A.card - 2 := by
  have h := card_filter_add_card_filter_not (s := Icc 1 (2 * A.card - 2)) (p := (· ∈ R A))
  simp only [filter_mem_eq_inter, filter_notMem_eq_sdiff, Nat.card_Icc] at h
  simpa [lowSums, lowMissing] using h

def low_disjoint_top {A : Finset ℕ} {l : ℕ} (hl : 2 * A.card ≤ l) :
    Disjoint (lowSums A) (A.image (l + ·)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hlo : 1 ≤ x := (mem_Icc.mp (mem_inter.mp hx).1).1
  have hlow : x ≤ 2 * A.card - 2 := (mem_Icc.mp (mem_inter.mp hx).1).2
  obtain ⟨y, _, hxy⟩ := mem_image.mp hy
  change l + y = x at hxy
  omega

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

def highOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∈ R A)

def missingOffsets (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 b).filter (fun d => 2 * A.card - 2 + d ∉ R A)

def missing_middle_step {A : Finset ℕ} {b c d x : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A) (hd' : c+d ∉ R A)
    (hb0 : 0 < b) (hbtop : b+2 ≤ 2*A.card)
    (hbc : 2*b+2 ≤ c) (hctop : c+d+2 ≤ 2*A.card+b)
    (hx₁ : b < x) (hx₂ : x+b < c) (hn₁ : 2*x ≠ c) (hn₂ : 2*x+d ≠ c) :
    x ∈ A ↔ x+d ∈ A := by
  have h₁ := missing_middle_pair_iff hd hb hc hb0 hbtop hbc (by omega) hx₁ hx₂ hn₁
  have h₂ := missing_middle_pair_iff hd hb hd' hb0 hbtop (by omega) hctop
    (x := x+d) (by omega) (by omega) (by omega)
  have heq : c+d-(x+d) = c-x := by omega
  rw [heq] at h₂
  exact h₁.trans h₂.symm

end OMA.FL
namespace OMA.FL
open Finset

def period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2))) {x : ℕ}
    (ha : a ≤ x) (hz : x ≤ z) : P x ↔ P (a+(x-a)%2) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < a+2
    · have hm : a+(x-a)%2=x := by omega
      rw [hm]
    · have he : (x-2)+2=x := by omega
      have hh := h (x-2) (by omega) (by omega)
      rw [he] at hh
      have hh' := ih (x-2) (by omega) (by omega) (by omega)
      have hm : (x-2-a)%2=(x-a)%2 := by omega
      rw [hm] at hh'
      exact hh.symm.trans hh'

def parity_of_period_two {P : ℕ → Prop} {a z : ℕ}
    (h : ∀ x, a ≤ x → x+2 ≤ z → (P x ↔ P (x+2)))
    (hP : P a) (hnot : ∃ y, a ≤ y ∧ y ≤ z ∧ ¬P y) :
    ∀ x, a ≤ x → x ≤ z → (P x ↔ x%2=a%2) := by
  obtain ⟨y,hy₁,hy₂,hyn⟩ := hnot
  have hp := period_two h hy₁ hy₂
  have hyo : (y-a)%2=1 := by
    by_contra hn
    have he : a+(y-a)%2=a := by omega
    rw [he] at hp
    exact hyn (hp.mpr hP)
  have hnext : ¬P (a+1) := by
    rw [hyo] at hp
    exact fun hP' => hyn (hp.mpr hP')
  intro x hx₁ hx₂
  have hp := period_two h hx₁ hx₂
  by_cases hmod : (x-a)%2=0
  · have he : a+(x-a)%2=a := by omega
    rw [he] at hp
    exact ⟨fun _ => by omega,fun _ => hp.mpr hP⟩
  · have he : a+(x-a)%2=a+1 := by omega
    rw [he] at hp
    exact ⟨fun h => (hnext (hp.mp h)).elim,fun h => by omega⟩

def high_missing_no_gap_two {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+4 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+2 ∉ R A) : False := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  let z := if c%2=0 then c/2 else c-b-1
  have hstep : ∀ x, b+1 ≤ x → x+2 ≤ z → (x ∈ A ↔ x+2 ∈ A) := by
    intro x hx₁ hx₂
    have hbtop : b+2 ≤ 2*A.card := by omega
    by_cases hce : c%2=0
    · have hxx : x+2 ≤ c/2 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
    · have hxx : x+2 ≤ c-b-1 := by simpa [z,hce] using hx₂
      exact missing_middle_step (d := 2) hd hb hc hc' hb0 hbtop
        (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
  have hnP : ∃ y, b+1 ≤ y ∧ y ≤ z ∧ y ∉ A := by
    by_cases hce : c%2=0
    · have he : (c+2)/2 = c/2+1 := by omega
      have hmid := missing_middle_pair_hit (x := c/2+1) hd hb hc' hb0
        (by omega) (by omega) hcmax (by omega) (by omega)
      have hm' : c+2-(c/2+1)=c/2+1 := by omega
      rw [hm'] at hmid
      refine ⟨c/2-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨c/2-1,hy,c/2+1,hmid.elim id id,by omega,by omega⟩)
    · refine ⟨c-b-1,by omega,by simp [z,hce],?_⟩
      intro hy
      exact hc (mem_R.mpr ⟨b+1,hs,c-b-1,hy,by omega,by omega⟩)
  have hp := parity_of_period_two hstep hs hnP
  have hzh : r/2 ≤ z := by
    dsimp [z]
    split <;> omega
  have hrpar := (hp (r/2) (by omega) hzh).mp hrh
  by_cases hreq : r/2=b+1
  · have hm := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hbnot : b ∉ A := by
      intro h
      exact hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hnext : b+2 ∈ A := by
      have he : r-b=b+2 := by omega
      rw [he] at hm
      exact hm.resolve_left hbnot
    have hz' : b+2 ≤ z := by
      dsimp [z]
      split <;> omega
    have := (hp (b+2) (by omega) hz').mp hnext
    omega
  · have hright : r/2+2 ≤ z := by
      dsimp [z]
      split
      · rename_i he
        have hq := missing_middle_pair_hit (x := c/2) hd hb hc hb0
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hh : c-c/2=c/2 := by omega
        rw [hh] at hq
        have hcpar := (hp (c/2) (by omega) (by simp [z,he])).mp (hq.elim id id)
        omega
      · omega
    have h₁ := (hp (r/2-2) (by omega) (by omega)).mpr (by omega)
    have h₂ := (hp (r/2+2) (by omega) hright).mpr (by omega)
    exact hr (mem_R.mpr ⟨r/2-2,h₁,r/2+2,h₂,by omega,by omega⟩)

end OMA.FL
namespace OMA.FL
open Finset

def middle_card {A : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hc : c ∉ R A)
    (hb0 : 0 < b) (hbtop : b + 2 ≤ 2 * A.card)
    (hbc : 2 * b + 2 ≤ c) (hctop : c + 2 ≤ 2 * A.card + b) :
    (middle A b c).card = c/2-b := by
  have hinj : Set.InjOn (foldAt c) (↑(middle A b c) : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hxa,_,hxc⟩ := mem_filter.mp (show x ∈ middle A b c from hx)
    exact mem_filter.mpr ⟨hxa,by omega⟩
  have h := congrArg Finset.card (foldAt_middle_image hd hb hc hb0 hbtop hbc hctop)
  rw [card_image_of_injOn hinj,Nat.card_Icc] at h
  omega

def high_missing_gap_one_shape {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+3 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+1 ∉ R A) :
    r=2*b+2 ∧ c=3*b+2 ∧ (∀ x ≤ b, x ∈ A ↔ x ≤ b/2) ∧
      ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hre := missing_even hd hr hrtop
  have hs := missing_succ_mem hd hb hb0 (by omega)
  have hrh := missing_half_mem hd hr (by omega) hrtop
  have hnotR : r ∉ A := fun h => hr (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have hce : c%2=0 := by
    by_contra hh
    have hcard := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
    have hcard' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
    have hbound : c-b ∈ A := by
      by_contra hn
      have he : middle A b c = middle A b (c+1) := by
        ext x
        simp only [middle,mem_filter]
        constructor
        · rintro ⟨hx,hxb,hxc⟩
          exact ⟨hx,hxb,by omega⟩
        · rintro ⟨hx,hxb,hxc⟩
          have hne : x ≠ c-b := fun h => hn (h ▸ hx)
          exact ⟨hx,hxb,by omega⟩
      rw [he,hcard'] at hcard
      omega
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b,hbound,by omega,by omega⟩)
  have hlo : ∀ x, b+1 ≤ x → x ≤ c/2 → x ∈ A := by
    intro x hx hxc
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases he : x=b+1
      · exact he ▸ hs
      · have hprev := ih (x-1) (by omega) (by omega) (by omega)
        have hstep := missing_middle_step (x := x-1) (d := 1) hd hb hc hc' hb0
          (by omega) (by omega) hcmax (by omega) (by omega) (by omega) (by omega)
        have he' : x-1+1=x := by omega
        rw [he'] at hstep
        exact hstep.mp hprev
  have hhi : ∀ x, c/2 < x → x ≤ c-b → x ∉ A := by
    intro x hx hxc hm
    have hy := hlo (c+1-x) (by omega) (by omega)
    exact hc' (mem_R.mpr ⟨x,hm,c+1-x,hy,by omega,by omega⟩)
  have hr₀ : r=2*b+2 := by
    by_contra h
    have hx := hlo (r/2-1) (by omega) (by omega)
    have hy := hlo (r/2+1) (by omega) (by omega)
    exact hr (mem_R.mpr ⟨r/2-1,hx,r/2+1,hy,by omega,by omega⟩)
  have hrc : c-b ≤ r := by
    by_contra! h
    have hq : c/2 < r := by
      by_contra! hn
      exact hnotR (hlo r (by omega) hn)
    have hnext := missing_succ_mem hd hr (by omega) (by omega)
    exact hhi (r+1) (by omega) (by omega) hnext
  let d := r-(c-b)
  have hdlim : d ≤ b := by dsimp [d]; omega
  have hdform : d+c=r+b := by dsimp [d]; omega
  have hdu : ∀ x, d ≤ x → x ≤ b → (x ∈ A ↔ x < r-c/2) := by
    intro x hx hxb
    have hm := missing_pair_iff (x := x) hd hr (by omega) hrtop (by omega) (by omega)
    constructor
    · intro h
      by_contra! hn
      exact hm.mp h (hlo (r-x) (by omega) (by omega))
    · intro h
      exact hm.mpr (hhi (r-x) (by omega) (by omega))
  have hd₀ : d=0 := by
    by_contra hdz
    have hpart := card_filter_add_card_filter_not (s := A.filter (· ≤ b)) (p := (· < d))
    have he₁ : (A.filter (· ≤ b)).filter (· < d) = A.filter (· < d) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hx,_⟩,hxd⟩
        exact ⟨hx,hxd⟩
      · rintro ⟨hx,hxd⟩
        exact ⟨⟨hx,by omega⟩,hxd⟩
    have he₂ : (A.filter (· ≤ b)).filter (fun x => ¬ x < d) =
        Ico d (r-c/2) := by
      ext x
      simp only [mem_filter,not_lt,mem_Ico]
      constructor
      · rintro ⟨⟨hx,hxb⟩,hxd⟩
        exact ⟨hxd,(hdu x hxd hxb).mp hx⟩
      · rintro ⟨hxd,hxu⟩
        have hxb : x ≤ b := by omega
        exact ⟨⟨(hdu x hxd hxb).mpr hxu,hxb⟩,hxd⟩
    rw [he₁,he₂,Nat.card_Ico,missing_card_eq hd hb hb0 (by omega)] at hpart
    have hstrict := hd (d/2) (by omega) (by omega)
    have hdf : 2*(d/2)=d := by omega
    rw [hdf] at hstrict
    omega
  refine ⟨hr₀,by omega,?_,hlo⟩
  intro x hx
  have h := hdu x (by omega) hx
  have he : r-c/2=b/2+1 := by omega
  rw [he] at h
  exact h.trans Nat.lt_succ_iff

def interval_sums {A : Finset ℕ} {a b s : ℕ}
    (h : ∀ x, a ≤ x → x ≤ b → x ∈ A) (hlo : 2*a+1 ≤ s) (hhi : s+1 ≤ 2*b) :
    s ∈ R A := by
  by_cases hs : s ≤ a+b
  · exact mem_R.mpr ⟨a,h a (by omega) (by omega),s-a,
      h (s-a) (by omega) (by omega),by omega,by omega⟩
  · exact mem_R.mpr ⟨s-b,h (s-b) (by omega) (by omega),b,
      h b (by omega) (by omega),by omega,by omega⟩

end OMA.FL
namespace OMA.FL
open Finset

def local_count_extra {A : Finset ℕ} {l x : ℕ}
    (hlarge : 2*A.card ≤ l) (hn : l ∉ A)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    (lowSums A).card + A.card + 1 ≤ (R (insert l A)).card := by
  let U := lowSums A ∪ A.image (l+·)
  have hsub : insert x U ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    exact insert_subset (mem_union_left _ hx) (union_subset_union inter_subset_right (Subset.refl _))
  have hnx : x ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · have hhi : x ≤ 2*A.card-2 := (mem_Icc.mp (mem_inter.mp h).1).2
      omega
    · obtain ⟨a,_,ha⟩ := mem_image.mp h
      change l+a=x at ha
      omega
  have h := card_le_card hsub
  rw [card_insert_of_notMem hnx] at h
  dsimp [U] at h
  rw [card_union_of_disjoint (low_disjoint_top hlarge),
    card_image_of_injective A (show Function.Injective (l+·) from fun _ _ he => Nat.add_left_cancel he)] at h
  omega

def local_two_strict_of_extra {A : Finset ℕ} {l x : ℕ}
    (hA : 2 ≤ A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    (hm : (lowMissing A).card ≤ 2)
    (hx : x ∈ R A) (hx₁ : 2*A.card-2 < x) (hx₂ : x < l) :
    3 * (insert l A).card - 6 ≤ (R (insert l A)).card := by
  have h := local_count_extra hl hn hx hx₁ hx₂
  have hpart := lowSums_card_add_missing A
  rw [card_insert_of_notMem hn]
  omega

def local_count_high {A : Finset ℕ} {l b : ℕ}
    (hd : DensePrefix A) (hb : b ∉ R A) (hb₀ : 0 < b)
    (hbtop : b+2 ≤ 2*A.card) (hl : 2*A.card ≤ l) (hn : l ∉ A)
    {E : Finset ℕ} (hE : E ⊆ R A)
    (hElo : ∀ e ∈ E, 2*A.card-2+b < e)
    (hEhi : ∀ e ∈ E, e ≤ 2*A.card+b) :
    (lowSums A).card + (highOffsets A b).card + E.card + (A.card-(b/2+1)) ≤
      (R (insert l A)).card := by
  let H := (highOffsets A b).image (2*A.card-2+·)
  let L := lowSums A
  let T := (A.filter (b < ·)).image (l+·)
  have hLi : ∀ e ∈ L, e ≤ 2*A.card-2 :=
    fun _ h => (mem_Icc.mp (mem_inter.mp h).1).2
  have hHi : ∀ e ∈ H, 2*A.card-2 < e ∧ e ≤ 2*A.card-2+b := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : 1 ≤ x ∧ x ≤ b := mem_Icc.mp (mem_filter.mp hx).1
    change 2*A.card-2+x=e at hex
    omega
  have hTi : ∀ e ∈ T, 2*A.card+b < e := by
    intro e he
    obtain ⟨x,hx,hex⟩ := mem_image.mp he
    have hx' : b < x := (mem_filter.mp hx).2
    change l+x=e at hex
    omega
  have hdLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro e he hf
    have hi := hLi e he
    have hj := (hHi e hf).1
    omega
  have hdE : Disjoint (L ∪ H) E := by
    apply disjoint_left.mpr
    intro e he hf
    have h₃ := hElo e hf
    rcases mem_union.mp he with h | h
    · have := hLi e h
      omega
    · have := (hHi e h).2
      omega
  have hdT : Disjoint (L ∪ H ∪ E) T := by
    apply disjoint_left.mpr
    intro e he hf
    have ht := hTi e hf
    rcases mem_union.mp he with h | h
    · rcases mem_union.mp h with h | h
      · have := hLi e h
        omega
      · have := (hHi e h).2
        omega
    · exact Nat.not_lt_of_ge (hEhi e h) ht
  have hsubset : L ∪ H ∪ E ∪ T ⊆ R (insert l A) := by
    rw [R_insert_eq A l hn]
    apply union_subset
    · intro e he
      apply mem_union_left
      apply (union_subset (union_subset inter_subset_right ?_) hE) he
      intro x hx
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hd').2
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩)
  have h := card_le_card hsubset
  rw [card_union_of_disjoint hdT, card_union_of_disjoint hdE, card_union_of_disjoint hdLH] at h
  have htcard : T.card = A.card-(b/2+1) := by
    dsimp [T]
    rw [card_image_of_injective _ (show Function.Injective (l+·) from
      fun _ _ he => Nat.add_left_cancel he)]
    have ht' := card_filter_add_card_filter_not (s := A) (p := (· ≤ b))
    rw [missing_card_eq hd hb hb₀ hbtop] at ht'
    simp only [not_le] at ht'
    omega
  have hhcard : H.card = (highOffsets A b).card := by
    dsimp [H]
    exact card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
  rwa [htcard,hhcard] at h

end OMA.FL
namespace OMA.FL
open Finset

def lowMissing_facts {A : Finset ℕ} {b : ℕ} (hb : b ∈ lowMissing A) :
    0 < b ∧ b+2 ≤ 2*A.card ∧ b ∉ R A := by
  obtain ⟨h,hb⟩ := mem_sdiff.mp hb
  obtain ⟨hl,hh⟩ := mem_Icc.mp h
  exact ⟨by omega,by omega,hb⟩

def missingOffsets_facts {A : Finset ℕ} {b x : ℕ} (hx : x ∈ missingOffsets A b) :
    0 < x ∧ x ≤ b ∧ 2*A.card-2+x ∉ R A := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  exact ⟨by omega,h₂,h⟩

end OMA.FL
namespace OMA.FL
open Finset

def high_missing_gap_three_even {A : Finset ℕ} {b r c : ℕ}
    (hd : DensePrefix A) (h0 : 0 ∈ A) (hb : b ∉ R A) (hr : r ∉ R A)
    (hb0 : 0 < b) (hbr : b < r) (hrtop : r+2 ≤ 2*A.card)
    (hcmin : 2*A.card-1 ≤ c) (hcmax : c+5 ≤ 2*A.card+b)
    (hc : c ∉ R A) (hc' : c+3 ∉ R A) : c%2=0 := by
  have hrt : 2*b+2 ≤ r := missing_gap hd hb hr hb0 hbr hrtop
  have hbe := missing_even hd hb (by omega)
  have hs := missing_succ_mem hd hb hb0 (by omega)
  by_contra hco
  have hcc := middle_card hd hb hc hb0 (by omega) (by omega) (by omega)
  have hcc' := middle_card hd hb hc' hb0 (by omega) (by omega) hcmax
  have ht : c-b+2 ∉ A := by
    intro h
    exact hc' (mem_R.mpr ⟨b+1,hs,c-b+2,h,by omega,by omega⟩)
  have hcut : middle A b (c+3) =
      middle A b c ∪ (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    ext x
    simp only [middle,mem_filter,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hxb,hxc⟩
      have hne : x ≠ c-b+2 := fun e => ht (e ▸ hx)
      by_cases h : x+b<c
      · exact Or.inl ⟨hx,hxb,h⟩
      · exact Or.inr ⟨by omega,hx⟩
    · rintro (⟨hx,hxb,hxc⟩ | ⟨hx | hx, hm⟩)
      · exact ⟨hx,hxb,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
      · exact ⟨hm,by omega,by omega⟩
  have hdis : Disjoint (middle A b c) (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,hxc⟩ := mem_filter.mp hx
    simp only [mem_filter,mem_insert,mem_singleton] at hy
    omega
  rw [hcut,card_union_of_disjoint hdis,hcc] at hcc'
  have hcrit : (({c-b,c-b+1} : Finset ℕ).filter (· ∈ A)).card = 2 := by
    omega
  have heq : ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) = {c-b,c-b+1} := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_pair (by omega),hcrit]
  have hx : c-b ∈ A := (mem_filter.mp (show c-b ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hy : c-b+1 ∈ A := (mem_filter.mp (show c-b+1 ∈
    ({c-b,c-b+1} : Finset ℕ).filter (· ∈ A) by rw [heq]; simp)).2
  have hn2 : b+2 ∉ A := by
    intro hz
    exact hc' (mem_R.mpr ⟨b+2,hz,c-b+1,hy,by omega,by omega⟩)
  by_cases he : c=2*b+3
  · have hre : r=2*b+2 := by omega
    have hbn : b ∉ A := fun h => hb (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
    have hp := missing_pair_hit (x := b) hd hr (by omega) hrtop (by omega)
    have hrb : r-b=b+2 := by omega
    rw [hrb] at hp
    exact hn2 (hp.resolve_left hbn)
  · have hn3 : b+3 ∉ A := by
      intro hz
      exact hc' (mem_R.mpr ⟨b+3,hz,c-b,hx,by omega,by omega⟩)
    have hcount := hd (b/2+2) (by omega) (by omega)
    have hsub : A.filter (· < 2*(b/2+2)) ⊆ insert (b+1) (A.filter (· ≤ b)) := by
      intro x hx
      obtain ⟨hxm,hxl⟩ := mem_filter.mp hx
      have hne₂ : x ≠ b+2 := fun e => hn2 (e ▸ hxm)
      have hne₃ : x ≠ b+3 := fun e => hn3 (e ▸ hxm)
      by_cases h : x = b+1
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hxm,by omega⟩)
    have hbcard := missing_card_eq hd hb hb0 (by omega)
    have htotal := (card_le_card hsub).trans (card_insert_le _ _)
    omega

end OMA.FL
namespace OMA.FL
open Finset

def low_missing_offsets_gap {A : Finset ℕ} {b r : ℕ}
    (hd : DensePrefix A) (h0 : 0∈A)
    (hb : b∈lowMissing A) (hr : r∈lowMissing A) (hbr : b<r)
    (hnoc : ∀ x∈missingOffsets A b, x+1∉missingOffsets A b) :
    (∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y) ∧
    (∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0) := by
  obtain ⟨hb₀,_,hbn⟩ := lowMissing_facts hb
  obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
  constructor
  · intro x hx y hy hxy
    by_contra! h
    have he : y=x+1 ∨ y=x+2 := by omega
    rcases he with rfl | rfl
    · exact hnoc x hx hy
    · obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
      obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
      exact high_missing_no_gap_two hd h0 hbn hrn hb₀ hbr hrt
        (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
          rwa [show 2*A.card-2+x+2=2*A.card-2+(x+2) by omega])
  · intro x hx hy
    obtain ⟨hxl,hxt,hxn⟩ := missingOffsets_facts hx
    obtain ⟨_,hyt,hyn⟩ := missingOffsets_facts hy
    have he := high_missing_gap_three_even hd h0 hbn hrn hb₀ hbr hrt
      (c := 2*A.card-2+x) (by omega) (by omega) hxn (by
        rwa [show 2*A.card-2+x+3=2*A.card-2+(x+3) by omega])
    omega

def offset_complement_card {A : Finset ℕ} {b : ℕ} :
    (highOffsets A b).card + (missingOffsets A b).card = b := by
  have h := card_filter_add_card_filter_not (s := Icc 1 b)
    (fun d => 2*A.card-2+d ∈ R A)
  rw [Nat.card_Icc] at h
  change (highOffsets A b).card+(missingOffsets A b).card=b+1-1 at h
  omega

end OMA.FL
namespace OMA.FL

open Finset

def initial_interval_of_pred {P : ℕ → Prop} {a q : ℕ}
    (h : ∀ x, a ≤ x → x < q → P (x+1) → P x) {x y : ℕ}
    (hxa : a ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) (hy : P y) : P x := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases he : x=y
    · exact he ▸ hy
    · have hdec : y-1+1=y := by omega
      apply ih (y-1) (by omega) (by omega) (by omega)
      exact h (y-1) (by omega) (by omega) (hdec.symm ▸ hy)

def endpoint_tail_shape {P : Finset ℕ} {b c : ℕ}
    (hd : DensePrefix P) (hb : b ∉ R P) (hb₀ : 0<b) (hbtop : b+4≤2*P.card)
    (hcb : c=2*P.card-1+b) (hbound : ∀ x∈P, x<2*P.card-2)
    (hc : c∉R P) (hc' : c+1∉R P) :
    ∃ j, b+1≤j ∧ j≤c/2 ∧
      ∀ x, b+1≤x → x≤2*P.card-2 →
        (x∈P ↔ x≤j ∨ c/2<x ∧ x≤c-j-1) := by
  have hbe := missing_even hd hb (by omega)
  have hhead := missing_succ_mem hd hb hb₀ hbtop
  have hq : c%2=1 := by omega
  let F := P.filter (b<·)
  have hF : F.card=P.card-(b/2+1) := by
    have h := card_filter_add_card_filter_not (s := P) (p := (·≤b))
    rw [missing_card_eq hd hb hb₀ (by omega)] at h
    simp only [not_le] at h
    change b/2+1+F.card=P.card at h
    omega
  have hloc : ∀ x∈F, x∈P ∧ b+1≤x ∧ x≤c-b-1 := by
    intro x hx
    obtain ⟨hm,hxl⟩ := mem_filter.mp hx
    have := hbound x hm
    exact ⟨hm,by omega,by omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhigh⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have hsurj : F.image (foldAt c) = Icc (b+1) (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hy₁,hy₂⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hy₁ (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      omega
  have hflip : ∀ x, b+1≤x → x≤2*P.card-2 → (x∈P ↔ c-x∉P) := by
    intro x hx₁ hx₂
    constructor
    · intro hx hy
      exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by omega,by omega⟩)
    · intro hn
      have hx : foldAt c x ∈ Icc (b+1) (c/2) :=
        mem_Icc.mpr ⟨le_min hx₁ (by omega),foldAt_le_half (by omega)⟩
      rw [← hsurj] at hx
      obtain ⟨y,hy,he⟩ := mem_image.mp hx
      obtain ⟨hyP,hy₁,hy₂⟩ := hloc y hy
      rcases foldAt_eq_or_sum (by omega) (by omega) he.symm with hp | hp
      · exact hp ▸ hyP
      · exact (hn ((show c-x=y by omega) ▸ hyP)).elim
  have hd₀ : ∀ x, b+1≤x → x<c/2 → x+1∈P → x∈P := by
    intro x hx₁ hx₂ hp
    apply (hflip x hx₁ (by omega)).mpr
    intro hrefl
    exact hc' (mem_R.mpr ⟨x+1,hp,c-x,hrefl,by omega,by omega⟩)
  let C := P.filter (fun x => b+1≤x ∧ x≤c/2)
  have hCne : C.Nonempty := ⟨b+1,mem_filter.mpr ⟨hhead,by omega,by omega⟩⟩
  let j := C.max' hCne
  obtain ⟨hj,hjlo,hjhi⟩ := mem_filter.mp (max'_mem C hCne)
  have Hlow : ∀ x, b+1≤x → x≤c/2 → (x∈P ↔ x≤j) := by
    intro x hxl hxu
    constructor
    · intro hx
      exact le_max' C x (mem_filter.mpr ⟨hx,hxl,hxu⟩)
    · intro hx
      exact initial_interval_of_pred hd₀ hxl hx hjhi hj
  refine ⟨j,hjlo,hjhi,?_⟩
  intro x hx₁ hx₂
  by_cases hxc : x≤c/2
  · rw [Hlow x hx₁ hxc]
    omega
  · rw [hflip x hx₁ hx₂,Hlow (c-x) (by omega) (by omega)]
    omega

def endpoint_both_strict {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hmax : ∀ x∈P, x<2*P.card-2)
    (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hpen : ∀ x∈lowMissing P, b<x → x=r)
    (he₁ : 2*P.card-1+b∉R P) (he₂ : 2*P.card+b∉R P) :
    (lowMissing P).card=2 ∧ 3*(insert l P).card-6 ≤ (R (insert l P)).card := by
  obtain ⟨hb₀,hbtop,hbn⟩ := lowMissing_facts hb
  obtain ⟨hr₀,hrtop,hrn⟩ := lowMissing_facts hr
  have hbe := missing_even hd hbn hbtop
  have hre := missing_even hd hrn hrtop
  have hgap := missing_gap hd hbn hrn hb₀ hbr hrtop
  let L := 2*P.card-2
  let c := 2*P.card-1+b
  let q := c/2
  let t := r/2
  have hL : L+2=2*P.card := by dsimp [L]; omega
  have hc : c=L+b+1 := by dsimp [c,L]; omega
  have hq : 2*q+1=c := by dsimp [q,c]; omega
  have ht : r=2*t := by dsimp [t]; omega
  have htq : t≤q := by omega
  have hnotB : b∉P := fun h => hbn (mem_R.mpr ⟨0,h0,b,h,by omega,by omega⟩)
  have hnotR : r∉P := fun h => hrn (mem_R.mpr ⟨0,h0,r,h,by omega,by omega⟩)
  have htP : t∈P := missing_half_mem hd hrn hr₀ hrtop
  have he₂' : c+1∉R P := by rwa [show c+1=2*P.card+b by omega]
  obtain ⟨j,hjl,hjq,hshape⟩ := endpoint_tail_shape hd hbn hb₀ (by omega)
    (c := c) rfl hmax he₁ he₂'
  change j≤q at hjq
  change ∀ x, b+1≤x → x≤L → (x∈P ↔ x≤j ∨ q<x ∧ x≤c-j-1) at hshape
  have htj : t≤j := by
    rcases (hshape t (by omega) (by omega)).mp htP with h | ⟨h,_⟩ <;> omega
  have hlast : t=b+1 ∨ j=t := by
    by_contra! h
    have hf : t-1∈P := (hshape (t-1) (by omega) (by omega)).mpr (Or.inl (by omega))
    have hf' : t+1∈P := (hshape (t+1) (by omega) (by omega)).mpr (Or.inl (by omega))
    exact hrn (mem_R.mpr ⟨t-1,hf,t+1,hf',by omega,by omega⟩)
  have hreflect : ∀ x, x≤b → (x∈P ↔ r-x∉P) := by
    intro x hx
    exact missing_pair_iff hd hrn hr₀ hrtop (by omega) (by omega)
  suffices H : (∀ x≤b, x∈P ↔ x≤b/2) ∧ L+1∈R P by
    have hsub : lowMissing P ⊆ {b,r} := by
      intro x hx
      obtain ⟨hxp,_,hxn⟩ := lowMissing_facts hx
      by_cases hxb : x<b
      · exact (hxn (interval_sums (a := 0) (b := b/2)
          (fun y _ hy => (H.1 y (by omega)).mpr hy) (by omega) (by omega))).elim
      · by_cases he : x=b
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hpen x hx (by omega))))
    have hrev : ({b,r} : Finset ℕ) ⊆ lowMissing P := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hb
      · exact (mem_singleton.mp h) ▸ hr
    have heq : lowMissing P={b,r} := Subset.antisymm hsub hrev
    have h₂ : (lowMissing P).card=2 := by rw [heq,card_pair (by omega)]
    exact ⟨h₂,local_two_strict_of_extra (by omega) hl hn (by omega) H.2
      (by omega) (by omega)⟩
  by_cases hrL : r=L
  · by_cases htb : t=b+1
    · have hjform : j=q := by
        by_contra! h
        let p := j-b
        have hp : 1≤p := by dsimp [p]; omega
        have hp₂ : p≤b/2 := by dsimp [p]; omega
        have ha : p-1∈P := (hreflect (p-1) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(p-1)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        have hb' : b+1-p∈P := (hreflect (b+1-p) (by omega)).mpr (by
          intro hh
          rcases (hshape (r-(b+1-p)) (by omega) (by omega)).mp hh with hh | ⟨hh₁,hh₂⟩
          · dsimp [p] at *; omega
          · dsimp [p] at *; omega)
        exact hbn (mem_R.mpr ⟨p-1,ha,b+1-p,hb',by omega,by omega⟩)
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
        exact mem_R.mpr ⟨b+1,ha,b+2,ha',by omega,by omega⟩
    · have hjt := hlast.resolve_left htb
      have hp : ∀ x≤b, (x∈P ↔ ¬ (t-b≤x ∧ x<t-b/2)) := by
        intro x hx
        rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
        omega
      have hbmem : t-b≤b ∧ b<t-b/2 := by
        by_contra h
        exact hnotB ((hp b (by omega)).mpr h)
      have hI : (range (b+1)).filter (·∉P) = Icc (t-b) b := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc]
        constructor
        · rintro ⟨hx,hnx⟩
          exact ⟨by
            by_contra! h
            exact hnx ((hp x hx).mpr (by omega)),hx⟩
        · rintro ⟨hx₁,hx₂⟩
          exact ⟨hx₂,fun h => (hp x hx₂).mp h ⟨hx₁,by omega⟩⟩
      have hfilter : (range (b+1)).filter (·∈P) = P.filter (·≤b) := by
        ext x
        simp only [mem_filter,mem_range,Nat.lt_succ_iff]
        exact and_comm
      have hcards := card_filter_add_card_filter_not (s := range (b+1)) (p := (·∈P))
      rw [hfilter,hI,missing_card_eq hd hbn hb₀ hbtop,card_range,Nat.card_Icc] at hcards
      have htf : t=b+b/2+1 := by omega
      refine ⟨?_,?_⟩
      · intro x hx
        rw [hp x hx]
        omega
      · have ha := (hshape (b+1) (by omega) (by omega)).mpr (Or.inl (by omega))
        have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
        exact mem_R.mpr ⟨b+1,ha,q+1,ha',by omega,by omega⟩
  · have hnext := missing_succ_mem hd hrn hr₀ (by omega)
    have hqr : r=q := by
      have h₁ := (hshape (r+1) (by omega) (by omega)).mp hnext
      have h₂ : ¬(r≤j ∨ q<r ∧ r≤c-j-1) := fun h => hnotR
        ((hshape r (by omega) (by omega)).mpr h)
      omega
    have htb : t=b+1 := by
      by_contra h
      have hjt := hlast.resolve_left h
      exact hnotB ((hreflect b (by omega)).mpr (by
        intro h
        have hf := (hshape (r-b) (by omega) (by omega)).mp h
        omega))
    have hp : ∀ x≤b, (x∈P ↔ x<r-j) := by
      intro x hx
      rw [hreflect x hx,hshape (r-x) (by omega) (by omega)]
      omega
    have hI : P.filter (·≤b) = range (r-j) := by
      ext x
      simp only [mem_filter,mem_range]
      constructor
      · rintro ⟨h,hx⟩
        exact (hp x hx).mp h
      · intro hx
        have hxb : x≤b := by
          have hn : ¬ b<r-j := fun h => hnotB ((hp b (by omega)).mpr h)
          omega
        exact ⟨(hp x hxb).mpr hx,hxb⟩
    have hcard := missing_card_eq hd hbn hb₀ hbtop
    rw [hI,card_range] at hcard
    refine ⟨?_,?_⟩
    · intro x hx
      rw [hp x hx]
      omega
    · have ha := (hshape (b+2) (by omega) (by omega)).mpr (Or.inl (by omega))
      have ha' := (hshape (q+1) (by omega) (by omega)).mpr (Or.inr ⟨by omega,by omega⟩)
      exact mem_R.mpr ⟨b+2,ha,q+1,ha',by omega,by omega⟩

end OMA.FL
namespace OMA.FL.S2
open Finset

def high_offsets_quarters {A : Finset ℕ} {b : ℕ}
    (hgap : ∀ x∈missingOffsets A b, ∀ y∈missingOffsets A b, x<y → x+3≤y)
    (hpar : ∀ x∈missingOffsets A b, x+3∈missingOffsets A b → x%2=0) :
    b-(b+3)/4 ≤ (highOffsets A b).card := by
  have hin : Set.InjOn (fun x : ℕ => (x-1)/4) (missingOffsets A b : Set ℕ) := by
    have ltImpossible (x y : ℕ) (hx : x∈missingOffsets A b) (hy : y∈missingOffsets A b)
        (he : (x-1)/4=(y-1)/4) (hlt : x<y) : False := by
      have hx' := (missingOffsets_facts hx).1
      have hy' := (missingOffsets_facts hy).1
      have hg := hgap x hx y hy hlt
      have hyEq : y=x+3 := by omega
      have hp := hpar x hx (hyEq ▸ hy)
      omega
    intro x hx y hy eq
    change x∈missingOffsets A b at hx
    change y∈missingOffsets A b at hy
    rcases lt_trichotomy x y with h | h | h
    · exact (ltImpossible x y hx hy eq h).elim
    · exact h
    · exact (ltImpossible y x hy hx eq.symm h).elim
  have hs : (missingOffsets A b).image (fun x => (x-1)/4) ⊆ range ((b+3)/4) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have ⟨hp,hb,_⟩ := missingOffsets_facts hy
    exact mem_range.mpr (by omega)
  have hc := card_le_card hs
  rw [card_image_of_injOn hin,card_range] at hc
  have he := offset_complement_card (A:=A) (b:=b)
  omega

def local_strong_of_penultimate {P : Finset ℕ} {l b r : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hb : b∈lowMissing P) (hr : r∈lowMissing P) (hbr : b<r)
    (hpen : ∀ x∈lowMissing P, b<x → x=r)
    (hmax : ∀ x∈P, x<2*P.card-2)
    (hm : 3≤(lowMissing P).card) (hbig : 4*(lowMissing P).card≤b) :
    3*(insert l P).card-5≤(R (insert l P)).card := by
  obtain ⟨hb₀,hbt,hbn⟩ := lowMissing_facts hb
  obtain ⟨_,hrt,hrn⟩ := lowMissing_facts hr
  have heven := missing_even hd hbn hbt
  have hnoc : ∀ x∈missingOffsets P b, x+1∉missingOffsets P b := by
    intro x hx hx'
    have ⟨hx₀,hxt,hxn⟩ := missingOffsets_facts hx
    have ⟨_,hxt',hxn'⟩ := missingOffsets_facts hx'
    obtain ⟨_,_,hlo,_⟩ := high_missing_gap_one_shape hd h0 hbn hrn
      hb₀ hbr hrt (c:=2*P.card-2+x) (by omega) (by omega) hxn
      (by rwa [show 2*P.card-2+x+1=2*P.card-2+(x+1) by omega])
    have hsmall : lowMissing P ⊆ {b,r} := by
      intro z hz
      obtain ⟨hz₀,_,hzn⟩ := lowMissing_facts hz
      by_cases he : z=b
      · simp [he]
      by_cases he' : b<z
      · simp [hpen z hz he']
      exfalso
      exact hzn (interval_sums (a:=0) (b:=b/2) (s:=z)
        (fun y _ hy => (hlo y (by omega)).mpr hy) (by omega) (by omega))
    have hcc := (card_le_card hsmall).trans card_le_two
    omega
  obtain ⟨hgap,hpar⟩ := low_missing_offsets_gap hd h0 hb hr hbr hnoc
  have hquarters := high_offsets_quarters hgap hpar
  have hhits : b/2+(lowMissing P).card ≤ (highOffsets P b).card := by omega
  have he : ∃ e, 2*P.card-2+b<e ∧ e≤2*P.card+b ∧ e∈R P := by
    by_cases h₁ : 2*P.card-1+b∈R P
    · exact ⟨_,by omega,by omega,h₁⟩
    by_cases h₂ : 2*P.card+b∈R P
    · exact ⟨_,by omega,by omega,h₂⟩
    have hc := (endpoint_both_strict hd h0 hl hn hmax
      hb hr hbr hpen h₁ h₂).1
    omega
  obtain ⟨e,he₁,he₂,heR⟩ := he
  have hcount := local_count_high hd hbn hb₀ hbt hl hn (E:={e})
    (by simpa using heR) (by simpa using he₁) (by simpa using he₂)
  have hlow := lowSums_card_add_missing P
  have hcard : (insert l P).card=P.card+1 := card_insert_of_notMem hn
  simp only [card_singleton] at hcount
  omega

def local_strong_threshold {P : Finset ℕ} {l c : ℕ}
    (hd : DensePrefix P) (h0 : 0∈P) (hl : 2*P.card≤l) (hn : l∉P)
    (hmax : ∀ x∈P, x<2*P.card-2)
    (hc : c∈lowMissing P) (hsecond : ((lowMissing P).filter (·<c)).card=1)
    (hthreshold : (3≤(lowMissing P).card ∧ 12≤c) ∨
      (4≤(lowMissing P).card ∧ 10≤c)) :
    3*(insert l P).card-5≤(R (insert l P)).card := by
  let M := lowMissing P
  change (3≤M.card ∧ 12≤c) ∨ (4≤M.card ∧ 10≤c) at hthreshold
  have hm : 3≤M.card := by rcases hthreshold with h | h <;> omega
  have hc₁₀ : 10≤c := by rcases hthreshold with h | h <;> omega
  have hmne : M.Nonempty := card_pos.mp (by omega)
  let r := M.max' hmne
  have hr : r∈M := max'_mem _ _
  have hE : (M.erase r).Nonempty := card_pos.mp (by rw [card_erase_of_mem hr]; omega)
  let b := (M.erase r).max' hE
  have hbE : b∈M.erase r := max'_mem _ _
  have hb := mem_of_mem_erase hbE
  have hbr : b<r := lt_of_le_of_ne (le_max' _ _ hb) (ne_of_mem_erase hbE)
  have hpen : ∀ x∈M,b<x → x=r := by
    intro x hx hxb
    by_contra hne
    have := le_max' (M.erase r) x (mem_erase.mpr ⟨hne,hx⟩)
    omega
  have htailEq : ((M.erase r).filter (c≤·)).card=M.card-2 := by
    have hlow : (M.filter (·<c)).card=1 := hsecond
    have hcE : c≤r := le_max' _ _ hc
    have hsub : M.filter (·<c) ⊆ M.erase r := by
      intro x hx
      obtain ⟨hx,hxc⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by omega,hx⟩
    have heq : (M.erase r).filter (fun x => ¬c≤x)=M.filter (·<c) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_of_mem_erase hx,by omega⟩
      · intro hx
        exact mem_filter.mpr ⟨hsub hx,by have := (mem_filter.mp hx).2; omega⟩
    have hh := card_filter_add_card_filter_not (s:=M.erase r) (c≤·)
    rw [heq,hlow,card_erase_of_mem hr] at hh
    omega
  have hbc : c≤b := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<((M.erase r).filter (c≤·)).card by omega)
    obtain ⟨hx,hcx⟩ := mem_filter.mp hx
    have := le_max' (M.erase r) x hx
    omega
  have hin : Set.InjOn (fun x : ℕ => (x-c)/6) (↑((M.erase r).filter (c≤·)) : Set ℕ) := by
    have nosame (x y : ℕ) (hx : x∈(M.erase r).filter (c≤·))
        (hy : y∈(M.erase r).filter (c≤·)) (hlt : x<y)
        (heq : (x-c)/6=(y-c)/6) : False := by
      obtain ⟨hx,hxc⟩ := mem_filter.mp hx
      obtain ⟨hy,hyc⟩ := mem_filter.mp hy
      obtain ⟨hxp,_,hxn⟩ := lowMissing_facts (mem_of_mem_erase hx)
      obtain ⟨_,hyt,hyn⟩ := lowMissing_facts (mem_of_mem_erase hy)
      have hg := missing_gap hd hxn hyn hxp hlt hyt
      omega
    intro x hx y hy heq
    change x∈(M.erase r).filter (c≤·) at hx
    change y∈(M.erase r).filter (c≤·) at hy
    rcases lt_trichotomy x y with h | h | h
    · exact (nosame x y hx hy h heq).elim
    · exact h
    · exact (nosame y x hy hx h heq.symm).elim
  have hbound : M.card-2≤(b-c)/6+1 := by
    have hsub : ((M.erase r).filter (c≤·)).image (fun x => (x-c)/6) ⊆ range ((b-c)/6+1) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hx' := le_max' (M.erase r) x (mem_filter.mp hx).1
      exact mem_range.mpr (by omega)
    have hh := card_le_card hsub
    rwa [card_image_of_injOn hin,htailEq,card_range] at hh
  have hbig : 4*M.card≤b := by
    rcases hthreshold with h | h <;> omega
  exact local_strong_of_penultimate hd h0 hl hn hb hr hbr hpen hmax hm hbig

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

def failedTranslations (P Q : Finset ℕ) (d : ℕ) : Finset ℕ :=
  Q.filter (fun x => x+d∉P)

def local_translation_count {P Q E : Finset ℕ} {l n : ℕ}
    (hl : 2*P.card≤l) (hn : l<n) (hmax : ∀ x∈P,x<l)
    (hrep : ∀ x∈Q,n+x∈R (insert l P))
    (hE : ∀ e∈E, 2*P.card-2<e ∧ e<n ∧ e∈R (insert l P) ∧ ∀ p∈P,e≠l+p) :
    (lowSums P).card+P.card+(failedTranslations P Q (n-l)).card+E.card ≤
      (R (insert l P)).card := by
  let B := lowSums P
  let T := P.image (l+·)
  let F := (failedTranslations P Q (n-l)).image (n+·)
  have hB : B⊆R (insert l P) := fun _ hx =>
    R_mono (subset_insert l P) (mem_inter.mp hx).2
  have hT : T⊆R (insert l P) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_R.mpr ⟨l,mem_insert_self _ _,x,mem_insert_of_mem hx,by have := hmax x hx; omega,rfl⟩
  have hF : F⊆R (insert l P) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hrep _ (mem_filter.mp hx).1
  have hE' : E⊆R (insert l P) := fun _ he => (hE _ he).2.2.1
  have hBT : Disjoint B T := by
    rw [disjoint_left]
    intro x hx hy
    change x ∈ Icc 1 (2*P.card-2) ∩ R P at hx
    have hh : x≤2*P.card-2 := (mem_Icc.mp (mem_inter.mp hx).1).2
    have hh₀ : 1≤x := (mem_Icc.mp (mem_inter.mp hx).1).1
    obtain ⟨z,_,he⟩ := mem_image.mp hy
    change l+z=x at he
    omega
  have hBTF : Disjoint (B∪T) F := by
    rw [disjoint_left]
    intro y hy hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    rcases mem_union.mp hy with hb | ht
    · change _ ∈ Icc 1 (2*P.card-2) ∩ R P at hb
      have hh : n+x≤2*P.card-2 := (mem_Icc.mp (mem_inter.mp hb).1).2
      omega
    · obtain ⟨p,hp,he⟩ := mem_image.mp ht
      have heq : x+(n-l)=p := by omega
      exact (mem_filter.mp hx).2 (heq.symm ▸ hp)
  have hBTFE : Disjoint (B∪T∪F) E := by
    rw [disjoint_left]
    intro y hy he
    obtain ⟨he₁,he₂,_,he₄⟩ := hE _ he
    rcases mem_union.mp hy with hy | hf
    · rcases mem_union.mp hy with hb | ht
      · change _ ∈ Icc 1 (2*P.card-2) ∩ R P at hb
        have h : y≤2*P.card-2 := (mem_Icc.mp (mem_inter.mp hb).1).2
        omega
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
        exact he₄ _ hp rfl
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hf
      omega
  have hsub := card_le_card (union_subset (union_subset (union_subset hB hT) hF) hE')
  rwa [card_union_of_disjoint hBTFE,card_union_of_disjoint hBTF,card_union_of_disjoint hBT,
    card_image_of_injective _ (add_right_injective _),
    card_image_of_injective _ (add_right_injective _)] at hsub

def local_translation_enough {P Q E : Finset ℕ} {l n : ℕ}
    (hl : 2*P.card≤l) (hn : l<n) (hmax : ∀ x∈P,x<l)
    (hrep : ∀ x∈Q,n+x∈R (insert l P))
    (hE : ∀ e∈E, 2*P.card-2<e ∧ e<n ∧ e∈R (insert l P) ∧ ∀ p∈P,e≠l+p)
    (hEnough : (lowMissing P).card≤(failedTranslations P Q (n-l)).card+E.card) :
    3*(insert l P).card-5≤(R (insert l P)).card := by
  have h := local_translation_count hl hn hmax hrep hE
  have hc := lowSums_card_add_missing P
  have hnot : l∉P := fun mem => (lt_irrefl l) (hmax l mem)
  rw [card_insert_of_notMem hnot]
  omega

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

def high_odd_flip_full {P : Finset ℕ} (hP : 3 ≤ P.card) (h0 : 0 ∈ P) (h1 : 1 ∈ P)
    (hmax : ∀ x ∈ P, x < 2*P.card-2) (hc : 2*P.card-1 ∉ R P) :
    ∀ x, 2 ≤ x → x ≤ 2*P.card-3 → (x ∈ P ↔ 2*P.card-1-x ∉ P) := by
  let c := 2*P.card-1
  let F := P.erase 0 |>.erase 1
  have hF : F.card=P.card-2 := by
    dsimp [F]
    rw [card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
    omega
  have hloc : ∀ y ∈ F, y∈P ∧ 2≤y ∧ y≤c-2 := by
    intro y hy
    change y ∈ (P.erase 0).erase 1 at hy
    obtain ⟨hyn1,hy⟩ := mem_erase.mp hy
    obtain ⟨hyn0,hy⟩ := mem_erase.mp hy
    have hm := hmax y hy
    exact ⟨hy,by omega,by dsimp [c]; omega⟩
  have hinj : Set.InjOn (foldAt c) (F : Set ℕ) := by
    apply (foldAt_injOn hc).mono
    intro x hx
    obtain ⟨hm,_,hhi⟩ := hloc x hx
    exact mem_filter.mpr ⟨hm,by omega⟩
  have heq : F.image (foldAt c) = Icc 2 (c/2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hl,hhi⟩ := hloc y hy
      exact mem_Icc.mpr ⟨le_min hl (by omega),foldAt_le_half (by omega)⟩
    · rw [card_image_of_injOn hinj,hF,Nat.card_Icc]
      dsimp [c]
      omega
  intro x hxl hxh
  have hp : x ∈ P ∨ c-x ∈ P := by
    have hxm : foldAt c x ∈ Icc 2 (c/2) :=
      mem_Icc.mpr ⟨le_min hxl (by dsimp [c]; omega),foldAt_le_half (by dsimp [c]; omega)⟩
    rw [← heq] at hxm
    obtain ⟨y,hy,he⟩ := mem_image.mp hxm
    obtain ⟨hyP,_,hh⟩ := hloc y hy
    rcases foldAt_eq_or_sum (by dsimp [c]; omega) (by omega) he.symm with hi | hi
    · exact Or.inl (hi ▸ hyP)
    · exact Or.inr ((show c-x=y by dsimp [c] at *; omega) ▸ hyP)
  constructor
  · intro hx hy
    exact hc (mem_R.mpr ⟨x,hx,c-x,hy,by dsimp [c]; omega,by dsimp [c]; omega⟩)
  · exact hp.resolve_right

end OMA.FL
namespace OMA.FL.S2
open Finset

end OMA.FL.S2

namespace OMA.FL.B2
open Finset OMA.FL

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

end

end OMA.FL.B2

namespace OMA.FL.B2
open Finset OMA.FL

section
variable {A : Finset ℕ} {l : ℕ}

end

end OMA.FL.B2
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

private def pair_rep_interval {A : Finset ℕ} {u v : ℕ}
    (hs : u+v ∉ R A) :
    let B := A ∩ Icc u v
    let f := fun x : ℕ => min x (u+v-x)
    Set.InjOn f B ∧ B.image f ⊆ Icc u ((u+v)/2) := by
  dsimp only
  constructor
  · intro x hx y hy he
    have hxA := (mem_inter.mp hx).1
    have hyA := (mem_inter.mp hy).1
    have hxI := mem_Icc.mp (mem_inter.mp hx).2
    have hyI := mem_Icc.mp (mem_inter.mp hy).2
    by_contra hne
    apply hs
    refine mem_R.mpr ⟨x,hxA,y,hyA,hne,?_⟩
    simp only [min_def] at he
    split_ifs at he <;> omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hxI := mem_Icc.mp (mem_inter.mp hx).2
    apply mem_Icc.mpr
    simp only [min_def]
    split_ifs <;> omega

def no_sum_saturated_pair {A : Finset ℕ} {u v x y : ℕ}
    (hs : u+v ∉ R A) (hc : (u+v)/2+1-u ≤ (A ∩ Icc u v).card)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x+y=u+v) :
    x ∈ A ∨ y ∈ A := by
  obtain ⟨hi,hh⟩ := pair_rep_interval hs
  have heq := eq_of_subset_of_card_le hh (by rw [card_image_of_injOn hi,Nat.card_Icc]; exact hc)
  have hxI := mem_Icc.mp hx
  have hyI := mem_Icc.mp hy
  have hz : min x y ∈ Icc u ((u+v)/2) := by
    apply mem_Icc.mpr
    simp only [min_def]; split_ifs <;> omega
  rw [← heq] at hz
  obtain ⟨z,hza,he⟩ := mem_image.mp hz
  have hzA := (mem_inter.mp hza).1
  have hzI := mem_Icc.mp (mem_inter.mp hza).2
  have hzxy : z=x ∨ z=y := by
    simp only [min_def] at he
    split_ifs at he <;> omega
  rcases hzxy with rfl | rfl
  · exact Or.inl hzA
  · exact Or.inr hzA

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

def only_two_low_of_even_double_missing {P : Finset ℕ}
    (hp : 8 ≤ P.card) (hm : ∀ x ∈ P, x < 2*P.card-2)
    (hhead : P.filter (· ≤ 5)={0,1,3,5}) (h79 : 7 ∈ P ∨ 9 ∈ P)
    (hM : 2*P.card+2 ∉ R P) (hM2 : 2*P.card+4 ∉ R P) :
    lowMissing P ⊆ {2} := by
  let k := P.card+1
  have hk : 9 ≤ k := by omega
  have hB (x : ℕ) (hx : x ∈ P) : x ≤ 2*k-5 := by
    have := hm x hx
    omega
  have hsmall (x : ℕ) (hx : x ∈ ({0,1,3,5} : Finset ℕ)) : x ∈ P := by
    rw [← hhead] at hx
    exact (mem_filter.mp hx).1
  have hlo : ({0,1,3} : Finset ℕ)⊆P := by
    intro x hx
    apply hsmall
    simp only [mem_insert,mem_singleton] at hx ⊢
    omega
  have h0 := hsmall 0 (by decide)
  have h1 := hsmall 1 (by decide)
  have h3 := hsmall 3 (by decide)
  have h5 := hsmall 5 (by decide)
  have hset : P ∩ Icc 5 (2*k-5) = P \ ({0,1,3} : Finset ℕ) := by
    ext x
    simp only [mem_inter,mem_Icc,mem_sdiff,mem_insert,mem_singleton,not_or]
    constructor
    · rintro ⟨hx,hx5,hxL⟩
      exact ⟨hx,by omega,by omega,by omega⟩
    · rintro ⟨hx,hx0,hx1,hx3⟩
      refine ⟨hx,?_,hB x hx⟩
      by_contra! h
      have hmem : x ∈ P.filter (· ≤ 5) := mem_filter.mpr ⟨hx,by omega⟩
      rw [hhead] at hmem
      simp only [mem_insert,mem_singleton] at hmem
      omega
  have hcard : (P ∩ Icc 5 (2*k-5)).card=k-4 := by
    rw [hset,card_sdiff_of_subset hlo,show ({0,1,3} : Finset ℕ).card=3 by decide]
    omega
  have hforbid : 5+(2*k-5) ∉ R P := by
    rw [show 5+(2*k-5)=2*P.card+2 by omega]
    exact hM
  have hpairs (x y : ℕ) (hx : 5 ≤ x ∧ x ≤ 2*k-5) (hy : 5 ≤ y ∧ y ≤ 2*k-5)
      (hs : x+y=2*k) : x ∈ P ∨ y ∈ P :=
    no_sum_saturated_pair hforbid (by omega) (mem_Icc.mpr hx) (mem_Icc.mpr hy) (by omega)
  have hmemb : k ∈ P := (hpairs k k (by omega) (by omega) (by omega)).elim id id
  have hd (j : ℕ) (hj : 5 ≤ k-2*j) : k-2*j ∈ P := by
    induction j with
    | zero => simpa using hmemb
    | succ j ih =>
      let x := k-2*j
      let y := 2*k+2-x
      have hx : x ∈ P := ih (by omega)
      have hy : y ∉ P := by
        intro hm'
        exact hM2 (mem_R.mpr ⟨x,hx,y,hm',by dsimp [x,y]; omega,by dsimp [x,y]; omega⟩)
      have hxy := hpairs (k-2*(j+1)) y (by omega) (by dsimp [x,y]; omega) (by dsimp [x,y]; omega)
      exact hxy.resolve_right hy
  have hr (x : ℕ) (hx : 5 ≤ x) (hx' : x ≤ k) (hpar : x%2=k%2) : x ∈ P := by
    have h := hd ((k-x)/2) (by omega)
    rwa [show k-2*((k-x)/2)=x by omega] at h
  have hnear : k-1 ∈ P ∨ k+1 ∈ P := hpairs (k-1) (k+1) (by omega) (by omega) (by omega)
  obtain ⟨e,he,heP⟩ : ∃ e, (e=k-1 ∨ e=k+1) ∧ e ∈ P := by
    rcases hnear with h | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  intro s hs
  simp only [lowMissing,mem_sdiff,mem_Icc,mem_singleton] at hs ⊢
  obtain ⟨⟨hs1,hsL⟩,hsR⟩ := hs
  by_contra hne
  apply hsR
  have hsum (x y : ℕ) (hx : x ∈ P) (hy : y ∈ P) (hxy : x≠y) (hh : x+y=s) : s ∈ R P :=
    mem_R.mpr ⟨x,hx,y,hy,hxy,hh⟩
  by_cases hkodd : k%2=1
  · have ho (x : ℕ) (hxo : x%2=1) (hxK : x ≤ k) : x ∈ P := by
      by_cases h5' : 5 ≤ x
      · exact hr x h5' hxK (by omega)
      · have h : x=1 ∨ x=3 := by omega
        rcases h with rfl | rfl <;> assumption
    by_cases hsOdd : s%2=1
    · by_cases hsK : s ≤ k
      · exact hsum 0 s h0 (ho s hsOdd hsK) (by omega) (by omega)
      · exact hsum e (s-e) heP (ho _ (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega))
          (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
    · by_cases hsK : s ≤ k+1
      · exact hsum 1 (s-1) h1 (ho _ (by omega) (by omega)) (by omega) (by omega)
      · exact hsum k (s-k) hmemb (ho _ (by omega) (by omega)) (by omega) (by omega)
  · have hk10 : 10 ≤ k := by omega
    have heven (x : ℕ) (hx : 6 ≤ x) (hx' : x ≤ k) (hpar : x%2=0) : x ∈ P :=
      hr x (by omega) hx' (by omega)
    by_cases hsOdd : s%2=1
    · by_cases hs5 : s ≤ 5
      · have h : s=1 ∨ s=3 ∨ s=5 := by omega
        rcases h with rfl | rfl | rfl
        · exact hsum 0 1 h0 h1 (by decide) rfl
        · exact hsum 0 3 h0 h3 (by decide) rfl
        · exact hsum 0 5 h0 h5 (by decide) rfl
      · by_cases hsK : s ≤ k+1
        · exact hsum 1 (s-1) h1 (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
        · by_cases hsK' : s ≤ k+5
          · exact hsum 5 (s-5) h5 (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
          · exact hsum e (s-e) heP (heven _ (by rcases he with h|h <;> omega)
              (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega))
              (by rcases he with h|h <;> omega) (by rcases he with h|h <;> omega)
    · by_cases hs12 : s ≤ 12
      · have h : s=4 ∨ s=6 ∨ s=8 ∨ s=10 ∨ s=12 := by omega
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hsum 1 3 h1 h3 (by decide) rfl
        · exact hsum 1 5 h1 h5 (by decide) rfl
        · exact hsum 3 5 h3 h5 (by decide) rfl
        · exact hsum 0 10 h0 (heven _ (by omega) (by omega) (by omega)) (by decide) rfl
        · rcases h79 with h | h
          · exact hsum 5 7 h5 h (by decide) rfl
          · exact hsum 3 9 h3 h (by decide) rfl
      · by_cases hh : s ≤ k+6
        · exact hsum 6 (s-6) (heven _ (by omega) (by omega) (by omega))
            (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)
        · exact hsum k (s-k) hmemb (heven _ (by omega) (by omega) (by omega)) (by omega) (by omega)

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

private def odd_prefix_low {P : Finset ℕ} (hp : 8  ≤  P.card) (h0 : 0  ∈  P)
    (hmax : ∀ x  ∈  P, x < 2*P.card-2)
    (hodd : ∀ x  ∈  P, 0 < x → x%2=1) : lowMissing P⊆{2} := by
  let T := (range (P.card-1)).image (fun i => 2*i+1)
  have ht (x : ℕ) : x ∈ T ↔ ∃ i<P.card-1,x=2*i+1 := by simp [T,eq_comm]
  have hsub : P⊆insert 0 T := by
    intro x hx
    by_cases h : x=0
    · exact mem_insert.mpr (Or.inl h)
    have hm := hmax x hx
    have he := hodd x hx (by omega)
    exact mem_insert_of_mem ((ht x).mpr ⟨x/2,by omega,by omega⟩)
  have hc : T.card=P.card-1 := by
    dsimp [T]
    rw [card_image_of_injective _ (show Function.Injective (fun i : ℕ => 2*i+1) from by
      intro a b h
      change 2*a+1=2*b+1 at h
      omega),card_range]
  have h0T : 0∉T := by
    intro hx
    obtain ⟨i,_,hi⟩ := (ht _).mp hx
    omega
  have heq : insert 0 T=P := (eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem h0T,hc]; omega)).symm
  have odd_mem (x : ℕ) (hxp : 0<x) (hxu : x ≤ 2*P.card-3) (hx : x%2=1) : x ∈ P := by
    rw [←heq]
    exact mem_insert_of_mem ((ht x).mpr ⟨x/2,by omega,by omega⟩)
  intro x hx
  by_contra he
  have hne : x≠2 := by simpa using he
  obtain ⟨hxp,hxu,hxn⟩ := lowMissing_facts hx
  apply hxn
  by_cases ho : x%2=1
  · exact mem_R.mpr ⟨0,h0,x,odd_mem x hxp (by omega) ho,by omega,by omega⟩
  exact mem_R.mpr ⟨1,odd_mem _ (by decide) (by omega) (by decide),
    x-1,odd_mem _ (by omega) (by omega) (by omega),by omega,by omega⟩

private def some_four_pair {P : Finset ℕ} (hp : 8 ≤ P.card)
    (hmax : ∀ x ∈ P,x<2*P.card-2) (hhead : P.filter (· ≤ 5)={0,1,3,5})
    (hn : 2*P.card ∉ R P) : 2*P.card-4 ∈ P := by
  have h4n : 4∉P := fun h => (by decide : (4:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
  have h0 : 0 ∈ P := (mem_filter.mp (hhead.symm ▸ (by decide : (0:ℕ) ∈ {0,1,3,5}))).1
  have h1 : 1 ∈ P := (mem_filter.mp (hhead.symm ▸ (by decide : (1:ℕ) ∈ {0,1,3,5}))).1
  have h2n : 2∉P := fun h => (by decide : (2:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
  let v := 2*P.card-3
  have he : P∩Icc 3 v=(P.erase 0).erase 1 := by
    ext x
    simp only [mem_inter,mem_Icc,mem_erase]
    constructor
    · rintro ⟨hx,hx₁,hx₂⟩
      exact ⟨by omega,by omega,hx⟩
    · rintro ⟨hx₁,hx₀,hx⟩
      have hn2 : x≠2 := fun he => h2n (he ▸ hx)
      have hxu := hmax x hx
      exact ⟨hx,by omega,by dsimp [v]; omega⟩
  have hc : (P∩Icc 3 v).card=P.card-2 := by
    rw [he,card_erase_of_mem (mem_erase.mpr ⟨by decide,h1⟩),card_erase_of_mem h0]
    omega
  have hh := no_sum_saturated_pair (u:=3) (v:=v) (x:=4) (y:=2*P.card-4)
    (A:=P) (by simpa only [show 3+v=2*P.card by dsimp [v]; omega] using hn)
    (by rw [hc]; dsimp [v]; omega)
    (mem_Icc.mpr ⟨by decide,by dsimp [v]; omega⟩)
    (mem_Icc.mpr ⟨by omega,by dsimp [v]; omega⟩) (by dsimp [v]; omega)
  exact hh.resolve_left h4n

def local_P16_large {P : Finset ℕ} {l : ℕ} (hp : 8 ≤ P.card)
    (hmax : ∀ x ∈ P,x<2*P.card-2) (hden : DensePrefix P) (hl : 2*P.card ≤ l)
    (hhead : P.filter (· ≤ 5)={0,1,3,5}) (h79 : 7 ∈ P ∨ 9 ∈ P) :
    3*(insert l P).card-5 ≤ (R (insert l P)).card := by
  have hp' : ∀ a ∈ P,a<l := fun a ha => by have := hmax a ha; omega
  have hlP : l∉P := fun h => (lt_irrefl l) (hp' _ h)
  have head_mem {x : ℕ} (hx : x ∈ ({0,1,3,5} : Finset ℕ)) : x ∈ P :=
    (mem_filter.mp (hhead.symm ▸ hx)).1
  have h0 := head_mem (x:=0) (by decide)
  have h1 := head_mem (x:=1) (by decide)
  have h3 := head_mem (x:=3) (by decide)
  have h5 := head_mem (x:=5) (by decide)
  have h2n : 2∉P := fun h => (by decide : (2:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
  have h4n : 4∉P := fun h => (by decide : (4:ℕ)∉{0,1,3,5}) (hhead ▸ mem_filter.mpr ⟨h,by decide⟩)
  let p := P.card
  let M := lowMissing P
  have h2m : 2 ∈ M := by
    apply mem_sdiff.mpr
    refine ⟨mem_Icc.mpr ⟨by decide,by omega⟩,?_⟩
    intro he
    obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_R.mp he
    have hna : a≠2 := fun e => h2n (e ▸ ha)
    have hnb : b≠2 := fun e => h2n (e ▸ hb)
    omega
  have low (x : ℕ) (hx : x ∈ M) (hne : x≠2) : 14 ≤ x := by
    obtain ⟨hxp,hxu,hxn⟩ := lowMissing_facts hx
    have he := missing_even hden hxn hxu
    by_contra! h
    have hc : x=4 ∨ x=6 ∨ x=8 ∨ x=10 ∨ x=12 := by omega
    apply hxn
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact mem_R.mpr ⟨1,h1,3,h3,by decide,by decide⟩
    · exact mem_R.mpr ⟨1,h1,5,h5,by decide,by decide⟩
    · exact mem_R.mpr ⟨3,h3,5,h5,by decide,by decide⟩
    · rcases h79 with h7 | h9
      · exact mem_R.mpr ⟨3,h3,7,h7,by decide,by decide⟩
      · exact mem_R.mpr ⟨1,h1,9,h9,by decide,by decide⟩
    · rcases h79 with h7 | h9
      · exact mem_R.mpr ⟨5,h5,7,h7,by decide,by decide⟩
      · exact mem_R.mpr ⟨3,h3,9,h9,by decide,by decide⟩
  by_cases hbig : 3 ≤ M.card
  · have he : (M.erase 2).Nonempty := card_pos.mp (by rw [card_erase_of_mem h2m]; omega)
    let c := (M.erase 2).min' he
    have hcE : c ∈ M.erase 2 := min'_mem _ _
    have hc := mem_of_mem_erase hcE
    have hc₁₄ := low c hc (ne_of_mem_erase hcE)
    have hsec : (M.filter (·<c)).card=1 := by
      have hs : M.filter (·<c)={2} := by
        ext x
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hx,hxc⟩
          by_contra h
          exact (not_lt_of_ge (min'_le (M.erase 2) x (mem_erase.mpr ⟨h,hx⟩))) hxc
        · rintro rfl
          exact ⟨h2m,by omega⟩
      rw [hs,card_singleton]
    exact local_strong_threshold hden h0 hl hlP hmax hc hsec (Or.inl ⟨hbig,by omega⟩)
  have extra (E : Finset ℕ) (hcard : M.card ≤ E.card)
      (hE : ∀ e ∈ E,2*p-2<e ∧ e ∈ R P ∧ ∀ x ∈ P,e≠l+x) :
      3*(insert l P).card-5 ≤ (R (insert l P)).card := by
    have hn := (insert l E).max'_mem (by simp)
    let n := (insert l E).max' (by simp)+1
    have hnl : l<n := by
      have hle := le_max' (insert l E) l (mem_insert_self _ _)
      dsimp [n]
      omega
    apply local_translation_enough (E:=E) (Q:=∅) hl hnl hp' (by simp)
    · intro e he
      obtain ⟨hlo,hrep,hneq⟩ := hE e he
      have hle := le_max' (insert l E) e (mem_insert_of_mem he)
      exact ⟨hlo,by dsimp [n]; omega,R_mono (subset_insert _ _) hrep,hneq⟩
    · have hempty : failedTranslations P ∅ (n-l)=∅ := by simp [failedTranslations]
      simpa [hempty] using hcard
  have only (e : ℕ) (hm : M.card ≤ 1) (he : 2*p-2<e) (hr : e ∈ R P)
      (hneq : ∀ x ∈ P,e≠l+x) : 3*(insert l P).card-5 ≤ (R (insert l P)).card := by
    apply extra {e} (by rwa [card_singleton])
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨he,hr,hneq⟩
  have two (e f : ℕ) (hne : e≠f)
      (he : 2*p-2<e) (hE : e ∈ R P) (he' : ∀ x ∈ P,e≠l+x)
      (hf : 2*p-2<f) (hF : f ∈ R P) (hf' : ∀ x ∈ P,f≠l+x) :
      3*(insert l P).card-5 ≤ (R (insert l P)).card := by
    apply extra {e,f} (by rw [card_pair hne]; omega)
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨he,hE,he'⟩
    · exact ⟨hf,hF,hf'⟩
  have no_shift₂ {e : ℕ} (he : e=l+2) : ∀ x ∈ P,e≠l+x := by
    intro x hx h
    exact h2n (by rwa [show 2=x by omega])
  have no_shift₄ {e : ℕ} (he : e=l+4) : ∀ x ∈ P,e≠l+x := by
    intro x hx h
    exact h4n (by rwa [show 4=x by omega])
  have before {e : ℕ} (he : e<l) : ∀ x ∈ P,e≠l+x := by intros; omega
  by_cases hc : 2*p-1 ∈ R P
  · by_cases hms : M.card ≤ 1
    · exact only _ hms (by omega) hc (before (by omega))
    by_cases hl0 : l=2*p
    · by_cases hR₂ : 2*p+2 ∈ R P
      · exact two _ _ (by omega) (by omega) hc (before (by omega))
          (by omega) hR₂ (no_shift₂ (by omega))
      by_cases hR₄ : 2*p+4 ∈ R P
      · exact two _ _ (by omega) (by omega) hc (before (by omega))
          (by omega) hR₄ (no_shift₄ (by omega))
      have hsub := only_two_low_of_even_double_missing hp hmax hhead h79 hR₂ hR₄
      have hcc := card_le_card hsub
      change M.card ≤ ({2} : Finset ℕ).card at hcc
      rw [card_singleton] at hcc
      omega
    by_cases hr : 2*p ∈ R P
    · exact two _ _ (by omega) (by omega) hc (before (by omega))
        (by omega) hr (before (by omega))
    have hv : 2*p-4 ∈ P := some_four_pair hp hmax hhead hr
    by_cases hl1 : l=2*p+1
    · rcases h79 with h7 | h9
      · have hE : 2*p+3 ∈ R P := mem_R.mpr ⟨2*p-4,hv,7,h7,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
        exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (no_shift₂ (by omega))
      · have hE : 2*p+5 ∈ R P := mem_R.mpr ⟨2*p-4,hv,9,h9,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
        exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (no_shift₄ (by omega))
    have hE : 2*p+1 ∈ R P := mem_R.mpr ⟨2*p-4,hv,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
    exact two _ _ (by omega) (by omega) hc (before (by omega)) (by omega) hE (before (by omega))
  have hflip := high_odd_flip_full (by omega) h0 h1 hmax hc
  have hv : 2*p-3 ∈ P := by
    rw [show 2*p-3=2*p-1-2 by omega]
    apply (hflip _ (by omega) (by dsimp [p] at *; omega)).2
    change 2*p-1-(2*p-1-2)∉P
    rwa [show 2*p-1-(2*p-1-2)=2 by dsimp [p] at *; omega]
  have hu : 2*p-5 ∈ P := by
    rw [show 2*p-5=2*p-1-4 by omega]
    apply (hflip _ (by dsimp [p] at *; omega) (by dsimp [p] at *; omega)).2
    change 2*p-1-(2*p-1-4)∉P
    rwa [show 2*p-1-(2*p-1-4)=4 by dsimp [p] at *; omega]
  have hr₀ : 2*p ∈ R P := mem_R.mpr ⟨2*p-5,hu,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
  have hr₂ : 2*p+2 ∈ R P := mem_R.mpr ⟨2*p-3,hv,5,h5,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
  have hr₄ : 2*p+4 ∈ R P := by
    rcases h79 with h7 | h9
    · exact mem_R.mpr ⟨2*p-3,hv,7,h7,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
    · exact mem_R.mpr ⟨2*p-5,hu,9,h9,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
  by_cases hl3 : 2*p+3 ≤ l
  · exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hr₂ (before (by omega))
  by_cases hl2 : l=2*p+2
  · exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hr₄ (no_shift₂ (by omega))
  by_cases hl0 : l=2*p
  · exact two _ _ (by omega) (by omega) hr₂ (no_shift₂ (by omega)) (by omega) hr₄ (no_shift₄ (by omega))
  have hLe : l=2*p+1 := by omega
  by_cases h6 : 6 ∈ P
  · have hE : 2*p+3 ∈ R P := mem_R.mpr ⟨2*p-3,hv,6,h6,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
    exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hE (no_shift₂ (by omega))
  by_cases h8 : 8 ∈ P
  · have hE : 2*p+3 ∈ R P := mem_R.mpr ⟨2*p-5,hu,8,h8,by dsimp [p] at *; omega,by dsimp [p] at *; omega⟩
    exact two _ _ (by omega) (by omega) hr₀ (before (by omega)) (by omega) hE (no_shift₂ (by omega))
  let E := P.filter (fun x => 0<x ∧ x%2=0)
  by_cases hEN : E.Nonempty
  · let e := E.min' hEN
    have heE : e ∈ E := min'_mem _ _
    obtain ⟨heP,hep,heeven⟩ := mem_filter.mp heE
    have he10 : 10 ≤ e := by
      by_contra! h
      have hc : e=2 ∨ e=4 ∨ e=6 ∨ e=8 := by omega
      rcases hc with h | h | h | h
      · exact h2n (h ▸ heP)
      · exact h4n (h ▸ heP)
      · exact h6 (h ▸ heP)
      · exact h8 (h ▸ heP)
    have hEn : e-4∉P := by
      intro h
      have hm : e-4 ∈ E := mem_filter.mpr ⟨h,by omega,by omega⟩
      have := min'_le E (e-4) hm
      omega
    have heR : 2*p-3+e ∈ R P := mem_R.mpr ⟨2*p-3,hv,e,heP,by
      intro h
      have := heeven
      dsimp [p] at *
      omega,rfl⟩
    apply two (2*p) (2*p-3+e) (by dsimp [p] at *; omega) (by omega) hr₀ (before (by omega))
      (by dsimp [p] at *; omega) heR
    intro x hx he
    exact hEn (by rwa [show e-4=x by dsimp [p] at *; omega])
  have hodd : ∀ x ∈ P,0<x → x%2=1 := by
    intro x hx hxp
    by_contra! h
    exact hEN ⟨x,mem_filter.mpr ⟨hx,hxp,by omega⟩⟩
  have hsub := odd_prefix_low hp h0 hmax hodd
  have hcc := card_le_card hsub
  change M.card ≤ ({2} : Finset ℕ).card at hcc
  rw [card_singleton] at hcc
  exact only _ hcc (by omega) hr₀ (before (by omega))

end OMA.FL.S2
namespace OMA.FL.S2
open Finset

private def p16Base : Finset ℕ := {0,1,3,5}

private def p16_small_rows₆ :
    ∀ B ∈ powersetCard 2 (Icc 6 9), 7 ∈ B ∨ 9 ∈ B →
    (R (p16Base∪B)).card≥10 ∧
    ∀ l ∈ Icc 12 17, 16 ≤ (R (insert l (p16Base∪B))).card := by decide +kernel

private def p16_small_rows₇ :
    ∀ B ∈ powersetCard 3 (Icc 6 11), 7 ∈ B ∨ 9 ∈ B →
    (R (p16Base∪B)).card≥12 ∧
    ∀ l ∈ Icc 14 21, 19 ≤ (R (insert l (p16Base∪B))).card := by decide +kernel

private def many_above {P : Finset ℕ} {l b : ℕ}
    (hmax : ∀ x ∈ P,x ≤ b) (hl : b<l) (hlR : 2*b-1<l) :
    (R P).card+P.card ≤ (R (insert l P)).card := by
  let T := P.image (l+·)
  have hT : T⊆R (insert l P) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_R.mpr ⟨l,mem_insert_self _ _,a,mem_insert_of_mem ha,by have := hmax a ha; omega,rfl⟩
  have hTcard : T.card=P.card := card_image_of_injective _ (add_right_injective _)
  have hd : Disjoint (R P) T := by
    rw [disjoint_left]
    intro x hx ht
    obtain ⟨a,ha,b',hb',hne,hx⟩ := mem_R.mp hx
    have ha' := hmax a ha
    have hb'' := hmax b' hb'
    obtain ⟨z,hz,he⟩ := mem_image.mp ht
    change l+z=x at he
    omega
  have hh := card_le_card (union_subset (R_mono (subset_insert l P)) hT)
  rwa [card_union_of_disjoint hd,hTcard] at hh

private def local_p16_small {P : Finset ℕ} {l : ℕ}
    (hp : P.card=6 ∨ P.card=7) (hmax : ∀ x ∈ P,x<2*P.card-2)
    (hl : 2*P.card ≤ l) (hhead : P.filter (· ≤ 5)=p16Base) (h79 : 7 ∈ P ∨ 9 ∈ P) :
    3*(insert l P).card-5 ≤ (R (insert l P)).card := by
  let B := P.filter (6 ≤ ·)
  have hBcard : B.card=P.card-4 := by
    have hC := card_filter_add_card_filter_not (s:=P) (· ≤ 5)
    have he : P.filter (fun x => ¬x ≤ 5)=B := by
      ext x
      simp only [B,mem_filter]
      exact and_congr_right (fun _ => by omega)
    rw [hhead,he,show p16Base.card=4 by decide] at hC
    omega
  have hEq : p16Base∪B=P := by
    rw [←hhead]
    ext x
    simp only [B,mem_union,mem_filter]
    constructor
    · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
    · intro hx
      by_cases hb : x ≤ 5
      · exact Or.inl ⟨hx,hb⟩
      · exact Or.inr ⟨hx,by omega⟩
  have hB79 : 7 ∈ B ∨ 9 ∈ B := by
    rcases h79 with h7 | h9
    · exact Or.inl (mem_filter.mpr ⟨h7,by decide⟩)
    · exact Or.inr (mem_filter.mpr ⟨h9,by decide⟩)
  have hb : B⊆Icc 6 (2*P.card-3) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨hx',by have := hmax x hx; omega⟩
  have hlP : l∉P := fun h => by have := hmax l h; omega
  have hcount := card_insert_of_notMem hlP
  by_cases hlarge : l>4*P.card-7
  · have hR : 2*P.card-2 ≤ (R P).card := by
      rcases hp with h6 | h7
      · have hB : B ∈ powersetCard 2 (Icc 6 9) := mem_powersetCard.mpr
          ⟨by simpa only [h6] using hb,by omega⟩
        have h := (p16_small_rows₆ B hB hB79).1
        rw [hEq] at h
        omega
      · have hB : B ∈ powersetCard 3 (Icc 6 11) := mem_powersetCard.mpr
          ⟨by simpa only [h7] using hb,by omega⟩
        have h := (p16_small_rows₇ B hB hB79).1
        rw [hEq] at h
        omega
    have h := many_above (P:=P) (b:=2*P.card-3) (l:=l) (by
      intro x hx
      have := hmax x hx
      omega) (by omega) (by omega)
    omega
  rcases hp with h6 | h7
  · have hB : B ∈ powersetCard 2 (Icc 6 9) := mem_powersetCard.mpr
      ⟨by simpa only [h6] using hb,by omega⟩
    have h := (p16_small_rows₆ B hB hB79).2 l (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [hEq] at h
    omega
  · have hB : B ∈ powersetCard 3 (Icc 6 11) := mem_powersetCard.mpr
      ⟨by simpa only [h7] using hb,by omega⟩
    have h := (p16_small_rows₇ B hB hB79).2 l (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [hEq] at h
    omega

def p16 : P16 := by
  intro A l hk hA hd hh hn
  let P := A.erase l
  obtain ⟨hden,h0,hl,hmax⟩ := dense_data (by omega) hA hd
  change DensePrefix P at hden
  change 2*P.card ≤ l at hl
  have hc : P.card+1=A.card := by dsimp [P]; rw [card_erase_of_mem hA.2.1]; omega
  have hl₁ : 12 ≤ l := by omega
  have hphead : P.filter (· ≤ 5)={0,1,3,5} := by
    rw [←hh]
    ext x
    simp only [P,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨_,hx⟩,hxu⟩
      exact ⟨hx,hxu⟩
    · rintro ⟨hx,hxu⟩
      exact ⟨⟨by omega,hx⟩,hxu⟩
  have h79 : 7 ∈ P ∨ 9 ∈ P := by
    by_contra! hn' 
    obtain ⟨h7n,h9n⟩ := hn'
    let T : Finset ℕ := {0,1,3,5,6,8}
    have hT : (P.filter (·<10))⊆T := by
      intro x hx
      obtain ⟨hx,hxu⟩ := mem_filter.mp hx
      by_cases h5 : x ≤ 5
      · have ht : x ∈ P.filter (· ≤ 5) := mem_filter.mpr ⟨hx,h5⟩
        rw [hphead] at ht
        simp only [T,mem_insert,mem_singleton] at ht ⊢
        omega
      have hx7 : x≠7 := fun e => h7n (e ▸ hx)
      have hx9 : x≠9 := fun e => h9n (e ▸ hx)
      simp only [T,mem_insert,mem_singleton]
      omega
    have hTcard : T.card=6 := by decide
    have hPe : P.filter (·<10)=T := eq_of_subset_of_card_le hT (by
      rw [hTcard]
      exact hden 5 (by decide) (by omega))
    have hfinal : A.filter (· ≤ 8)=T := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx,hxu⟩ := mem_filter.mp hx
        rw [←hPe]
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hx⟩,by omega⟩
      · intro hx
        have hxu : x ≤ 8 := by simp only [T,mem_insert,mem_singleton] at hx; omega
        have hy := (mem_filter.mp (hPe.symm ▸ hx)).1
        exact mem_filter.mpr ⟨mem_of_mem_erase hy,hxu⟩
    exact hn hfinal
  rw [←insert_erase hA.2.1]
  change 3*(insert l P).card-5 ≤ (R (insert l P)).card
  by_cases hbig : 8 ≤ P.card
  · exact local_P16_large hbig hmax hden hl hphead h79
  exact local_p16_small (by omega) hmax hl hphead h79

end OMA.FL.S2
namespace OMA.FL.S2
open Finset OMA.S_arxiv_2402_01471

def case3c : (∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
      (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
      B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → 3 * B.card - 5 ≤ (restrictedSumset B).card) := by
  intro B m hk h0 hm hmax hg hd hdiam h5 h8
  exact p16 B m hk ⟨h0,hm,hmax,hg⟩ ⟨hd,hdiam⟩ h5 h8

end OMA.FL.S2

theorem OMA.solution : OMA.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H3_R1.H2 := OMA.FL.S2.case3c
