import OMAReductions.R_arxiv_2608_04760_R2_H2_R2


-- Local copy of the restricted sumset in the A ×ˢ A form these proofs were written for. It is definitionally equal to
-- OMA.S_arxiv_2608_04760.restrictedSumset (A ×ˢ A unfolds to A.product A); OMA.solution below meets the
-- hypothesis of this problem through that definitional equality.
namespace OMA.S_arxiv_2402_01471
def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)
end OMA.S_arxiv_2402_01471

-- Step arxiv-2608.04760.R2.H2.R2.H2 (lead): the critical bound at k <= 7 and the T3 table for 7 <= q <= 12,
-- from the accepted proofs of the earlier tree (211959), each in its own namespace; the q = 12 table
-- check is split into four parameter ranges to bound memory.
-- Credit: @auto-network


-- Reduction arxiv-2608.04760.R2.H2.R2.H2.R1 of step H2 (second largest element below 2k-4) of
-- arxiv-2608.04760.R2.H2.R2 (The Freiman-Lev conjecture on restricted sumsets).
-- Credit: @auto-network
-- H1: the repaired critical bound for at most 7 elements (two explicit exceptions);
-- H2: finite checks of the odd-diameter two-gap patterns for 7 <= q <= 12 (Wang-Tang 2402.01471, T3);
-- H3: the critical-diameter bound for more than 7 elements (Wang-Tang, Contrib. Discrete Math. 2025);
-- H4: the engine of Wang-Tang 2402.01471, Theorem 1.1, assuming the contents of H1, H2 and H3.

namespace FLR2H2R1
open OMA.S_arxiv_2402_01471 Finset

def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 3 ≤ A.card → A.card ≤ 7 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
      (l + 4 = 2 * A.card ∨ l + 3 = 2 * A.card) →
      3 * A.card - 7 ≤ (restrictedSumset A).card ∨ A = {0, 1, 4, 5, 6, 9, 10} ∨ A = {0, 2, 3, 5, 7, 8, 10}

def H2 : Prop :=
  ∀ q ∈ Icc 7 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))


end FLR2H2R1


-- Reduction arxiv-2608.04760.R2.H2.R2.H2.R1.H2.R1: the finite odd-pattern checks for 7 <= q <= 12, split
-- into three shards by q so that each step file stays within the checker's memory limit.
-- Credit: @auto-network

namespace FLR2H2R1H2R1
open OMA.S_arxiv_2402_01471 Finset

def H1 : Prop :=
  ∀ q ∈ Icc 7 9,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))

def H2 : Prop :=
  ∀ q ∈ Icc 10 11,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))

def H3 : Prop :=
  ∀ q ∈ Icc 12 12,
      let l := 2 * q - 3
      ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
        let d := w₂ - w₁
        let m := d.gcd l
        let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
        ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
          let A := insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
            ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))
          A.card = q → 0 ∈ A →
          ((l - 1 ∈ A → l - 3 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (restrictedSumset (insert n A)).card) ∧
           (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (restrictedSumset A).card = 3 * q - 7 →
            l - 5 ∈ A ∧ l - 4 ∉ A))

theorem main : H1 → H2 → H3 → FLR2H2R1.H2 := by
  intro h1 h2 h3 q hq
  simp only [mem_Icc] at hq
  rcases (show q ≤ 9 ∨ (10 ≤ q ∧ q ≤ 11) ∨ q = 12 by omega) with h | h | h
  · exact h1 q (mem_Icc.2 ⟨hq.1, h⟩)
  · exact h2 q (mem_Icc.2 h)
  · exact h3 q (mem_Icc.2 ⟨by omega, by omega⟩)

end FLR2H2R1H2R1

namespace StepT3

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

end OMA.FL


namespace OMA.FL
open Finset

def T3_oddPattern (l d m v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
    ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))

def T3_finiteCheck (q : ℕ) : Prop :=
  let l := 2 * q - 3
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → (R A).card = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (R (insert n A)).card) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (R A).card = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

end OMA.FL


namespace OMA.FL
open Finset

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as

private theorem mem_pairSums {xs : List ℕ} {t : ℕ} :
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

private theorem testBit_pack {l : List ℕ} {t : ℕ} : (pack l).testBit t ↔ t ∈ l := by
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

theorem T3_fast_card_eq (cap : ℕ) (A : Finset ℕ) (hA : ∀ s ∈ A, s < cap) (hcap : ∀ s ∈ R A, s < cap) :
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

theorem T3_fast_card_eq_of_bound {cap b : ℕ} {A : Finset ℕ}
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

end OMA.FL


namespace OMA.FL
open Finset

def T3_finiteFast (q : ℕ) : Prop :=
  let l := 2 * q - 3
  let cap := 4 * l + 1
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ T3_fast_card cap (insert n A)) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

theorem T3_finite_of_fast {q : ℕ} (hq : 3 ≤ q) (h : T3_finiteFast q) : T3_finiteCheck q := by
  unfold T3_finiteFast at h
  unfold T3_finiteCheck
  dsimp only at h ⊢
  intro w₁ hw₁ w₂ hw₂ U hU hcard hz
  let l := 2*q-3
  let d := w₂-w₁
  let m := d.gcd l
  let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
  let A := T3_oddPattern l d m v U
  have ht := h w₁ hw₁ w₂ hw₂ U hU hcard hz
  have hml : m ∣ l := Nat.gcd_dvd_right ..
  have hlo : 0 < l := by dsimp [l]; omega
  have hu : U ⊆ range m := (mem_powersetCard.mp hU).1.trans (erase_subset ..)
  have hb : ∀ x ∈ A, x ≤ l := by
    intro x hx
    simp only [A,T3_oddPattern,mem_insert,mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hui,hii⟩ := mem_product.mp hi
      have hul := mem_range.mp (hu hui)
      have hil := mem_range.mp hii
      have hb := Nat.mul_le_mul_right m (show i+1 ≤ l/m by omega)
      rw [Nat.div_mul_cancel hml, Nat.succ_mul] at hb
      dsimp
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (Nat.mod_lt _ hlo).le
  have heq : T3_fast_card (4 * l + 1) A = (R A).card :=
    T3_fast_card_eq_of_bound hb (by omega)
  change ((l-1 ∈ A → l-3 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        ∀ n ∈ Ico (l+3) (2*l), 3*q-4 ≤ T3_fast_card (4*l+1) (insert n A)) ∧
       (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        l-5 ∈ A ∧ l-4 ∉ A)) at ht
  rw [heq] at ht
  refine ⟨?_,ht.2⟩
  intro h1 h3 hR n hn
  have htn := ht.1 h1 h3 hR n hn
  have hb' : ∀ x ∈ insert n A, x ≤ 2*l := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_Ico.mp hn).2.le
    · have := hb x hx
      omega
  rwa [T3_fast_card_eq_of_bound hb' (by omega)] at htn

end OMA.FL


namespace OMA.FL
open Finset

def T3_finiteFastR (q lo hi : ℕ) : Prop :=
  let l := 2 * q - 3
  let cap := 4 * l + 1
  ∀ w₁ ∈ Ico lo hi, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ T3_fast_card cap (insert n A)) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

theorem T3_fast_split (q m : ℕ) (h1 : T3_finiteFastR q 1 m)
    (h2 : T3_finiteFastR q m (2 * q - 3)) : T3_finiteFast q := by
  unfold T3_finiteFastR at h1 h2
  unfold T3_finiteFast
  dsimp only at h1 h2 ⊢
  intro w₁ hw₁
  rcases Nat.lt_or_ge w₁ m with h | h
  · exact h1 w₁ (mem_Ico.2 ⟨(mem_Ico.1 hw₁).1, h⟩)
  · exact h2 w₁ (mem_Ico.2 ⟨h, (mem_Ico.1 hw₁).2⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem T3_q12_lo : T3_finiteFastR 12 1 5 := by
  unfold T3_finiteFastR
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem T3_q12_57 : T3_finiteFastR 12 5 7 := by
  unfold T3_finiteFastR
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem T3_q12_mid : T3_finiteFastR 12 7 12 := by
  unfold T3_finiteFastR
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem T3_q12_top : T3_finiteFastR 12 12 21 := by
  unfold T3_finiteFastR
  decide +kernel

theorem T3_fast_join (q a b c : ℕ) (h1 : T3_finiteFastR q a b) (h2 : T3_finiteFastR q b c) :
    T3_finiteFastR q a c := by
  unfold T3_finiteFastR at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  intro w₁ hw₁
  rcases Nat.lt_or_ge w₁ b with h | h
  · exact h1 w₁ (mem_Ico.2 ⟨(mem_Ico.1 hw₁).1, h⟩)
  · exact h2 w₁ (mem_Ico.2 ⟨h, (mem_Ico.1 hw₁).2⟩)

theorem T3_q12_hi : T3_finiteFastR 12 7 21 := T3_fast_join 12 7 12 21 T3_q12_mid T3_q12_top

end OMA.FL

open OMA.S_arxiv_2402_01471 OMA.FL Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem solution_ : FLR2H2R1H2R1.H3 := by
  change ∀ q ∈ Icc 12 12, T3_finiteCheck q
  have h : ∀ q ∈ Icc 12 12, T3_finiteFast q := by
    intro q hq
    obtain rfl : q = 12 := by simp only [mem_Icc] at hq; omega
    exact T3_fast_split 12 5 T3_q12_lo (T3_fast_join 12 5 7 21 T3_q12_57 T3_q12_hi)
  intro q hq
  apply T3_finite_of_fast (q := q)
  · have := (mem_Icc.mp hq).1
    omega
  · exact h q hq

end StepT3


namespace StepT2

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

end OMA.FL


namespace OMA.FL
open Finset

def T3_oddPattern (l d m v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
    ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))

def T3_finiteCheck (q : ℕ) : Prop :=
  let l := 2 * q - 3
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → (R A).card = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (R (insert n A)).card) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (R A).card = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

end OMA.FL


namespace OMA.FL
open Finset

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as

private theorem mem_pairSums {xs : List ℕ} {t : ℕ} :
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

private theorem testBit_pack {l : List ℕ} {t : ℕ} : (pack l).testBit t ↔ t ∈ l := by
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

theorem T3_fast_card_eq (cap : ℕ) (A : Finset ℕ) (hA : ∀ s ∈ A, s < cap) (hcap : ∀ s ∈ R A, s < cap) :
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

theorem T3_fast_card_eq_of_bound {cap b : ℕ} {A : Finset ℕ}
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

end OMA.FL


namespace OMA.FL
open Finset

def T3_finiteFast (q : ℕ) : Prop :=
  let l := 2 * q - 3
  let cap := 4 * l + 1
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ T3_fast_card cap (insert n A)) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

theorem T3_finite_of_fast {q : ℕ} (hq : 3 ≤ q) (h : T3_finiteFast q) : T3_finiteCheck q := by
  unfold T3_finiteFast at h
  unfold T3_finiteCheck
  dsimp only at h ⊢
  intro w₁ hw₁ w₂ hw₂ U hU hcard hz
  let l := 2*q-3
  let d := w₂-w₁
  let m := d.gcd l
  let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
  let A := T3_oddPattern l d m v U
  have ht := h w₁ hw₁ w₂ hw₂ U hU hcard hz
  have hml : m ∣ l := Nat.gcd_dvd_right ..
  have hlo : 0 < l := by dsimp [l]; omega
  have hu : U ⊆ range m := (mem_powersetCard.mp hU).1.trans (erase_subset ..)
  have hb : ∀ x ∈ A, x ≤ l := by
    intro x hx
    simp only [A,T3_oddPattern,mem_insert,mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hui,hii⟩ := mem_product.mp hi
      have hul := mem_range.mp (hu hui)
      have hil := mem_range.mp hii
      have hb := Nat.mul_le_mul_right m (show i+1 ≤ l/m by omega)
      rw [Nat.div_mul_cancel hml, Nat.succ_mul] at hb
      dsimp
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (Nat.mod_lt _ hlo).le
  have heq : T3_fast_card (4 * l + 1) A = (R A).card :=
    T3_fast_card_eq_of_bound hb (by omega)
  change ((l-1 ∈ A → l-3 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        ∀ n ∈ Ico (l+3) (2*l), 3*q-4 ≤ T3_fast_card (4*l+1) (insert n A)) ∧
       (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        l-5 ∈ A ∧ l-4 ∉ A)) at ht
  rw [heq] at ht
  refine ⟨?_,ht.2⟩
  intro h1 h3 hR n hn
  have htn := ht.1 h1 h3 hR n hn
  have hb' : ∀ x ∈ insert n A, x ≤ 2*l := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_Ico.mp hn).2.le
    · have := hb x hx
      omega
  rwa [T3_fast_card_eq_of_bound hb' (by omega)] at htn

end OMA.FL

open OMA.S_arxiv_2402_01471 OMA.FL Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem solution_ : FLR2H2R1H2R1.H2 := by
  change ∀ q ∈ Icc 10 11, T3_finiteCheck q
  have h : ∀ q ∈ Icc 10 11, T3_finiteFast q := by
    unfold T3_finiteFast
    decide +kernel
  intro q hq
  apply T3_finite_of_fast (q := q)
  · have := (mem_Icc.mp hq).1
    omega
  · exact h q hq

end StepT2

namespace StepT1

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

end OMA.FL


namespace OMA.FL
open Finset

def T3_oddPattern (l d m v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  insert l (((U.product (range (l / m))).image (fun p ↦ p.1 + p.2 * m)) ∪
    ((range ((l / m + 1) / 2)).image (fun i ↦ (v + i * d) % l)))

def T3_finiteCheck (q : ℕ) : Prop :=
  let l := 2 * q - 3
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → (R A).card = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ (R (insert n A)).card) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → (R A).card = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

end OMA.FL


namespace OMA.FL
open Finset

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as

private theorem mem_pairSums {xs : List ℕ} {t : ℕ} :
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

private theorem testBit_pack {l : List ℕ} {t : ℕ} : (pack l).testBit t ↔ t ∈ l := by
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

theorem T3_fast_card_eq (cap : ℕ) (A : Finset ℕ) (hA : ∀ s ∈ A, s < cap) (hcap : ∀ s ∈ R A, s < cap) :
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

theorem T3_fast_card_eq_of_bound {cap b : ℕ} {A : Finset ℕ}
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

end OMA.FL


namespace OMA.FL
open Finset

def T3_finiteFast (q : ℕ) : Prop :=
  let l := 2 * q - 3
  let cap := 4 * l + 1
  ∀ w₁ ∈ Ico 1 l, ∀ w₂ ∈ Ico (w₁ + 1) l,
    let d := w₂ - w₁
    let m := d.gcd l
    let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
    ∀ U ∈ ((range m).erase (v % m)).powersetCard ((m - 1) / 2),
      let A := T3_oddPattern l d m v U
      A.card = q → 0 ∈ A →
      ((l - 1 ∈ A → l - 3 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        ∀ n ∈ Ico (l + 3) (2 * l), 3 * q - 4 ≤ T3_fast_card cap (insert n A)) ∧
       (l - 3 ∈ A → l - 2 ∈ A → l - 1 ∉ A → T3_fast_card cap A = 3 * q - 7 →
        l - 5 ∈ A ∧ l - 4 ∉ A))

theorem T3_finite_of_fast {q : ℕ} (hq : 3 ≤ q) (h : T3_finiteFast q) : T3_finiteCheck q := by
  unfold T3_finiteFast at h
  unfold T3_finiteCheck
  dsimp only at h ⊢
  intro w₁ hw₁ w₂ hw₂ U hU hcard hz
  let l := 2*q-3
  let d := w₂-w₁
  let m := d.gcd l
  let v := if w₂ % 2 = 0 then w₂ / 2 else (w₂ + l) / 2
  let A := T3_oddPattern l d m v U
  have ht := h w₁ hw₁ w₂ hw₂ U hU hcard hz
  have hml : m ∣ l := Nat.gcd_dvd_right ..
  have hlo : 0 < l := by dsimp [l]; omega
  have hu : U ⊆ range m := (mem_powersetCard.mp hU).1.trans (erase_subset ..)
  have hb : ∀ x ∈ A, x ≤ l := by
    intro x hx
    simp only [A,T3_oddPattern,mem_insert,mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hui,hii⟩ := mem_product.mp hi
      have hul := mem_range.mp (hu hui)
      have hil := mem_range.mp hii
      have hb := Nat.mul_le_mul_right m (show i+1 ≤ l/m by omega)
      rw [Nat.div_mul_cancel hml, Nat.succ_mul] at hb
      dsimp
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (Nat.mod_lt _ hlo).le
  have heq : T3_fast_card (4 * l + 1) A = (R A).card :=
    T3_fast_card_eq_of_bound hb (by omega)
  change ((l-1 ∈ A → l-3 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        ∀ n ∈ Ico (l+3) (2*l), 3*q-4 ≤ T3_fast_card (4*l+1) (insert n A)) ∧
       (l-3 ∈ A → l-2 ∈ A → l-1 ∉ A → T3_fast_card (4*l+1) A = 3*q-7 →
        l-5 ∈ A ∧ l-4 ∉ A)) at ht
  rw [heq] at ht
  refine ⟨?_,ht.2⟩
  intro h1 h3 hR n hn
  have htn := ht.1 h1 h3 hR n hn
  have hb' : ∀ x ∈ insert n A, x ≤ 2*l := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_Ico.mp hn).2.le
    · have := hb x hx
      omega
  rwa [T3_fast_card_eq_of_bound hb' (by omega)] at htn

end OMA.FL

open OMA.S_arxiv_2402_01471 OMA.FL Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem solution_ : FLR2H2R1H2R1.H1 := by
  change ∀ q ∈ Icc 7 9, T3_finiteCheck q
  have h : ∀ q ∈ Icc 7 9, T3_finiteFast q := by
    unfold T3_finiteFast
    decide +kernel
  intro q hq
  apply T3_finite_of_fast (q := q)
  · have := (mem_Icc.mp hq).1
    omega
  · exact h q hq

end StepT1

namespace StepS1

namespace OMA.FL
open OMA.S_arxiv_2402_01471 Finset

/-- The restricted sumset (the site's definition). -/
abbrev R (A : Finset ℕ) : Finset ℕ := restrictedSumset A

theorem mem_R {A : Finset ℕ} {s : ℕ} : s ∈ R A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [R, restrictedSumset, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

end OMA.FL


namespace OMA.FL
open Finset

private def pairSums : List ℕ → List ℕ
  | [] => []
  | a :: as => ((as.filter (· != a)).map (a + ·)) ++ pairSums as

private theorem mem_pairSums {xs : List ℕ} {t : ℕ} :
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

private theorem testBit_pack {l : List ℕ} {t : ℕ} : (pack l).testBit t ↔ t ∈ l := by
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

theorem T3_fast_card_eq (cap : ℕ) (A : Finset ℕ) (hA : ∀ s ∈ A, s < cap) (hcap : ∀ s ∈ R A, s < cap) :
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

theorem T3_fast_card_eq_of_bound {cap b : ℕ} {A : Finset ℕ}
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

end OMA.FL

open OMA.S_arxiv_2402_01471 OMA.FL Finset

private def SmallCheck (k : ℕ) : Prop :=
  ∀ l ∈ ({2 * k - 4, 2 * k - 3} : Finset ℕ),
      ∀ B ∈ (Finset.Ico 1 l).powersetCard (k - 2),
      let C := insert l (insert 0 B)
      3 * k - 7 ≤ T3_fast_card (4 * k + 1) C ∨
        C = {0, 1, 4, 5, 6, 9, 10} ∨ C = {0, 2, 3, 5, 7, 8, 10}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small3 : SmallCheck 3 := by
  unfold SmallCheck
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small4 : SmallCheck 4 := by
  unfold SmallCheck
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small5 : SmallCheck 5 := by
  unfold SmallCheck
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small6 : SmallCheck 6 := by
  unfold SmallCheck
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem small7 : SmallCheck 7 := by
  unfold SmallCheck
  decide +kernel

theorem solution_ : FLR2H2R1.H1 := by
  intro A l hcard hsmall h₀ hl hbound hcrit'
  have hcrit : l = 2 * A.card - 4 ∨ l = 2 * A.card - 3 := by omega
  let I := (A.erase l).erase 0
  have hl0 : l ≠ 0 := by omega
  have h0' : 0 ∈ A.erase l := Finset.mem_erase.mpr ⟨Ne.symm hl0, h₀⟩
  have hIcard : I.card = A.card - 2 := by
    dsimp [I]
    rw [Finset.card_erase_of_mem h0', Finset.card_erase_of_mem hl]
    omega
  have hI : I ⊆ Finset.Ico 1 l := by
    intro i hi
    obtain ⟨hi0, hi'⟩ := Finset.mem_erase.mp hi
    obtain ⟨hil, hiA⟩ := Finset.mem_erase.mp hi'
    exact Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_ne (hbound i hiA) hil⟩
  have hrebuild : insert l (insert 0 I) = A := by
    dsimp [I]
    rw [Finset.insert_erase h0', Finset.insert_erase hl]
  have table : SmallCheck A.card := by
    have hc : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by omega
    rcases hc with h | h | h | h | h <;> rw [h]
    · exact small3
    · exact small4
    · exact small5
    · exact small6
    · exact small7
  have h := table l (by simpa using hcrit) I (Finset.mem_powersetCard.mpr ⟨hI, hIcard⟩)
  dsimp only at h
  rw [hrebuild, T3_fast_card_eq_of_bound hbound (by omega)] at h
  exact h

end StepS1


theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R2.H2 :=
  ⟨StepS1.solution_, FLR2H2R1H2R1.main StepT1.solution_ StepT2.solution_ StepT3.solution_⟩
