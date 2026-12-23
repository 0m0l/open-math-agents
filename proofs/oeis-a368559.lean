import OMAStatements.S_oeis_a368559
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a368559.R1.

/-! Reduce the permutation question to recurrence of absolute differences
whose digits are all equal. Positivity and injectivity are unconditional.
For a fixed positive m, arbitrarily late eligible rounds force m to occur:
otherwise these rounds select distinct smaller positive integers forever.
Conversely, a permutation hits arbitrarily large repdigits of each digit.

The first two digits have a common approach via runs of consecutive
pandigital integers and the jump across a decimal carry. For digits 3–9
we allow any positive length of the repeated digit in the difference.
Credit: @cellwithdeath. -/
namespace OMA.R_oeis_a368559_R1
open OMA.S_oeis_a368559

private theorem le_pack (ds : List ℕ) (t : ℕ) : t ≤ ds.foldr (fun d n => d + 10 * n) t := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons]; omega

private theorem digits_pack (ds : List ℕ) (t : ℕ) (ht : 0 < t)
    (hds : ∀ d ∈ ds, d < 10) : Nat.digits 10 (ds.foldr (fun d n => d + 10 * n) t) = ds ++ Nat.digits 10 t := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hpos := le_pack ds t
    rw [List.foldr_cons, Nat.digits_add 10 (by decide) d (ds.foldr (fun d n => d + 10 * n) t) (hds d (by simp)) (Or.inr (by omega))]
    rw [ih (fun e he => hds e (by simp [he]))]; rfl

private theorem le_listMax {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem accepts_complete (l : List ℕ) {k : ℕ} (h : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) k) : (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k := by
  intro d hd
  exact List.mem_toFinset.mpr (h d (Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd)))

theorem next_legal (l : List ℕ) : 0 < next l ∧ next l ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l (next l) := by
  let t := l.foldr max 0 + 1
  let w := (List.range 10).foldr (fun d n => d + 10 * n) t
  have hw : l.foldr max 0 < w := by have := le_pack (List.range 10) t; dsimp [t,w] at *; omega
  have hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) w := by
    intro d hd
    change d ∈ Nat.digits 10 ((List.range 10).foldr (fun d n => d + 10 * n) t)
    rw [digits_pack _ _ (by dsimp [t]; omega) (fun _ h => List.mem_range.mp h)]
    exact List.mem_append_left _ (List.mem_range.mpr hd)
  exact Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k})
    ⟨w, by omega, fun hl => (Nat.not_lt_of_ge (le_listMax hl)) hw, accepts_complete l hc⟩

theorem next_le_candidate {l : List ℕ} {m : ℕ} (hp : 0 < m) (hu : m ∉ l)
    (ha : (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l m) : next l ≤ m :=
  Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) l k}) ⟨hp, hu, ha⟩

theorem terms_nodup (j : ℕ) : (terms j).Nodup := by
  induction j with
  | zero => decide
  | succ j ih => exact List.nodup_cons.mpr ⟨(next_legal _).2.1, ih⟩

theorem terms_len (j : ℕ) : (terms j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

theorem small_while_missing {m : ℕ} (hm : 2 < m) (hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) m)
    (j : ℕ) (hu : m ∉ terms j) : ∀ x ∈ terms j, x < m := by
  induction j with
  | zero => intro x hx; simp [terms] at hx; omega
  | succ j ih =>
    change m ∉ next (terms j) :: terms j at hu
    have ht : m ∉ terms j := fun h => hu (List.mem_cons_of_mem _ h)
    intro x hx
    change x ∈ next (terms j) :: terms j at hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      have hle := next_le_candidate (by omega : 0 < m) ht (accepts_complete _ hc)
      have hne : next (terms j) ≠ m := fun e => hu (e ▸ List.mem_cons_self)
      omega
    · exact ih ht x h

theorem complete_in_prefix {m : ℕ} (hm : 2 < m) (hc : (fun (k : ℕ) => ∀ d < 10, d ∈ Nat.digits 10 k) m) : m ∈ terms (m - 2) := by
  by_contra hu
  have hs : (terms (m - 2)).toFinset ⊆ (Finset.range m).erase 0 := by
    intro x hx
    have hmem := List.mem_toFinset.mp hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (small_while_missing hm hc _ hu x hmem)⟩
    suffices h : ∀ j, ∀ y ∈ terms j, 0 < y by have := h _ _ hmem; omega
    intro j; induction j with
    | zero => intro y hy; simp [terms] at hy; omega
    | succ j ih => intro y hy; rcases List.mem_cons.mp hy with e | h
                   · exact e ▸ (next_legal _).1
                   · exact ih y h
  have hh := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup (terms_nodup _), terms_len,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < m)), Finset.card_range] at hh
  omega

theorem term_mono {i j : ℕ} (h : i ≤ j) : ∀ {x : ℕ}, x ∈ terms i → x ∈ terms j := by
  induction h with
  | refl => exact id
  | step h ih => exact fun hx => List.mem_cons_of_mem _ (ih hx)

theorem next_injective : Function.Injective (fun j => next (terms j)) := by
  have no_repeat {i j : ℕ} (h : i < j) : next (terms i) ≠ next (terms j) := by
    intro e
    have hi : next (terms i) ∈ terms (i + 1) := List.mem_cons_self
    exact (next_legal _).2.1 (e ▸ term_mono h hi)
  intro i j e
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (no_repeat hij e)
  · rfl
  · exact False.elim (no_repeat hji e.symm)

theorem next_eventually_large (m : ℕ) : ∃ J, ∀ j, J ≤ j → m ≤ next (terms j) := by
  induction m with
  | zero => exact ⟨0, fun j _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨J,hJ⟩ := ih
    by_cases hit : ∃ i, next (terms i) = m
    · obtain ⟨i,hi⟩ := hit
      refine ⟨max J (i+1), fun j hj => ?_⟩
      have hj' : J ≤ j := le_trans (le_max_left _ _) hj
      have hij : i + 1 ≤ j := le_trans (le_max_right _ _) hj
      have hne : next (terms j) ≠ m := fun e => (by omega : j ≠ i) (next_injective (e.trans hi.symm))
      have := hJ j hj'; omega
    · refine ⟨J,fun j hj => ?_⟩
      have hne : next (terms j) ≠ m := fun e => hit ⟨_,e⟩
      have := hJ j hj; omega

theorem a_later (j : ℕ) : a (j + 3) = next (terms j) := by
  simp [a, show j + 3 - 2 = j + 1 by omega, terms]

theorem index_of_mem {m j : ℕ} (hm : m ∈ terms j) : ∃ i, 1 ≤ i ∧ a i = m := by
  induction j with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  | succ j ih =>
    rcases List.mem_cons.mp hm with e | h
    · exact ⟨j+3, by omega, (a_later j).trans e.symm⟩
    · exact ih h

theorem respond_cofinally {m : ℕ} (hm : 0 < m)
    (he : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ (fun (l : List ℕ) (k : ℕ) => (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆ (Nat.digits 10 k).toFinset) (terms j) m) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨N,hN⟩ := next_eventually_large (m+1)
  obtain ⟨j,hj,ha⟩ := he N
  apply index_of_mem (j := j)
  by_contra h
  have := next_le_candidate hm h ha
  have := hN j hj
  omega

theorem prefix_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have pref (j : ℕ) : next (terms j) ≠ 1 ∧ next (terms j) ≠ 2 := by
    constructor <;> intro e
    · exact (next_legal _).2.1 (e ▸ term_mono (Nat.zero_le j) (by decide : 1 ∈ terms 0))
    · exact (next_legal _).2.1 (e ▸ term_mono (Nat.zero_le j) (by decide : 2 ∈ terms 0))
  intro x hx y hy e
  change 1 ≤ x at hx; change 1 ≤ y at hy
  have one : a 1 = 1 := rfl
  have two : a 2 = 2 := rfl
  rcases x with _ | _ | _ | i <;> rcases y with _ | _ | _ | j <;>
    simp_all only [a_later] <;> first | omega | exact (next_injective e) ▸ rfl

theorem covered_by_digit {m d : ℕ} (hm : 0 < m) (hd : d ∈ Nat.digits 10 m)
    (hr : (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d)) : ∃ i, 1 ≤ i ∧ a i = m := by
  apply respond_cofinally hm
  intro N
  obtain ⟨j, hj, he⟩ := hr N
  refine ⟨j, hj, fun e h => ?_⟩
  exact List.mem_toFinset.mpr ((he e (List.mem_toFinset.mp h)).symm ▸ hd)

private theorem large_repdigit (d : ℕ) (hd : 0 < d) (hb : d < 10) (T : ℕ) :
    ∃ m, T < m ∧ ∀ e ∈ Nat.digits 10 m, e = d := by
  induction T with
  | zero => exact ⟨d, hd, by simp [Nat.digits_of_lt 10 d (by omega) hb]⟩
  | succ T ih =>
    obtain ⟨m,hm,he⟩ := ih
    refine ⟨d + 10*m, by omega, ?_⟩
    rw [Nat.digits_add 10 (by decide) d m hb (Or.inl (by omega))]
    intro e h
    exact (List.mem_cons.mp h).elim id (he e)

private theorem pos_has_digit {m : ℕ} (hm : 0 < m) :
    ∃ d, 0 < d ∧ d < 10 ∧ d ∈ Nat.digits 10 m := by
  by_contra! h
  have hz : ∀ e ∈ Nat.digits 10 m, e = 0 := by
    intro e he
    have hb := Nat.digits_lt_base (by decide : 1 < 10) he
    by_contra hne
    exact h e (by omega) hb he
  have aux (l : List ℕ) (H : ∀ e ∈ l, e = 0) : Nat.ofDigits 10 l = 0 := by
    induction l with
    | nil => rfl
    | cons z zs ih => rw [Nat.ofDigits_cons, H z (by simp), ih (fun e he => H e (by simp [he]))]
  have := aux _ hz
  rw [Nat.ofDigits_digits] at this
  omega

theorem permutation_iff_digit_returns :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ d : ℕ, 0 < d → d < 10 → (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d) := by
  constructor
  · rintro ⟨_, _, onto⟩ d hd hb N
    obtain ⟨m, hm, he⟩ := large_repdigit d hd hb ((terms N).foldr max 0 + 2)
    have hu : m ∉ terms N := fun h => (by omega : ¬m ≤ (terms N).foldr max 0) (le_listMax h)
    obtain ⟨i, hi, hai⟩ := onto (show m ∈ {x : ℕ | 1 ≤ x} by change 1 ≤ m; omega)
    change 1 ≤ i at hi
    rcases i with _ | _ | _ | j
    · omega
    · change 1 = m at hai; omega
    · change 2 = m at hai; omega
    rw [a_later] at hai
    have hN : N ≤ j := by
      by_contra! hj
      have hmem : next (terms j) ∈ terms (j+1) := List.mem_cons_self
      exact hu (hai ▸ term_mono hj hmem)
    refine ⟨j, hN, fun e he' => ?_⟩
    have hh := (next_legal (terms j)).2.2 (List.mem_toFinset.mpr he')
    rw [hai] at hh
    exact he _ (List.mem_toFinset.mp hh)
  · intro h
    refine ⟨?_, prefix_injective, ?_⟩
    · intro i hi
      change 1 ≤ i at hi; change 1 ≤ a i
      rcases i with _ | _ | _ | j
      · omega
      · decide
      · decide
      · rw [a_later]; exact (next_legal _).1
    · intro m hm
      change 1 ≤ m at hm
      obtain ⟨d, hd, hb, he⟩ := pos_has_digit hm
      exact covered_by_digit hm he (h d hd hb)

/-- The two digits accessible at the end of consecutive decimal runs. -/
def H1 : Prop := (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = 1) ∧ (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = 2)

/-- Arbitrarily late single-digit-type differences for the other seven digits. -/
def H2 : Prop := ∀ d : ℕ, 3 ≤ d → d < 10 → (∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∀ e ∈ Nat.digits 10 ((terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)), e = d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368559.main := by
  intro h₁ h₂
  apply permutation_iff_digit_returns.mpr
  intro d hd hb
  by_cases h : d = 1
  · exact h ▸ h₁.1
  by_cases h' : d = 2
  · exact h' ▸ h₁.2
  exact h₂ d (by omega) hb

end OMA.R_oeis_a368559_R1

-- Adapted from proofs/oeis-a368559.R1.H1.lean.
namespace Child0

/-!
# Single-digit jumps in the greedy decimal permutation problem

Credit: @Cameron-Lyons. This uses the pandigital lemmas in @cellwithdeath's
reduction and the decimal carry idea of @perturbedmuffin (desk note #1006767).
Uses: #1006767

Here we get both jumps from just one block with prefix 2345678901. All
values in the block are pandigital, and must appear in increasing order.
If no triple of consecutive values is output without interruption, the
disjoint triples cost more nonpandigital integers than are available.
After such a triple the next choices are forced up to the end of the
block. The first integer with prefix 2345678902 lacks digit 1, so the
next jump is exactly 2.

This proves H1. Digits 3 through 9 are the separate step H2.
-/

namespace DigitSteps
open Finset OMA.S_oeis_a368559 OMA.R_oeis_a368559_R1

def full (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
def miss (k d : ℕ) := (range (10^k)).filter fun n => d ∉ Nat.digits 10 n
def exceptions (k : ℕ) := (range 10).biUnion (miss k)

/-- Split a positive integer into its last digit and the remaining prefix.
Handle zero separately since its list of digits is empty. -/
theorem count_miss {d : ℕ} (hd : d < 10) (k : ℕ) :
    (miss k d).card + 1 ≤ 2 * 9^k := by
  induction k with
  | zero =>
    have h := card_filter_le (range 1) (fun n => d ∉ Nat.digits 10 n)
    simpa [miss] using h
  | succ k ih =>
    let F := fun n : ℕ => (n/10,n%10)
    have hc : ((miss (k+1) d).erase 0).card ≤
        (miss k d ×ˢ (range 10).erase d).card := by
      apply card_le_card_of_injOn F
      · intro n hn
        obtain ⟨h0,hn⟩ := mem_erase.mp hn
        obtain ⟨ha,hb⟩ := mem_filter.mp hn
        rw [mem_range, pow_succ] at ha
        rw [Nat.digits_eq_cons_digits_div (by decide) h0,List.mem_cons,not_or] at hb
        change (n/10,n%10) ∈ miss k d ×ˢ (range 10).erase d
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hb.2⟩,
          mem_erase.mpr ⟨Ne.symm hb.1,mem_range.mpr (by omega)⟩⟩
      · intro x _ y _ h
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
        omega
    rw [card_product,card_erase_of_mem (mem_range.mpr hd),card_range] at hc
    have hz : 0 ∈ miss (k+1) d := by simp [miss]
    rw [card_erase_of_mem hz] at hc
    rw [pow_succ]
    omega

theorem count_all (k : ℕ) : (exceptions k).card ≤ 20 * 9^k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range 10, 2 * 9^k := sum_le_sum (fun i hi => by
      have h := count_miss (mem_range.mp hi) k
      omega)
    _ = _ := by simp; ring

theorem mem_exceptions {k m : ℕ} (h : m < 10^k) (hf : ¬ full m) :
    m ∈ exceptions k := by
  unfold full at hf
  push Not at hf
  obtain ⟨d,hd,hm⟩ := hf
  exact mem_biUnion.mpr ⟨d,mem_range.mpr hd,mem_filter.mpr ⟨mem_range.mpr h,hm⟩⟩

theorem room (k : ℕ) (hk : 250 ≤ k) :
    3 * (20 * 9^(k+10) + 1) ≤ 10^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_add]; decide
  | succ n _ ih =>
    rw [show n.succ+10 = (n+10)+1 by omega, pow_succ, pow_succ 10 n]
    omega

def start (k : ℕ) := 10^k * 2345678901

theorem block {n k : ℕ} (h : start k ≤ n) (h' : n < start k + 10^k) : full n := by
  let r := n-start k
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr
    (show r < 10^k by unfold r; omega)
  have he := Nat.digits_append_zeroes_append_digits (k := k - (Nat.digits 10 r).length)
    (n := r) (by decide : 1 < 10) (by decide : 0 < 2345678901)
  rw [Nat.add_sub_of_le hlen,show r+10^k * 2345678901 = n by
    change n-start k + start k = n
    omega] at he
  intro d hd
  rw [← he]
  exact List.mem_append_right _ (by interval_cases d <;> decide)

theorem carry (k : ℕ) (hk : 0 < k) :
    1 ∉ Nat.digits 10 (start k+10^k) ∧ full (start k+10^k+1) := by
  have he : start k+10^k = 10^k*2345678902 := by unfold start; ring
  rw [he]
  constructor
  · rw [Nat.digits_base_pow_mul (by decide) (by decide)]
    simp
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show 10^(i+1)*2345678902+1 = 1 + 10*(10^i*2345678902) by ring]
    intro d hd
    rw [Nat.digits_add _ (by decide) _ _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) (by decide)]
    by_cases h : d = 1
    · simp [h]
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      interval_cases d <;> first | decide | contradiction

noncomputable def hit (j : ℕ) := next (terms j)
noncomputable def gap (j : ℕ) :=
  (terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)

theorem visit {m : ℕ} (hm : 2 < m) (hf : full m) : ∃ j, hit j = m := by
  suffices ∀ i, m ∈ terms i → ∃ j, hit j = m from this _ (complete_in_prefix hm hf)
  intro i
  induction i with
  | zero => simp [terms]; omega
  | succ j ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨j,h.symm⟩
    · exact ih h

/-- When a pandigital value appears, every value seen so far is at most that value. -/
theorem record {j m : ℕ} (hm : 2 < m) (hf : full m) (hj : hit j = m) :
    ∀ v ∈ terms (j+1), v ≤ m := by
  have hn : m ∉ terms j := hj ▸ (show hit j ∉ terms j from (next_legal _).2.1)
  intro v hv
  rcases List.mem_cons.mp hv with he | he
  · exact (he.trans hj).le
  · exact (small_while_missing hm hf j hn v he).le

theorem interrupted {j m : ℕ} (hm : 2 < m) (hf : full m) (hf' : full (m+1))
    (hj : hit j = m) (h : hit (j+1) ≠ m+1) :
    hit (j+1) < m+1 ∧ ¬ full (hit (j+1)) := by
  have hn : m+1 ∉ terms (j+1) := fun he => Nat.not_succ_le_self _ (record hm hf hj _ he)
  have hlt := lt_of_le_of_ne
    (show hit (j+1) ≤ m+1 from next_le_candidate (by omega) hn (accepts_complete _ hf')) h
  refine ⟨hlt,fun ho => ?_⟩
  have hm' : m ∈ terms (j+1) := List.mem_cons.mpr (Or.inl hj.symm)
  have hmiss : hit (j+1) ∉ terms (j+1) := (next_legal _).2.1
  have hlarge : 2 < hit (j+1) := by
    have hpos : 0 < hit (j+1) := (next_legal _).1
    by_contra! he
    apply hmiss
    apply term_mono (Nat.zero_le _)
    simp [terms]
    omega
  exact Nat.not_le_of_lt (small_while_missing hlarge ho _ hmiss m hm') (by omega)

theorem gap_calc {j x y : ℕ} (hx : hit j = x) (hy : hit (j+1) = y) :
    gap (j+2) = y-x+(x-y) := by
  change hit (j+1)-hit j+(hit j-hit (j+1)) = _
  rw [hx,hy]

theorem eligible_one {j m : ℕ} (hg : gap j = 1) (hm : 0 < m)
    (h1 : 1 ∈ Nat.digits 10 m) (hn : m ∉ terms j) : hit j ≤ m := by
  apply next_le_candidate hm hn
  change (Nat.digits 10 (gap j)).toFinset ⊆ _
  rw [hg,show Nat.digits 10 1 = [1] by decide]
  simpa using h1

theorem has_one {j : ℕ} (hg : gap j = 1) : 1 ∈ Nat.digits 10 (hit j) := by
  have h : (Nat.digits 10 (gap j)).toFinset ⊆ (Nat.digits 10 (hit j)).toFinset :=
    (next_legal _).2.2
  rw [hg,show Nat.digits 10 1 = [1] by decide] at h
  simpa using h

/-- Two successive choices for difference 1 are strictly increasing. -/
theorem increase {j : ℕ} (hg : gap j = 1) (hg' : gap (j+1) = 1) :
    hit j < hit (j+1) := by
  have hn : hit (j+1) ∉ terms (j+1) := (next_legal _).2.1
  apply lt_of_le_of_ne (eligible_one hg (next_legal _).1 (has_one hg')
    (fun h => hn (List.mem_cons_of_mem _ h)))
  exact fun h => hn (List.mem_cons.mpr (Or.inl h.symm))

def Active (N m : ℕ) : Prop :=
  ∃ j, N ≤ j ∧ hit j = m ∧ gap j = 1 ∧ gap (j+1) = 1

theorem advance {N m : ℕ} (hm : 2 < m) (hf : full m) (hf' : full (m+1))
    (ha : Active N m) : Active N (m+1) := by
  obtain ⟨j,hN,hj,hg,hg'⟩ := ha
  have hn : m+1 ∉ terms (j+1) := fun he => Nat.not_succ_le_self _ (record hm hf hj _ he)
  have hle := eligible_one hg' (by omega) (hf' 1 (by decide)) hn
  have hnext : hit (j+1) = m+1 := by have := increase hg hg'; omega
  exact ⟨j+1,by omega,hnext,hg',by rw [gap_calc hj hnext]; omega⟩

theorem run_to {N b m : ℕ} (hb : 2 < b) (hm : b ≤ m)
    (hf : ∀ t, b ≤ t → t ≤ m → full t) (ha : Active N b) : Active N m := by
  induction m, hm using Nat.le_induction with
  | base => exact ha
  | succ m h ih =>
    exact advance (by omega) (hf _ h (by omega)) (hf _ (by omega) le_rfl)
      (ih (fun t ht ht' => hf t ht (by omega)))

theorem jump {N m : ℕ} (hm : 2 < m) (hf : full m)
    (hs : 1 ∉ Nat.digits 10 (m+1)) (hf' : full (m+2)) (ha : Active N m) :
    ∃ j, N ≤ j ∧ gap j = 2 := by
  obtain ⟨j,hN,hj,hg,hg'⟩ := ha
  have hn : m+2 ∉ terms (j+1) := by
    intro h
    have := record hm hf hj _ h
    omega
  have hle := eligible_one hg' (by omega) (hf' 1 (by decide)) hn
  have hne : hit (j+1) ≠ m+1 := fun h => hs (h ▸ has_one hg')
  have hnext : hit (j+1) = m+2 := by have := increase hg hg'; omega
  exact ⟨j+2,by omega,by rw [gap_calc hj hnext]; omega⟩

/-- If a triple is broken up, the intervening value misses a digit. The value
immediately before it identifies the triple, so different breaks cost different exceptions. -/
theorem before_break {N m : ℕ} (hm : 2 < m) (hf : full m) (hf₁ : full (m+1))
    (hf₂ : full (m+2)) (hl : ∀ j, hit j = m → N ≤ j) (ha : ¬ Active N (m+2)) :
    ∃ j, (hit j = m ∨ hit j = m+1) ∧ hit (j+1) < m+2 ∧ ¬ full (hit (j+1)) := by
  obtain ⟨j,hj⟩ := visit hm hf
  by_cases h₁ : hit (j+1) = m+1
  · have h₂ : hit (j+2) ≠ m+2 := by
      intro h₂
      have hN := hl j hj
      exact ha ⟨j+2,by omega,h₂,by rw [gap_calc hj h₁]; omega,
        by rw [gap_calc h₁ h₂]; omega⟩
    exact ⟨j+1,Or.inr h₁,interrupted (by omega) hf₁ hf₂ h₁ h₂⟩
  · obtain ⟨hlt,hf'⟩ := interrupted hm hf hf₁ hj h₁
    exact ⟨j,Or.inl hj,by omega,hf'⟩

theorem seed (N k : ℕ) (hk : 250 ≤ k) (hl : ∀ j < N, hit j < start k) :
    ∃ m, start k ≤ m ∧ m < start k+10^k ∧ Active N m := by
  let M := 20*9^(k+10)+1
  have hM : 3*M ≤ 10^k := room k hk
  have hb : 2 < start k := by unfold start; omega
  have hu : start k+10^k ≤ 10^(k+10) := by
    unfold start
    rw [pow_add]
    omega
  by_contra h
  have cost (i : ℕ) (hi : i ∈ range M) :
      ∃ j, (hit j = start k+3*i ∨ hit j = start k+3*i+1) ∧
        hit (j+1) ∈ exceptions (k+10) := by
    have hi' := mem_range.mp hi
    have ha : ¬ Active N (start k+3*i+2) :=
      fun hm => h ⟨_,by omega,by omega,hm⟩
    obtain ⟨j,hj,hu',hf⟩ := before_break (by omega)
      (block (k := k) (by omega) (by omega))
      (block (k := k) (by omega) (by omega))
      (block (k := k) (by omega) (by omega))
      (fun j he => le_of_not_gt fun hlt => by have := hl j hlt; omega) ha
    exact ⟨j,hj,mem_exceptions (by omega) hf⟩
  choose! g hg using cost
  have hm : (range M).card ≤ (exceptions (k+10)).card := by
    apply card_le_card_of_injOn (fun i => hit (g i+1)) (fun i hi => (hg i hi).2)
    intro i hi j hj he
    have heq : g i = g j := Nat.succ.inj (next_injective he)
    have h₁ := (hg i hi).1
    have h₂ := (hg j hj).1
    rw [heq] at h₁
    omega
  rw [card_range] at hm
  exact (Nat.not_succ_le_self _) (hm.trans (count_all _))

theorem both_gaps (N : ℕ) :
    (∃ j, N ≤ j ∧ gap j = 1) ∧ ∃ j, N ≤ j ∧ gap j = 2 := by
  let k := 250 + (range N).sup hit
  have hk : 250 ≤ k := by unfold k; omega
  have hpow : k < 10^k := Nat.lt_pow_self (by decide)
  have hl (j : ℕ) (hj : j < N) : hit j < start k := by
    have hl : hit j ≤ (range N).sup hit := le_sup (f := hit) (mem_range.mpr hj)
    have hle : hit j ≤ k := hl.trans (Nat.le_add_left _ _)
    unfold start
    omega
  obtain ⟨m,hlo,hhi,ha⟩ := seed N k hk hl
  have hm : 2 < m := by unfold start at hlo; omega
  let e := start k + 10^k - 1
  have he : e+1 = start k + 10^k := by unfold e; omega
  have hme : m ≤ e := by omega
  have ht := run_to hm hme (fun t ht ht' => block (k := k) (by omega) (by omega)) ha
  obtain ⟨hs,hf⟩ := carry k (by omega)
  rw [← he] at hs hf
  refine ⟨?_,jump (by omega) (block (k := k) (by omega) (by omega)) hs hf ht⟩
  obtain ⟨j,hj,_,hg,_⟩ := ht
  exact ⟨j,hj,hg⟩

end DigitSteps

open DigitSteps

theorem result : OMA.R_oeis_a368559_R1.H1 := by
  constructor
  · intro N
    obtain ⟨j,hj,hg⟩ := (both_gaps N).1
    refine ⟨j,hj,?_⟩
    change ∀ e ∈ Nat.digits 10 (gap j), e = 1
    rw [hg,show Nat.digits 10 1 = [1] by decide]
    simp
  · intro N
    obtain ⟨j,hj,hg⟩ := (both_gaps N).2
    refine ⟨j,hj,?_⟩
    change ∀ e ∈ Nat.digits 10 (gap j), e = 2
    rw [hg,show Nat.digits 10 2 = [2] by decide]
    simp

end Child0

-- Adapted from proofs/oeis-a368559.R1.H2.lean.
namespace Child1

/-!
# Arbitrarily late exact gaps in the greedy digit sequence A368559

Credit: @Cameron-Lyons. This extends my H1 argument using the carry
observation of @perturbedmuffin (desk note #1006767) and the record
lemmas and permutation reduction of @cellwithdeath.
Uses: #1006767

Call a number high if it contains a 1, and low otherwise. A pure low
contains every other digit. The two lists act like two ordered streams,
but each can depart from that picture. We count those departures.

* On a clean run of successive high numbers, a finite descent on the
  last two decimal positions limits interruptions to 175 low outputs.
* A lock propagates across consecutive high integers. Summing the cost
  of failing to lock over 128-digit blocks bounds the total exceptional
  count below 10^n by a constant times 8^n.
* Near 2 * 10^(m+10), the two streams are far enough apart that mixed
  differences start with 1. This gives a local counting law. The factor
  17/648 includes a correction when a gap of 2 prevents the next gap
  of 9, as in the potential consecutive high values 199, 201, 210.
* Reading low ranks in base 9 lets us force a second digit c in the
  mixed differences. A counting argument gives arbitrarily late carries
  with a prefix missing precisely 1 and c. Low outputs missing 1, 2
  and 9 together are sparse enough to exclude from the chosen interval.
* In such an interval the remaining computation has only two types of
  high request. Verifying the least eligible offset at every step gives
  all seven exact gaps. The finite tables are checked by the kernel.

The final assertions are `arbitrarily_late`, `Burst.replay`, and
`last_seven`. Together they prove a stronger form of H2.
-/

namespace DigitReturn

open Finset OMA.S_oeis_a368559 OMA.R_oeis_a368559_R1
open scoped Classical

/-! ## A finite descent for interruptions -/

/-- A bounded Boolean check, unfolded by the kernel only on closed inputs. -/
def testAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => testAll p n && p n

lemma testAll_imp {p : ℕ → Bool} {n : ℕ} (h : testAll p n = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [testAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.2
    exact ih h.1 i hl

namespace Delay

/-- The two low decimal positions contain a one. -/
def bit (x : ℕ) : Bool := x % 10 == 1 || x / 10 % 10 == 1

/-- Gap to the next number with no ones, modulo 100. -/
def jump (x : ℕ) : ℕ := if x % 10 = 0 then 2 else if x = 9 then 11 else 1

/-- In the state (v,d,q), v is the current low value modulo 100 and d
is its distance from the next high value, modulo 100. q indicates that
one high value intervenes before the next low value. Each row stores the
ranks for fixed v, as bytes with index 2d + q. A row is checked against
its successor independently of how the table was computed. -/
def row : ℕ → ℕ
  | 0 => 0xb6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5a5a5a5a5a5a5a5a5a5a025a5a5a5a005a5a0b0b6565656565656565656502655252520052520b0b4949494949494949494902494040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b131313131313131313130213090909000909090909090909090909090909020914140200020102000200020002000200020002000200880088000b0b7f7f7f7f7f7f7f7f7f7f027f7676760076760b
  | 2 => 0x7575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635959595959595959595901005959595959590a596464646464646464646401005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b121212121212121212120100080808080808080808080808080808080808010013130100010001000100010001000100010001000100878787870a877e7e7e7e7e7e7e7e7e7e0100757575
  | 3 => 0x7474747409746b6b6b6b6b6b6b6b6b01006262626262626209625858585858585858580100585858585858580958636363636363636363010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a1111111111111111110100070707070707070707070707070707070707010012120100010001000100010001000100010001000100868686868609867d7d7d7d7d7d7d7d7d0100747474
  | 4 => 0x737373737308736a6a6a6a6a6a6a6a0100616161616161616108615757575757575757010057575757575757570857626262626262626201004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b22222222222222220100191919191919191908191010101010101010010006060606060606060606060606060606060601001111010001000100010001000100010001000100010085858585858508857c7c7c7c7c7c7c7c0100737373
  | 5 => 0x7272727272720772696969696969690100606060606060606060076056565656565656010056565656565656565607566161616161616101004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180f0f0f0f0f0f0f01000505050505050505050505050505050505050100101001000100010001000100010001000100010001008484848484848407847b7b7b7b7b7b7b0100727272
  | 6 => 0x71717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f555555555555010055555555555555555555065560606060606001004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b323232323232010029292929292929292929062920202020202001001717171717171717171706170e0e0e0e0e0e010004040404040404040404040404040404040401000f0f0100010001000100010001000100010001000100838383838383838306837a7a7a7a7a7a0100717171
  | 7 => 0x70707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e545454545401000e5454545454545454545405545f5f5f5f5f01000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d010003030303030303030303030303030303030301000e0e01000100010001000100010001000100010001008282828282828282820582797979797901000e7070
  | 8 => 0x6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5353535301000d0d5353535353535353535304535e5e5e5e01000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904393030303001000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150c0c0c0c010003020202020202020202020202020202020201000d0d01000100010001000100010001000100010001008181818181818181818104817878787801000d0d6f
  | 9 => 0x6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5252520100520c0c5252525252525252525203525d5d5d01005d0c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140b0b0b01000202010101010101010101010101010101010100010c0c009b009b009b009b009b009b009200010089000c8080808080808080808003807777770100770c0c
  | 20 => 0xb7f7f7f7f7f7f7f7f7f7f027f7676760076760b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5151510051510b0b5151515151515151515102515c5c5c005c5c0b0b4949494949494949494902494040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200ad00ad000b0b9a9a9a9a9a9a9a9a9a9a029a9191910088880b
  | 22 => 0x8787870a877e7e7e7e7e7e7e7e7e7e01007575757575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005050505050500a505050505050505050505001005b5b5b5b5b5b0a5b4848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b12121212121212121212010009090100010001000100010001000100010001000100acacacac0aac999999999999999999990100909087
  | 23 => 0x8686868609867d7d7d7d7d7d7d7d7d01007474747474747409746b6b6b6b6b6b6b6b6b010062626262626262096259595959595959595901004f4f4f4f4f4f4f094f4f4f4f4f4f4f4f4f4f01005a5a5a5a5a5a5a095a47474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a111111111111111111010008080100010001000100010001000100010001000100ababababab09ab98989898989898989801008f8f86
  | 24 => 0x858585858508857c7c7c7c7c7c7c7c0100737373737373737308736a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004e4e4e4e4e4e4e4e084e4e4e4e4e4e4e4e4e010059595959595959590859464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b22222222222222220100191919191919191908191010101010101010010007070100010001000100010001000100010001000100aaaaaaaaaaaa08aa979797979797979701008e8e85
  | 25 => 0x84848484848407847b7b7b7b7b7b7b0100727272727272727272077269696969696969010060606060606060606007605757575757575701004d4d4d4d4d4d4d4d4d074d4d4d4d4d4d4d4d010058585858585858585807584545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180f0f0f0f0f0f0f010006060100010001000100010001000100010001000100a9a9a9a9a9a9a907a99696969696969601008d8d84
  | 26 => 0x8383838383838306837a7a7a7a7a7a010071717171717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004c4c4c4c4c4c4c4c4c4c064c4c4c4c4c4c4c010057575757575757575757065744444444444401003b3b3b3b3b3b3b3b3b3b063b323232323232010029292929292929292929062920202020202001001717171717171717171706170e0e0e0e0e0e010005050100010001000100010001000100010001000100a8a8a8a8a8a8a8a806a895959595959501008c8c83
  | 27 => 0x82828282828282820582797979797901000e707070707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4b4b4b4b4b4b4b4b4b4b054b4b4b4b4b4b01000e565656565656565656560556434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d010004040100010001000100010001000100010001000100a7a7a7a7a7a7a7a7a705a7949494949401008b8b82
  | 28 => 0x81818181818181818104817878787801000d0d6f6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4a4a4a4a4a4a4a4a4a4a044a4a4a4a4a01000d0d5555555555555555555504554242424201000d0d3939393939393939393904393030303001000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150c0c0c0c010003030100010001000100010001000100010001000100a6a6a6a6a6a6a6a6a6a604a69393939301008a8a81
  | 29 => 0x8080808080808080808003807777770100770c0c6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4949494949494949494903494949490100490c0c5454545454545454545403544141410100410c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000ca5a5a5a5a5a5a5a5a5a503a5929292010089890c
  | 30 => 0xb7f7f7f7f7f7f7f7f7f7f027f7676760076760b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4848484848484848484802484848480048480b0b5353535353535353535302534040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200a400a4000b0ba4a4a4a4a4a4a4a4a4a402a49191910088880b
  | 32 => 0x8787870a877e7e7e7e7e7e7e7e7e7e01007575757575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514747474747474747474701004747474747470a475252525252525252525201003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b12121212121212121212010009090100010001000100010001000100010001000100a3a3a3a30aa3a3a3a3a3a3a3a3a3a3a30100909087
  | 33 => 0x8686868609867d7d7d7d7d7d7d7d7d01007474747474747409746b6b6b6b6b6b6b6b6b01006262626262626209625959595959595959590100505050505050500950464646464646464646010046464646464646094651515151515151515101003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a111111111111111111010008080100010001000100010001000100010001000100a2a2a2a2a209a2a2a2a2a2a2a2a2a2a201008f8f86
  | 34 => 0x858585858508857c7c7c7c7c7c7c7c0100737373737373737308736a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f4545454545454545010045454545454545450845505050505050505001003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b22222222222222220100191919191919191908191010101010101010010007070100010001000100010001000100010001000100a1a1a1a1a1a108a1a1a1a1a1a1a1a1a101008e8e85
  | 35 => 0x84848484848407847b7b7b7b7b7b7b0100727272727272727272077269696969696969010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e44444444444444010044444444444444444407444f4f4f4f4f4f4f01003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180f0f0f0f0f0f0f010006060100010001000100010001000100010001000100a0a0a0a0a0a0a007a0a0a0a0a0a0a0a001008d8d84
  | 36 => 0x8383838383838306837a7a7a7a7a7a010071717171717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d43434343434301004343434343434343434306434e4e4e4e4e4e01003b3b3b3b3b3b3b3b3b3b063b323232323232010029292929292929292929062920202020202001001717171717171717171706170e0e0e0e0e0e0100050501000100010001000100010001000100010001009f9f9f9f9f9f9f9f069f9f9f9f9f9f9f01008c8c83
  | 37 => 0x82828282828282820582797979797901000e707070707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c424242424201000e4242424242424242424205424d4d4d4d4d01000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d0100040401000100010001000100010001000100010001009e9e9e9e9e9e9e9e9e059e9e9e9e9e9e01008b8b82
  | 38 => 0x81818181818181818104817878787801000d0d6f6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4141414101000d0d4141414141414141414104414c4c4c4c01000d0d3939393939393939393904393030303001000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150c0c0c0c0100030301000100010001000100010001000100010001009d9d9d9d9d9d9d9d9d9d049d9d9d9d9d01008a8a81
  | 39 => 0x8080808080808080808003807777770100770c0c6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4040400100400c0c4040404040404040404003404b4b4b01004b0c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000c9c9c9c9c9c9c9c9c9c9c039c9c9c9c010089890c
  | 40 => 0xb7f7f7f7f7f7f7f7f7f7f027f7676760076760b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902493f3f3f003f3f0b0b3f3f3f3f3f3f3f3f3f3f023f4a4a4a004a4a0b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200900090000b0b9b9b9b9b9b9b9b9b9b9b029b9b9b9b0088880b
  | 42 => 0x8787870a877e7e7e7e7e7e7e7e7e7e01007575757575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003e3e3e3e3e3e0a3e3e3e3e3e3e3e3e3e3e3e01004949494949490a493636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b121212121212121212120100090901000100010001000100010001000100010001008f8f8f8f0a8f9a9a9a9a9a9a9a9a9a9a01009a9a87
  | 43 => 0x8686868609867d7d7d7d7d7d7d7d7d01007474747474747409746b6b6b6b6b6b6b6b6b0100626262626262620962595959595959595959010050505050505050095047474747474747474701003d3d3d3d3d3d3d093d3d3d3d3d3d3d3d3d3d010048484848484848094835353535353535353501002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a1111111111111111110100080801000100010001000100010001000100010001008e8e8e8e8e098e9999999999999999990100999986
  | 44 => 0x858585858508857c7c7c7c7c7c7c7c0100737373737373737308736a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003c3c3c3c3c3c3c3c083c3c3c3c3c3c3c3c3c010047474747474747470847343434343434343401002b2b2b2b2b2b2b2b082b222222222222222201001919191919191919081910101010101010100100070701000100010001000100010001000100010001008d8d8d8d8d8d088d98989898989898980100989885
  | 45 => 0x84848484848407847b7b7b7b7b7b7b0100727272727272727272077269696969696969010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003b3b3b3b3b3b3b3b3b073b3b3b3b3b3b3b3b010046464646464646464607463333333333333301002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180f0f0f0f0f0f0f0100060601000100010001000100010001000100010001008c8c8c8c8c8c8c078c979797979797970100979784
  | 46 => 0x8383838383838306837a7a7a7a7a7a010071717171717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003a3a3a3a3a3a3a3a3a3a063a3a3a3a3a3a3a0100454545454545454545450645323232323232010029292929292929292929062920202020202001001717171717171717171706170e0e0e0e0e0e0100050501000100010001000100010001000100010001008b8b8b8b8b8b8b8b068b9696969696960100969683
  | 47 => 0x82828282828282820582797979797901000e707070707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e393939393939393939390539393939393901000e444444444444444444440544313131313101000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d0100040401000100010001000100010001000100010001008a8a8a8a8a8a8a8a8a058a95959595950100959582
  | 48 => 0x81818181818181818104817878787801000d0d6f6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3838383838383838383804383838383801000d0d4343434343434343434304433030303001000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150c0c0c0c010003030100010001000100010001000100010001000100898989898989898989890489949494940100949481
  | 49 => 0x8080808080808080808003807777770100770c0c6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3737373737373737373703373737370100370c0c4242424242424242424203422f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000c888888888888888888880388939393010093930c
  | 50 => 0xb7f7f7f7f7f7f7f7f7f7f027f7676760076760b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902494040400040400b0b3636363636363636363602363636360036360b0b4141414141414141414102412e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200910091000b0b8787878787878787878702879292920092920b
  | 52 => 0x9191910a917e7e7e7e7e7e7e7e7e7e01007575757575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3535353535353535353501003535353535350a354040404040404040404001002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b12121212121212121212010009090100010001000100010001000100010001000100909090900a90868686868686868686860100919191
  | 53 => 0x9090909009907d7d7d7d7d7d7d7d7d01007474747474747409746b6b6b6b6b6b6b6b6b0100626262626262620962595959595959595959010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e34343434343434343401003434343434343409343f3f3f3f3f3f3f3f3f01002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a1111111111111111110100080801000100010001000100010001000100010001008f8f8f8f8f098f8585858585858585850100909090
  | 54 => 0x8f8f8f8f8f088f7c7c7c7c7c7c7c7c0100737373737373737308736a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d33333333333333330100333333333333333308333e3e3e3e3e3e3e3e01002b2b2b2b2b2b2b2b082b222222222222222201001919191919191919081910101010101010100100070701000100010001000100010001000100010001008e8e8e8e8e8e088e848484848484848401008f8f8f
  | 55 => 0x8e8e8e8e8e8e078e7b7b7b7b7b7b7b0100727272727272727272077269696969696969010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c32323232323232010032323232323232323207323d3d3d3d3d3d3d01002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180f0f0f0f0f0f0f0100060601000100010001000100010001000100010001008d8d8d8d8d8d8d078d8383838383838301008e8e8e
  | 56 => 0x8d8d8d8d8d8d8d068d7a7a7a7a7a7a010071717171717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b31313131313101003131313131313131313106313c3c3c3c3c3c010029292929292929292929062920202020202001001717171717171717171706170e0e0e0e0e0e0100050501000100010001000100010001000100010001008c8c8c8c8c8c8c8c068c82828282828201008d8d8d
  | 57 => 0x8c8c8c8c8c8c8c8c058c797979797901000e707070707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a303030303001000e3030303030303030303005303b3b3b3b3b01000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d0100040401000100010001000100010001000100010001008b8b8b8b8b8b8b8b8b058b81818181810100818c8c
  | 58 => 0x8b8b8b8b8b8b8b8b8b048b7878787801000d0d6f6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904392f2f2f2f01000d0d2f2f2f2f2f2f2f2f2f2f042f3a3a3a3a01000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150c0c0c0c0100030301000100010001000100010001000100010001008a8a8a8a8a8a8a8a8a8a048a80808080010080808b
  | 59 => 0x8a8a8a8a8a8a8a8a8a8a038a7777770100770c0c6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382e2e2e01002e0c0c2e2e2e2e2e2e2e2e2e2e032e3939390100390c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000c8989898989898989898903897f7f7f01007f7f0c
  | 60 => 0xb8989898989898989898902897676760076760b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902494040400040400b0b3737373737373737373702372d2d2d002d2d0b0b2d2d2d2d2d2d2d2d2d2d022d3838380038380b0b2525252525252525252502251c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200910091000b0b8888888888888888888802887e7e7e007e7e0b
  | 62 => 0x7d7d7d0a7d8888888888888888888801007575757575750a756c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002c2c2c2c2c2c0a2c2c2c2c2c2c2c2c2c2c2c01003737373737370a372424242424242424242401001b1b1b1b1b1b0a1b12121212121212121212010009090100010001000100010001000100010001000100909090900a908787878787878787878701007d7d7d
  | 63 => 0x7c7c7c7c097c87878787878787878701007474747474747409746b6b6b6b6b6b6b6b6b0100626262626262620962595959595959595959010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002b2b2b2b2b2b2b092b2b2b2b2b2b2b2b2b2b010036363636363636093623232323232323232301001a1a1a1a1a1a1a091a1111111111111111110100080801000100010001000100010001000100010001008f8f8f8f8f098f86868686868686868601007c7c7c
  | 64 => 0x7b7b7b7b7b087b86868686868686860100737373737373737308736a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002a2a2a2a2a2a2a2a082a2a2a2a2a2a2a2a2a010035353535353535350835222222222222222201001919191919191919081910101010101010100100070701000100010001000100010001000100010001008e8e8e8e8e8e088e858585858585858501007b7b7b
  | 65 => 0x7a7a7a7a7a7a077a858585858585850100727272727272727272077269696969696969010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002929292929292929290729292929292929290100343434343434343434073421212121212121010018181818181818181807180f0f0f0f0f0f0f0100060601000100010001000100010001000100010001008d8d8d8d8d8d8d078d8484848484848401007a7a7a
  | 66 => 0x797979797979790679848484848484010071717171717171717171067168686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b3232323232320100282828282828282828280628282828282828010033333333333333333333063320202020202001001717171717171717171706170e0e0e0e0e0e0100050501000100010001000100010001000100010001008c8c8c8c8c8c8c8c068c8383838383830100797979
  | 67 => 0x78787878787878780578838383838301000e707070707070707070700570676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e272727272727272727270527272727272701000e3232323232323232323205321f1f1f1f1f01000e1616161616161616161605160d0d0d0d0d0100040401000100010001000100010001000100010001008b8b8b8b8b8b8b8b8b058b82828282820100787878
  | 68 => 0x77777777777777777704778282828201000d0d6f6f6f6f6f6f6f6f6f6f046f6666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904393030303001000d0d2626262626262626262604262626262601000d0d3131313131313131313104311e1e1e1e01000d0d1515151515151515151504150c0c0c0c0100030301000100010001000100010001000100010001008a8a8a8a8a8a8a8a8a8a048a818181810100777777
  | 69 => 0x7676767676767676767603768181810100810c0c6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382f2f2f01002f0c0c2525252525252525252503252525250100250c0c3030303030303030303003301d1d1d01001d0c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000c898989898989898989890389808080010076760c
  | 70 => 0xb7575757575757575757502758080800080800b0b6d6d6d6d6d6d6d6d6d6d026d6464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902494040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2424242424242424242402242424240024240b0b2f2f2f2f2f2f2f2f2f2f022f1c1c1c001c1c0b0b1313131313131313131302130a0a0200020102000200020002000200020002000200910091000b0b8888888888888888888802887f7f7f0075750b
  | 72 => 0x7474740a747474747474747474747401007f7f7f7f7f7f0a7f6c6c6c6c6c6c6c6c6c6c01006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2323232323232323232301002323232323230a232e2e2e2e2e2e2e2e2e2e01001b1b1b1b1b1b0a1b12121212121212121212010009090100010001000100010001000100010001000100909090900a908787878787878787878701007e7e74
  | 73 => 0x73737373097373737373737373737301007e7e7e7e7e7e7e097e6b6b6b6b6b6b6b6b6b0100626262626262620962595959595959595959010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c22222222222222222201002222222222222209222d2d2d2d2d2d2d2d2d01001a1a1a1a1a1a1a091a1111111111111111110100080801000100010001000100010001000100010001008f8f8f8f8f098f86868686868686868601007d7d73
  | 74 => 0x72727272720872727272727272727201007d7d7d7d7d7d7d7d087d6a6a6a6a6a6a6a6a010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b21212121212121210100212121212121212108212c2c2c2c2c2c2c2c01001919191919191919081910101010101010100100070701000100010001000100010001000100010001008e8e8e8e8e8e088e858585858585858501007c7c72
  | 75 => 0x71717171717107717171717171717101007c7c7c7c7c7c7c7c7c077c69696969696969010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a20202020202020010020202020202020202007202b2b2b2b2b2b2b010018181818181818181807180f0f0f0f0f0f0f0100060601000100010001000100010001000100010001008d8d8d8d8d8d8d078d8484848484848401007b7b71
  | 76 => 0x70707070707070067070707070707001007b7b7b7b7b7b7b7b7b7b067b68686868686801005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b32323232323201002929292929292929292906291f1f1f1f1f1f01001f1f1f1f1f1f1f1f1f1f061f2a2a2a2a2a2a01001717171717171717171706170e0e0e0e0e0e0100050501000100010001000100010001000100010001008c8c8c8c8c8c8c8c068c83838383838301007a7a70
  | 77 => 0x6f6f6f6f6f6f6f6f056f6f6f6f6f6f01000e7a7a7a7a7a7a7a7a7a7a057a676767676701000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281e1e1e1e1e01000e1e1e1e1e1e1e1e1e1e1e051e292929292901000e1616161616161616161605160d0d0d0d0d0100040401000100010001000100010001000100010001008b8b8b8b8b8b8b8b8b058b8282828282010079796f
  | 78 => 0x6e6e6e6e6e6e6e6e6e046e6e6e6e6e01000d0d7979797979797979797904796666666601000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904393030303001000d0d2727272727272727272704271d1d1d1d01000d0d1d1d1d1d1d1d1d1d1d1d041d2828282801000d0d1515151515151515151504150c0c0c0c0100030301000100010001000100010001000100010001008a8a8a8a8a8a8a8a8a8a048a81818181010078786e
  | 79 => 0x6d6d6d6d6d6d6d6d6d6d036d6d6d6d01006d0c0c7878787878787878787803786565650100650c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261c1c1c01001c0c0c1c1c1c1c1c1c1c1c1c1c031c2727270100270c0c1414141414141414141403140b0b0b0100020201000100010001000100010001000100010001000c898989898989898989890389808080010077770c
  | 80 => 0xb6c6c6c6c6c6c6c6c6c6c026c6c6c6c006c6c0b0b7777777777777777777702776464640064640b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902494040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251b1b1b001b1b0b0b1b1b1b1b1b1b1b1b1b1b021b2626260026260b0b1313131313131313131302130a0a0200020102000200020002000200020002000200880088000b0b8888888888888888888802887f7f7f0076760b
  | 82 => 0x7575750a756b6b6b6b6b6b6b6b6b6b01006b6b6b6b6b6b0a6b7676767676767676767601006363636363630a635a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001a1a1a1a1a1a0a1a1a1a1a1a1a1a1a1a1a1a01002525252525250a2512121212121212121212010009090100010001000100010001000100010001000100878787870a878787878787878787878701007e7e75
  | 83 => 0x7474747409746a6a6a6a6a6a6a6a6a01006a6a6a6a6a6a6a096a7575757575757575750100626262626262620962595959595959595959010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c232323232323232323010019191919191919091919191919191919191901002424242424242409241111111111111111110100080801000100010001000100010001000100010001008686868686098686868686868686868601007d7d74
  | 84 => 0x7373737373087369696969696969690100696969696969696908697474747474747474010061616161616161610861585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b2222222222222222010018181818181818180818181818181818181801002323232323232323082310101010101010100100070701000100010001000100010001000100010001008585858585850885858585858585858501007c7c73
  | 85 => 0x7272727272720772686868686868680100686868686868686868076873737373737373010060606060606060606007605757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a212121212121210100171717171717171717071717171717171717010022222222222222222207220f0f0f0f0f0f0f0100060601000100010001000100010001000100010001008484848484848407848484848484848401007b7b72
  | 86 => 0x717171717171710671676767676767010067676767676767676767066772727272727201005f5f5f5f5f5f5f5f5f5f065f56565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b3232323232320100292929292929292929290629202020202020010016161616161616161616061616161616161601002121212121212121212106210e0e0e0e0e0e0100050501000100010001000100010001000100010001008383838383838383068383838383838301007a7a71
  | 87 => 0x70707070707070700570666666666601000e666666666666666666660566717171717101000e5e5e5e5e5e5e5e5e5e5e055e555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281f1f1f1f1f01000e151515151515151515150515151515151501000e2020202020202020202005200d0d0d0d0d010004040100010001000100010001000100010001000100828282828282828282058282828282820100797970
  | 88 => 0x6f6f6f6f6f6f6f6f6f046f6565656501000d0d6565656565656565656504657070707001000d0d5d5d5d5d5d5d5d5d5d5d045d5454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904393030303001000d0d2727272727272727272704271e1e1e1e01000d0d1414141414141414141404141414141401000d0d1f1f1f1f1f1f1f1f1f1f041f0c0c0c0c01000303010001000100010001000100010001000100010081818181818181818181048181818181010078786f
  | 89 => 0x6e6e6e6e6e6e6e6e6e6e036e6464640100640c0c6464646464646464646403646f6f6f01006f0c0c5c5c5c5c5c5c5c5c5c5c035c5353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1313131313131313131303131313130100130c0c1e1e1e1e1e1e1e1e1e1e031e0b0b0b0100020201000100010001000100010001000100010001000c808080808080808080800380808080010077770c
  | 90 => 0xb6d6d6d6d6d6d6d6d6d6d026d6363630063630b0b6363636363636363636302636e6e6e006e6e0b0b5b5b5b5b5b5b5b5b5b5b025b5252520052520b0b4949494949494949494902494040400040400b0b3737373737373737373702372e2e2e002e2e0b0b2525252525252525252502251c1c1c001c1c0b0b1212121212121212121202121212120012120b0b1d1d1d1d1d1d1d1d1d1d021d0a0a0200020102000200020002000200020002000200880088000b0b7f7f7f7f7f7f7f7f7f7f027f7f7f7f0076760b
  | 92 => 0x7575750a756c6c6c6c6c6c6c6c6c6c01006262626262620a626262626262626262626201006d6d6d6d6d6d0a6d5a5a5a5a5a5a5a5a5a5a01005151515151510a514848484848484848484801003f3f3f3f3f3f0a3f3636363636363636363601002d2d2d2d2d2d0a2d2424242424242424242401001b1b1b1b1b1b0a1b1111111111111111111101001111111111110a111c1c1c1c1c1c1c1c1c1c010009090100010001000100010001000100010001000100878787870a877e7e7e7e7e7e7e7e7e7e01007e7e75
  | 93 => 0x7474747409746b6b6b6b6b6b6b6b6b010061616161616161096161616161616161616101006c6c6c6c6c6c6c096c595959595959595959010050505050505050095047474747474747474701003e3e3e3e3e3e3e093e35353535353535353501002c2c2c2c2c2c2c092c23232323232323232301001a1a1a1a1a1a1a091a10101010101010101001001010101010101009101b1b1b1b1b1b1b1b1b010008080100010001000100010001000100010001000100868686868609867d7d7d7d7d7d7d7d7d01007d7d74
  | 94 => 0x737373737308736a6a6a6a6a6a6a6a010060606060606060600860606060606060606001006b6b6b6b6b6b6b6b086b585858585858585801004f4f4f4f4f4f4f4f084f464646464646464601003d3d3d3d3d3d3d3d083d343434343434343401002b2b2b2b2b2b2b2b082b22222222222222220100191919191919191908190f0f0f0f0f0f0f0f01000f0f0f0f0f0f0f0f080f1a1a1a1a1a1a1a1a01000707010001000100010001000100010001000100010085858585858508857c7c7c7c7c7c7c7c01007c7c73
  | 95 => 0x72727272727207726969696969696901005f5f5f5f5f5f5f5f5f075f5f5f5f5f5f5f5f01006a6a6a6a6a6a6a6a6a076a5757575757575701004e4e4e4e4e4e4e4e4e074e4545454545454501003c3c3c3c3c3c3c3c3c073c3333333333333301002a2a2a2a2a2a2a2a2a072a21212121212121010018181818181818181807180e0e0e0e0e0e0e01000e0e0e0e0e0e0e0e0e070e191919191919190100060601000100010001000100010001000100010001008484848484848407847b7b7b7b7b7b7b01007b7b72
  | 96 => 0x71717171717171067168686868686801005e5e5e5e5e5e5e5e5e5e065e5e5e5e5e5e5e010069696969696969696969066956565656565601004d4d4d4d4d4d4d4d4d4d064d44444444444401003b3b3b3b3b3b3b3b3b3b063b323232323232010029292929292929292929062920202020202001001717171717171717171706170d0d0d0d0d0d01000d0d0d0d0d0d0d0d0d0d060d181818181818010005050100010001000100010001000100010001000100838383838383838306837a7a7a7a7a7a01007a7a71
  | 97 => 0x70707070707070700570676767676701000e5d5d5d5d5d5d5d5d5d5d055d5d5d5d5d5d01000e686868686868686868680568555555555501000e4c4c4c4c4c4c4c4c4c4c054c434343434301000e3a3a3a3a3a3a3a3a3a3a053a313131313101000e2828282828282828282805281f1f1f1f1f01000e1616161616161616161605160c0c0c0c0c01000c0c0c0c0c0c0c0c0c0c0c050c1717171717010004040100010001000100010001000100010001000100828282828282828282058279797979790100797970
  | 98 => 0x6f6f6f6f6f6f6f6f6f046f6666666601000d0d5c5c5c5c5c5c5c5c5c5c045c5c5c5c5c01000d0d6767676767676767676704675454545401000d0d4b4b4b4b4b4b4b4b4b4b044b4242424201000d0d3939393939393939393904393030303001000d0d2727272727272727272704271e1e1e1e01000d0d1515151515151515151504150b0b0b0b01000b0b0b0b0b0b0b0b0b0b0b0b040b1616161601000303010001000100010001000100010001000100010081818181818181818181048178787878010078786f
  | 99 => 0x6e6e6e6e6e6e6e6e6e6e036e6565650100650c0c5b5b5b5b5b5b5b5b5b5b035b5b5b5b01005b0c0c6666666666666666666603665353530100530c0c4a4a4a4a4a4a4a4a4a4a034a4141410100410c0c3838383838383838383803382f2f2f01002f0c0c2626262626262626262603261d1d1d01001d0c0c1414141414141414141403140a0a0a01000a0a0a0a0a0a0a0a0a0a0a0a0a030a1515150100020201000100010001000100010001000100010001000c808080808080808080800380777777010077770c
  | _ => 0

def score (r d : ℕ) (q : Bool) : ℕ := (r >>> (16*d + if q then 8 else 0)) % 256

def nextD (g d : ℕ) (q : Bool) : ℕ := (d + (if q then 101 else 100) - g) % 100

def nextBit (g e : ℕ) (q : Bool) : Bool := if q then bit (e+99) else g != 2

def checkCell (r s g d : ℕ) (q : Bool) : Bool :=
  let e := nextD g d q
  let m := score r d q
  decide (m < 174) && ((q && bit d) ||
    (decide (score s e (nextBit g e q) < m) &&
      (!q || e != 0 || decide (score s e true < m))))

def checkRow (v : ℕ) : Bool :=
  let g := jump v
  let r := row v
  let s := row ((v+g)%100)
  bit v || testAll (fun d => checkCell r s g d false && checkCell r s g d true) 100

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem certificate : testAll checkRow 100 = true := by decide +kernel

end Delay

namespace Delay

def rank (v d : ℕ) (q : Bool) := score (row (v%100)) (d%100) q

lemma bit_mod (v : ℕ) : bit (v%100) = bit v := by
  have h : v % 100 / 10 % 10 = v / 10 % 10 := by omega
  simp only [bit, h, show v % 100 % 10 = v % 10 by omega]

lemma rank_data {v d : ℕ} {q : Bool} (hv : bit v = false) :
    checkCell (row (v%100)) (row ((v%100+jump (v%100))%100))
      (jump (v%100)) (d%100) q = true := by
  have t := testAll_imp certificate (v%100) (by omega)
  simp only [checkRow, bit_mod, hv, Bool.false_or] at t
  have h := testAll_imp t (d%100) (by omega)
  rw [Bool.and_eq_true] at h
  cases q
  · exact h.1
  · exact h.2

lemma rank_lt {v : ℕ} (hv : bit v = false) (d : ℕ) (q : Bool) :
    rank v d q < 174 := by
  have h := rank_data (d := d) (q := q) hv
  unfold checkCell at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma fall {v d w e : ℕ} {q p : Bool}
    (hv : bit v = false)
    (hw : w % 100 = (v%100 + jump (v%100)) % 100)
    (he : e % 100 = nextD (jump (v%100)) (d%100) q)
    (hq : q = true → bit d = false)
    (hp : p = nextBit (jump (v%100)) (e%100) q ∨ (q = true ∧ e%100 = 0 ∧ p = true)) :
    rank w e p < rank v d q := by
  have h := rank_data (d := d) (q := q) hv
  have h0 : (q && bit (d%100)) = false := by
    rw [bit_mod]
    cases h : q
    · rfl
    · simp [hq h]
  simp only [checkCell, Bool.and_eq_true, h0, Bool.false_or, ← he,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  unfold rank
  rw [hw]
  rcases hp with rfl | ⟨hq', hz, rfl⟩
  · exact h.2.1
  · exact (h.2.2.resolve_left (by simp [hq', hz]))

end Delay

/-! ## Decimal changes and the two-digit state -/

abbrev has (n d : ℕ) : Prop := d ∈ Nat.digits 10 n
abbrev high (n : ℕ) : Prop := has n 1
def full (n : ℕ) : Prop := ∀ d < 10, has n d
def rich (n : ℕ) : Prop := ∀ d < 10, d ≠ 1 → has n d

lemma full.high {n : ℕ} (h : full n) : high n := h 1 (by decide)

lemma full.rich {n : ℕ} (h : full n) : rich n := fun d hd _ => h d hd

lemma has_eq {n d : ℕ} (hn : n ≠ 0) :
    has n d ↔ n % 10 = d ∨ has (n / 10) d := by
  unfold has
  rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.mem_cons, eq_comm]

lemma has_ne_zero {n d : ℕ} (hd : d ≠ 0) :
    has n d ↔ n % 10 = d ∨ has (n / 10) d := by
  by_cases hn : n = 0
  · subst n
    simp [has, Ne.symm hd]
  exact has_eq hn

lemma high_eq (n : ℕ) : high n ↔ n % 10 = 1 ∨ high (n/10) := has_ne_zero (by decide)

lemma high100 (n : ℕ) : high n ↔ Delay.bit n = true ∨ high (n/100) := by
  rw [high_eq n, high_eq (n/10), Nat.div_div_eq_div_mul]
  simp only [Delay.bit, Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma low_bit {n : ℕ} (hn : ¬high n) : Delay.bit n = false :=
  Bool.eq_false_iff.mpr fun hb => hn ((high100 n).mpr (.inl hb))

lemma high_of_unit {n : ℕ} (h : n % 10 = 1) : high n := (high_eq n).mpr (.inl h)

lemma low_two : ¬ high 2 := by decide +kernel

lemma high_one : high 1 := by decide +kernel

lemma low_of_bit {n : ℕ} (h : ¬ high n) (h' : Delay.bit (n-1) = false)
    (hz : n%100 ≠ 0) : ¬ high (n-1) := by
  rw [high100, h', show (n-1)/100 = n/100 by omega]
  exact fun t => h ((high100 n).mpr (.inr (t.resolve_left (by decide))))

structure LowStep (v w : ℕ) : Prop where
  lt : v < w
  left : ¬ high v
  right : ¬ high w
  skip : ∀ z, v < z → z < w → high z

namespace LowStep

variable {v w : ℕ} (h : LowStep v w)
include h

lemma digit : w % 10 = (if v%10 = 0 then 2 else (v+1)%10) := by
  have hl := h.left
  have hr := h.right
  have hv := h.lt
  rw [high_eq] at hl hr
  by_cases hk : v%10 = 9
  · have hw : w%10 = 0 := by
      by_contra hh
      have hg := h.skip (w/10*10) (by omega) (by omega)
      rw [high_eq, show w/10*10/10 = w/10 by omega] at hg
      exact hg.elim (by omega) (fun hp => hr (.inr hp))
    rw [hw]
    split <;> omega
  let k := if v%10 = 0 then v+2 else v+1
  have hh : k ≤ w := by unfold k; split <;> omega
  have he : k = w := by
    by_contra hn
    have hg := h.skip k (by unfold k; split <;> omega) (by omega)
    rw [high_eq, show k/10 = v/10 by unfold k; split <;> omega] at hg
    exact hg.elim (by unfold k; split <;> omega) (fun hp => hl (.inr hp))
  rw [← he]
  unfold k
  split <;> omega

lemma carry (hv : v % 10 = 9) : LowStep (v / 10) (w / 10) := by
  have hlt := h.lt
  refine ⟨by omega, fun x => h.left ((high_eq _).mpr (.inr x)),
    fun x => h.right ((high_eq _).mpr (.inr x)), ?_⟩
  intro z hz hz'
  have hg := h.skip (z*10) (by omega) (by omega)
  rw [high_eq, show z*10/10 = z by omega] at hg
  exact hg.resolve_left (by omega)

lemma step :
    w % 100 = (v%100 + Delay.jump (v%100)) % 100 ∧
    (high (w-v) ↔ Delay.jump (v%100) ≠ 2) := by
  have hv := h.lt
  have hw := h.digit
  by_cases hc : v%10 = 9
  · have ha := (h.carry hc).digit
    have hh : high (w-v) := high_of_unit (by split at hw <;> omega)
    unfold Delay.jump
    split at ha <;> split at hw <;> split_ifs <;> first | omega | exact ⟨by omega, iff_of_true hh (by decide)⟩
  have hm : w/10 = v/10 := by
    by_contra ht
    have hl : ¬ high (v/10) := fun x => h.left ((high_eq v).mpr (.inr x))
    have hs := h.skip (v/10*10 + 9) (by omega) (by omega)
    rw [high_eq, show (v/10*10+9)/10 = v/10 by omega] at hs
    exact hl (hs.resolve_left (by omega))
  have hz : v%100 ≠ 9 := by omega
  simp only [Delay.jump, if_neg hz]
  split at hw <;> split_ifs
  · rw [show w-v = 2 by omega]
    exact ⟨by omega, iff_of_false low_two (by decide)⟩
  · omega
  · omega
  · rw [show w-v = 1 by omega]
    exact ⟨by omega, iff_of_true high_one (by decide)⟩

lemma at_least_one : high (w-v) ∨ w % 10 = 2 := by
  have a := h.step.2
  have b := h.digit
  unfold Delay.jump at a
  split_ifs at a b <;> first | omega | exact Or.inl (a.mpr (by decide))

end LowStep

lemma LowStep.not_two {v w y : ℕ} (h : LowStep v w) (k : LowStep w y)
    (hn : ¬ high (w-v)) : high (y-w) := by
  have hw := h.at_least_one.resolve_left hn
  apply k.step.2.mpr
  unfold Delay.jump
  rw [show w%100%10 = 2 by omega, if_neg (by decide : ¬ (2:ℕ) = 0)]
  split <;> decide

namespace Delay

lemma nextD_eq {v w u : ℕ} (h : LowStep v w) (hw : w < u) (q : Bool) :
    (u + (if q then 1 else 0) - w) % 100 =
      nextD (jump (v%100)) ((u-v)%100) q := by
  have hl := h.lt
  have ha := h.step.1
  have hb : jump (v%100) ≤ 11 := by unfold jump; split_ifs <;> decide
  unfold nextD
  split <;> omega

lemma dec_bit {e : ℕ} (h : 0 < e) :
    bit (e%100+99) = bit (e-1) := by
  rw [← bit_mod (e%100+99), ← bit_mod (e-1), show (e%100+99)%100 = (e-1)%100 by omega]

/-- The next turn is forced, except when carrying can change a digit
above the two we track. At a carry the certificate allows both choices. -/
lemma transition {v w u : ℕ} {q p : Bool}
    (h : LowStep v w) (hwu : w < u)
    (hq : q = true → ¬ high (u-v))
    (hp : p = true → ¬ high (u+(if q then 1 else 0)-w))
    (hnext : p = true ↔ high (if q then u-w else w-v)) :
    rank w (u+(if q then 1 else 0)-w) p < rank v (u-v) q := by
  apply fall (low_bit h.left) h.step.1 (nextD_eq h hwu q) (fun hq' => low_bit (hq hq'))
  cases q
  · left
    simp only [Bool.false_eq_true, ↓reduceIte, h.step.2] at hnext
    apply Bool.eq_iff_iff.mpr
    simpa only [nextBit, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] using hnext
  · simp only [↓reduceIte] at hnext hp ⊢
    rw [nextBit, if_pos rfl, dec_bit (by omega), show u+1-w-1 = u-w by omega]
    cases hq' : p
    · have hl : ¬ high (u-w) := fun h' => by have := hnext.mpr h'; simp_all
      exact .inl (low_bit hl).symm
    · by_cases hz : (u+1-w)%100 = 0
      · exact .inr ⟨trivial, hz, rfl⟩
      left
      symm
      apply Bool.eq_true_of_not_eq_false
      intro hf
      exact low_of_bit (hp hq') (by rwa [show u+1-w-1 = u-w by omega]) hz
        (by rw [show u+1-w-1 = u-w by omega]; exact hnext.mp hq')

end Delay

/-! ## The greedy process, with the first choice after 1 and 2 numbered zero -/

noncomputable def hit (j : ℕ) := next (terms j)
noncomputable def gap (j : ℕ) :=
  (terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)

def Low (j : ℕ) := ¬high (hit j)
def High (j : ℕ) := high (hit j)

lemma splitHL (i : ℕ) : High i ∨ Low i := Classical.em _

lemma fresh (j : ℕ) : hit j ∉ terms j := (next_legal _).2.1

lemma seen {i j : ℕ} (h : i < j) : hit i ∈ terms j :=
  term_mono h (List.mem_cons_self (a := next (terms i)) (l := terms i))

lemma unseen {i j : ℕ} (h : j ≤ i) : hit i ∉ terms j :=
  fun hx => fresh i (term_mono h hx)

lemma hit_inj : Function.Injective hit := next_injective

lemma hit_pos (j : ℕ) : 2 < hit j := by
  have hp : 0 < hit j := (next_legal _).1
  by_contra! h
  apply fresh j
  apply term_mono (Nat.zero_le _)
  simp [terms]
  omega

lemma gap_eq (j : ℕ) : gap (j+2) = hit (j+1)-hit j+(hit j-hit (j+1)) := rfl

lemma carry_digit {j d : ℕ} (h : has (gap j) d) : has (hit j) d :=
  List.mem_toFinset.mp ((next_legal _).2.2 (List.mem_toFinset.mpr h))

lemma low_gap {j : ℕ} (h : Low j) : ¬high (gap j) := fun hx => h (carry_digit hx)

lemma le_choice {j m : ℕ} (hm : 0 < m) (hn : m ∉ terms j)
    (h : ∀ d, has (gap j) d → has m d) : hit j ≤ m := by
  apply next_le_candidate hm hn
  intro d hd
  exact List.mem_toFinset.mpr (h d (List.mem_toFinset.mp hd))

lemma le_rich {j m : ℕ} (hm : 0 < m) (hn : m ∉ terms j)
    (hr : rich m) (hg : ¬high (gap j)) : hit j ≤ m := by
  apply le_choice hm hn
  intro d hd
  exact hr d (Nat.digits_lt_base (by decide) hd) (by rintro rfl; exact hg hd)

lemma gap_high_of_skip {i j : ℕ} (h : i < j) (hl : hit j < hit i)
    (hr : rich (hit j)) : high (gap i) := by
  by_contra hn
  exact hl.not_ge (le_rich (by have := hit_pos j; omega) (unseen h.le) hr hn)

lemma low_order {i j : ℕ} (h : i < j) (hi : Low i) (hr : rich (hit j)) :
    hit i < hit j :=
  lt_of_le_of_ne (le_rich (by have := hit_pos j; omega) (unseen h.le) hr (low_gap hi))
    (fun he => h.ne (hit_inj he))

noncomputable def lows (i j : ℕ) : Finset ℕ := (Ico i j).filter Low

lemma mem_lows {i j k : ℕ} : k ∈ lows i j ↔ i ≤ k ∧ k < j ∧ Low k := by
  simp only [lows, mem_filter, mem_Ico, and_assoc]

lemma lows_add {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    (lows i k).card = (lows i j).card + (lows j k).card := by
  have he : lows i k = lows i j ∪ lows j k := by
    ext x
    simp only [mem_union, mem_lows]
    grind
  rw [he, card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  exact (mem_lows.mp hx).2.1.not_ge (mem_lows.mp hx').1

lemma lows_bound (i j : ℕ) : (lows i j).card ≤ j - i :=
  (card_filter_le (Ico i j) Low).trans (by simp)

lemma lows_start {i j : ℕ} (h : i < j) :
    (lows i j).card = (if Low i then 1 else 0) + (lows (i+1) j).card := by
  rw [lows_add (Nat.le_succ i) h]
  have hs : lows i (i+1) = if Low i then {i} else ∅ := by
    ext t
    by_cases ht : t = i <;> by_cases hl : Low i <;> simp [mem_lows, ht, hl] <;> omega
  rw [hs]
  split <;> simp

/-! ## Clean intervals and interleaving -/

/-- A clean portion of the output word. Intervals of indices are half-open. -/
structure Clean (a b : ℕ) : Prop where
  pure : ∀ i, a ≤ i → i < b → Low i → rich (hit i)
  succ : ∀ i j, a ≤ i → i < j → j < b → Low i → Low j →
    (∀ k, i < k → k < j → High k) → LowStep (hit i) (hit j)

structure Strip (a b : ℕ) : Prop extends Clean a b where
  below : ∀ i j, a ≤ i → i < b → a ≤ j → j < b → Low i → High j → hit i < hit j
  march : ∀ i j, a ≤ i → i < j → j < b → High i → High j →
    (∀ k, i < k → k < j → Low k) → hit j = hit i + 1

lemma Clean.no_four {a b : ℕ} (h : Clean a b) {i : ℕ} (hi : a ≤ i) (he : i+3 < b)
    (h₀ : Low i) (h₁ : Low (i+1)) (h₂ : Low (i+2)) (h₃ : Low (i+3)) : False := by
  have u := h.succ i (i+1) hi (by omega) (by omega) h₀ h₁ (by intros; omega)
  have v := h.succ (i+1) (i+2) (by omega) (by omega) (by omega) h₁ h₂ (by intros; omega)
  have hu := u.lt
  have hv := v.lt
  have na := low_gap h₂
  have nb := low_gap h₃
  rw [gap_eq, Nat.sub_eq_zero_of_le hu.le, add_zero] at na
  rw [gap_eq (i+1), Nat.sub_eq_zero_of_le hv.le, add_zero] at nb
  exact nb (u.not_two v na)

noncomputable def turn (i : ℕ) := decide (High (i+1))

lemma turn_iff {i : ℕ} : turn i = true ↔ High (i+1) := by simp [turn]

lemma straight_iff {i : ℕ} : turn i = false ↔ Low (i+1) := by
  rw [← Bool.not_eq_true, turn_iff]
  rfl

/-- u is the label of the next high output after i. -/
structure Front (i r u : ℕ) : Prop where
  ahead : ∀ k, i ≤ k → k ≤ r → Low k → hit k < u
  next : ∀ k, i < k → k ≤ r → High k →
    (∀ t, i < t → t < k → Low t) → hit k = u

namespace Strip

variable {a b : ℕ} (h : Strip a b)
include h

lemma high_pair {i : ℕ} (hle : a ≤ i) (hb : i+1 < b) (h₀ : High i) (h₁ : High (i+1)) :
    hit (i+1) = hit i + 1 :=
  h.march i (i+1) hle (by omega) hb h₀ h₁ (by intros; omega)

lemma pair_forces {i r : ℕ} (ha : a ≤ i) (hi : i+1 ≤ r) (hr : r < b)
    (h₀ : High i) (h₁ : High (i+1)) : High r := by
  suffices High (r-1) ∧ High r from this.2
  induction r, hi using Nat.le_induction with
  | base => exact ⟨by simpa using h₀, h₁⟩
  | succ r hle ih =>
    obtain ⟨hprev, hrec⟩ := ih (by omega)
    refine ⟨by simpa using hrec, ?_⟩
    have hd := h.high_pair (i := r-1) (by omega) (by omega) hprev
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)])
    have he : gap (r+1) = 1 := by
      rw [show r+1 = r-1+2 by omega, gap_eq]
      omega
    exact carry_digit (show high (gap (r+1)) from he.symm ▸ high_one)

lemma short {i r : ℕ} (hi : a ≤ i) (hir : i < r) (hr : r < b) (hl : Low r)
    (ht : turn i = true) : i+2 ≤ r ∧ Low (i+2) := by
  have hu := turn_iff.mp ht
  have hle : i+2 ≤ r := by
    by_contra! hn
    rw [show r = i+1 by omega] at hl
    exact hl hu
  refine ⟨hle, ?_⟩
  intro hw
  exact hl (h.pair_forces (i := i+1) (by omega) hle hr hu hw)

lemma guard {i r u : ℕ} (hi : a ≤ i) (hir : i < r) (hr : r < b) (hl : Low r)
    (h₀ : Low i) (hu : Front i r u) (ht : turn i = true) : ¬ high (u-hit i) := by
  have h2 := h.short hi hir hr hl ht
  have h1 := hu.next (i+1) (by omega) (by omega) (turn_iff.mp ht) (by intros; omega)
  have hp := hu.ahead i le_rfl hir.le h₀
  have hg := low_gap h2.2
  rw [gap_eq, h1, Nat.sub_eq_zero_of_le hp.le, add_zero] at hg
  exact hg

end Strip

namespace Strip

variable {a b : ℕ} (h : Strip a b)
include h

lemma after_low {j r : ℕ} (hj : a ≤ j) (hjr : j < r) (hr : r < b) (hl : Low r) :
    turn j = true ↔ high (gap (j+1)) := by
  rw [turn_iff]
  refine ⟨fun ht => ?_, carry_digit⟩
  have hne : j+1 ≠ r := by rintro rfl; exact hl ht
  exact gap_high_of_skip (by omega : j+1 < r)
    (h.below r (j+1) (by omega) hr (by omega) (by omega) hl ht) (h.pure r (by omega) hr hl)

lemma link {i r u : ℕ} (hi : a ≤ i) (hir : i < r) (hr : r < b) (hl : Low r)
    (h₀ : Low i) (hu : Front i r u) :
    ∃ j x, i < j ∧ j ≤ r ∧ Low j ∧ Front j r x ∧
      (lows i j).card = 1 ∧
      (j < r → Delay.rank (hit j) (x-hit j) (turn j) <
        Delay.rank (hit i) (u-hit i) (turn i)) := by
  have hg := h.guard hi hir hr hl h₀ hu
  suffices ∃ j, i < j ∧ j ≤ r ∧ Low j ∧
      (∀ k, i < k → k < j → High k) ∧
      Front j r (u + if turn i then 1 else 0) ∧
      gap (j+1) = (if turn i then u-hit j else hit j-hit i) by
    obtain ⟨j, hj, hjr, hjl, hv, hf, he⟩ := this
    refine ⟨j, _, hj, hjr, hjl, hf, ?_, ?_⟩
    · have hh : lows i j = {i} := by
        ext k
        rw [mem_lows, mem_singleton]
        refine ⟨fun hk => ?_, by rintro rfl; exact ⟨le_rfl, hj, h₀⟩⟩
        by_contra hne
        exact hk.2.2 (hv k (by omega) hk.2.1)
      simp [hh]
    · intro hj'
      apply Delay.transition (h.succ i j hi hj (by omega) h₀ hjl hv)
        (hu.ahead j hj.le hjr hjl) hg (h.guard (by omega) hj' hr hl hjl hf)
      rw [h.after_low (by omega) hj' hr hl, he]
  cases ht : turn i with
  | false =>
    have h1 := straight_iff.mp ht
    have lt := (h.succ i (i+1) hi (by omega) (by omega) h₀ h1 (by intros; omega)).lt
    refine ⟨i+1, by omega, hir, h1, by intros; omega, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine ⟨fun k hk => hu.ahead k (by omega), ?_⟩
      intro k hk hk' hh hmid
      apply hu.next k (by omega) hk' hh
      intro t ht1 ht2
      by_cases he : t = i+1
      · exact he.symm ▸ h1
      exact hmid t (by omega) ht2
    · rw [gap_eq, Nat.sub_eq_zero_of_le lt.le, add_zero]
      rfl
  | true =>
    obtain ⟨hle, h2⟩ := h.short hi hir hr hl ht
    have h1 := turn_iff.mp ht
    have he := hu.next (i+1) (by omega) (by omega) h1 (by intros; omega)
    have hw := hu.ahead _ (by omega : i ≤ i+2) hle h2
    refine ⟨i+2, by omega, hle, h2, ?_, ?_, ?_⟩
    · intro k hk hk'
      rwa [show k = i+1 by omega]
    · simp only [↓reduceIte]
      refine ⟨fun k hk hk' hl' => (hu.ahead k (by omega) hk' hl').trans (by omega), ?_⟩
      intro k hk hk' hh hmid
      rw [← he]
      apply h.march (i+1) k (by omega) (by omega) (by omega) h1 hh
      intro t ht1 ht2
      by_cases he' : t = i+2
      · exact he'.symm ▸ h2
      exact hmid t (by omega) ht2
    · rw [gap_eq (i+1), he, Nat.sub_eq_zero_of_le hw.le, zero_add]
      rfl

end Strip

/-! ## Bounding the number of low outputs in a strip -/

lemma empty_lows {a b : ℕ} (h : ∀ i, a ≤ i → i < b → ¬Low i) : lows a b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hl,hr,ht⟩ := mem_lows.mp hi
  exact h i hl hr ht

namespace Strip

variable {a b : ℕ} (h : Strip a b)
include h

lemma delay (m : ℕ) {i r u : ℕ} (hi : a ≤ i) (hir : i < r) (hr : r < b) (hl : Low r)
    (h₀ : Low i) (hu : Front i r u) (hm : Delay.rank (hit i) (u-hit i) (turn i) ≤ m) :
    (lows i (r+1)).card ≤ m+2 := by
  induction m using Nat.strong_induction_on generalizing i u with
  | h m ih =>
    obtain ⟨j,x,hj,hjr,hjl,hf,h₁,h₂⟩ := h.link hi hir hr hl h₀ hu
    rw [lows_add hj.le (by omega : j ≤ r+1), h₁]
    rcases hjr.eq_or_lt with he | hj'
    · have := lows_bound j (r+1)
      omega
    · have ht := (h₂ hj').trans_le hm
      have := ih _ ht (by omega) hj' hjl hf le_rfl
      omega

lemma start {i r : ℕ} (hi : a ≤ i) (hr : r < b) :
    ∃ u, Front i r u := by
  let H := (Icc (i+1) r).filter High
  by_cases he : H.Nonempty
  · let j := H.min' he
    obtain ⟨hj,hh⟩ := mem_filter.mp (show j ∈ H from min'_mem _ he)
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    refine ⟨hit j, fun k hk hk' hl' => h.below k j (by omega) (by omega) (by omega)
      (by omega) hl' hh, ?_⟩
    intro k hk hk' hh' hm
    have ht : j ≤ k := min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩, hh'⟩)
    rcases ht.eq_or_lt with rfl | hlt
    · rfl
    exact (hm _ hj1 hlt hh).elim
  · refine ⟨(∑ k ∈ Icc i r, hit k) + 1, ?_, ?_⟩
    · intro k hk hk' _
      exact Nat.lt_succ_of_le (single_le_sum (f := hit) (fun _ _ => Nat.zero_le _)
        (mem_Icc.mpr ⟨hk,hk'⟩))
    · intro k hk hk' hh _
      exact (he ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩,hh⟩⟩).elim

theorem bound : (lows a b).card ≤ 175 := by
  by_cases he : (lows a b).Nonempty
  · let i := (lows a b).min' he
    let r := (lows a b).max' he
    obtain ⟨hi, _, h₀⟩ := mem_lows.mp (show i ∈ lows a b from min'_mem _ he)
    obtain ⟨_, hr, hl⟩ := mem_lows.mp (show r ∈ lows a b from max'_mem _ he)
    have hle : (lows a b).card ≤ (lows i (r+1)).card := by
      apply card_le_card
      intro k hk
      exact mem_lows.mpr ⟨min'_le _ _ hk, Nat.lt_succ_of_le (le_max' _ _ hk),
        (mem_lows.mp hk).2.2⟩
    by_cases hir : i < r
    · obtain ⟨u,hu⟩ := h.start hi hr
      exact hle.trans (h.delay 173 hi hir hr hl h₀ hu
        (Nat.le_of_lt_succ (Delay.rank_lt (low_bit h₀) _ _)))
    · have := lows_bound i (r+1)
      omega
  · simp [not_nonempty_iff_eq_empty.mp he]

end Strip

/-! ## First passages, records and locks -/

lemma mem_terms {y j : ℕ} (hy : 2 < y) :
    y ∈ terms j ↔ ∃ i < j, hit i = y := by
  refine ⟨?_, ?_⟩
  · induction j with
    | zero => simp [terms]; omega
    | succ j ih =>
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨j, by omega, h.symm⟩
      obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩
  · rintro ⟨i,hi,rfl⟩
    exact seen hi

lemma full_pos {m : ℕ} (h : full m) : 2 < m := by
  by_contra! hn
  have hx := h 9 (by decide)
  interval_cases m <;> revert hx <;> decide +kernel

lemma reaches (n : ℕ) : ∃ j, n ≤ hit j := by
  obtain ⟨j,h⟩ := next_eventually_large n
  exact ⟨j, h j le_rfl⟩

/-- First round in which the greedy sequence reaches or crosses n. -/
noncomputable def stamp (n : ℕ) := Nat.find (reaches n)

lemma stamp_le (n : ℕ) : n ≤ hit (stamp n) := Nat.find_spec (reaches n)

lemma stamp_min {n i : ℕ} (h : n ≤ hit i) : stamp n ≤ i :=
  Nat.find_min' (reaches n) h

lemma stamp_mono : Monotone stamp :=
  fun _ y h => stamp_min (h.trans (stamp_le y))

lemma before {i n : ℕ} (h : i < stamp n) : hit i < n :=
  lt_of_not_ge (fun he => h.not_ge (stamp_min he))

lemma stamp0 : stamp 0 = 0 := Nat.eq_zero_of_le_zero (stamp_min (Nat.zero_le _))

def Record (n : ℕ) := hit (stamp n) = n

lemma Record.index {n i : ℕ} (h : Record n) (he : hit i = n) : i = stamp n :=
  hit_inj (he.trans (Eq.symm h))

lemma Record.bound {n j : ℕ} (h : Record n) (hj : stamp n ≤ j) (hr : Record (hit j)) :
    n ≤ hit j := by
  rcases hj.eq_or_lt with hj | hj
  · rw [← hj, h]
  · have he := before (hj.trans_eq (hr.index rfl))
    rw [h] at he
    exact he.le

lemma after {i n : ℕ} (h : stamp n ≤ i) (hr : Record (hit i)) :
    n ≤ hit i := by
  rw [hr.index rfl] at h
  apply le_of_not_gt
  intro ht
  have hm := stamp_mono ht.le
  have he : stamp (hit i) = stamp n := le_antisymm hm h
  have hf := stamp_le n
  rw [← he] at hf
  exact ht.not_ge (by simpa only [show hit (stamp (hit i)) = hit i from hr] using hf)

lemma full.record {n : ℕ} (h : full n) : Record n := by
  have hn : n ∉ terms (stamp n) := by
    intro hmem
    obtain ⟨i, hi, he⟩ := (mem_terms (full_pos h)).mp hmem
    exact (before hi).ne he
  exact le_antisymm (next_le_candidate (by have := full_pos h; omega) hn
    (accepts_complete _ h)) (stamp_le n)

lemma record_of_prefix {n i : ℕ} (he : hit i = n)
    (h : ∀ j, j < i → hit j < n) : Record n := by
  have hi := stamp_min he.ge
  have hs : stamp n = i := le_antisymm hi (le_of_not_gt (fun ht => (h _ ht).not_ge (stamp_le n)))
  unfold Record
  rwa [hs]

lemma stamp_lt {p q : ℕ} (hr : Record p) (h : p < q) : stamp p < stamp q := by
  have := stamp_mono h.le
  apply lt_of_le_of_ne this
  intro he
  have hq := stamp_le q
  rw [← he, hr] at hq
  omega

lemma rich_pos {m : ℕ} (h : rich m) : 2 < m := by
  by_contra! he
  have hx := h 9 (by decide) (by decide)
  interval_cases m <;> revert hx <;> decide +kernel

/-- After a triple of successive records, the next request is again 1.
Store both unit requests, so that no smaller unused high integer remains. -/
structure Locked (m : ℕ) : Prop where
  recd : Record m
  now : gap (stamp m) = 1
  later : gap (stamp m+1) = 1

lemma one_choice {j m : ℕ} (hg : gap j = 1) (hm : 0 < m)
    (h1 : high m) (hn : m ∉ terms j) : hit j ≤ m := by
  apply le_choice hm hn
  intro d hd
  unfold has at hd
  rw [hg, show Nat.digits 10 1 = [1] by decide, List.mem_singleton] at hd
  exact hd.symm ▸ h1

lemma one_high {j : ℕ} (h : gap j = 1) : High j :=
  carry_digit (by rw [h]; exact high_one)

lemma Locked.used {m y : ℕ} (h : Locked m) (hy : 0 < y) (hm : y ≤ m) (hh : high y) :
    y ∈ terms (stamp m + 1) := by
  by_contra hn
  have hs := one_choice h.now hy hh (fun ht => hn (term_mono (Nat.le_succ _) ht))
  rw [h.recd] at hs
  have hx := seen (Nat.lt_succ_self (stamp m))
  rw [h.recd] at hx
  rw [le_antisymm hm hs] at hn
  exact hn hx

lemma Locked.next {m y : ℕ} (h : Locked m) (hy : m < y) (hh : high y)
    (hskip : ∀ z, m < z → z < y → ¬ high z) :
    stamp y = stamp m + 1 ∧ Record y := by
  have hm := hit_pos (stamp m)
  rw [h.recd] at hm
  have hn : y ∉ terms (stamp m + 1) := by
    intro hmem
    obtain ⟨i, hi, he⟩ := (mem_terms (by omega : 2 < y)).mp hmem
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with heq | hl
    · rw [heq, h.recd] at he
      omega
    have := before hl
    omega
  have hl := one_choice h.later (by omega) hh hn
  have he : hit (stamp m + 1) = y := by
    have ht := one_high h.later
    have hp := hit_pos (stamp m+1)
    have hlt : m < hit (stamp m+1) := by
      by_contra! hw
      exact fresh _ (h.used (by omega) hw ht)
    exact le_antisymm hl (le_of_not_gt fun hw => hskip _ hlt hw ht)
  have heq := le_antisymm (stamp_min he.ge) (stamp_lt h.recd hy)
  exact ⟨heq, by unfold Record; rwa [heq]⟩

lemma Locked.step {m : ℕ} (h : Locked m) (hh : high (m+1)) : Locked (m+1) := by
  obtain ⟨he, hr⟩ := h.next (Nat.lt_succ_self m) hh (by intros; omega)
  refine ⟨hr, he.symm ▸ h.later, ?_⟩
  have h' : hit (stamp m+1) = m+1 := by rw [← he]; exact hr
  rw [he, gap_eq, h', h.recd]
  simp

lemma Locked.through {m y : ℕ} (h : Locked m) (hy : m ≤ y)
    (hs : ∀ z, m < z → z ≤ y → high z) : Locked y := by
  induction y, hy using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    exact (ih (fun z hz hz' => hs z hz (by omega))).step (hs _ (by omega) le_rfl)

lemma triple {j m : ℕ} (h : hit j = m) (h₁ : hit (j+1) = m+1)
    (h₂ : hit (j+2) = m+2) (hr : Record (m+2)) : Locked (m+2) := by
  have ht := (hr.index h₂).symm
  refine ⟨hr, ?_, ?_⟩
  · rw [ht, gap_eq, h₁, h]
    omega
  · rw [ht, gap_eq (j+1), h₂, h₁]
    omega

/-! ## Counts on half-open intervals -/

/-- Counts on half-open intervals, both for decimal values and for rounds. -/
noncomputable def whereIn (P : ℕ → Prop) (a b : ℕ) := (Ico a b).filter P
noncomputable def num (P : ℕ → Prop) (a b : ℕ) := (whereIn P a b).card

lemma mem_where {P : ℕ → Prop} {a b x : ℕ} :
    x ∈ whereIn P a b ↔ a ≤ x ∧ x < b ∧ P x := by
  simp only [whereIn, mem_filter, mem_Ico, and_assoc]

lemma num_bound (P : ℕ → Prop) (a b : ℕ) : num P a b ≤ b-a :=
  (card_filter_le (Ico a b) P).trans (by simp)

lemma num_zero (P : ℕ → Prop) {a b : ℕ} (h : b ≤ a) : num P a b = 0 := by
  have := num_bound P a b
  omega

lemma num_add (P : ℕ → Prop) {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) :
    num P a c = num P a b + num P b c := by
  have he : whereIn P a c = whereIn P a b ∪ whereIn P b c := by
    ext x
    simp only [mem_union, mem_where]
    grind
  unfold num
  rw [he, card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hx'
  exact (mem_where.mp hx).2.1.not_ge (mem_where.mp hx').1

lemma num_single (P : ℕ → Prop) (a : ℕ) :
    num P a (a+1) = if P a then 1 else 0 := by
  have h : whereIn P a (a+1) = if P a then {a} else ∅ := by
    ext t
    by_cases ht : t = a <;> by_cases hp : P a <;> simp [mem_where, ht, hp] <;> omega
  unfold num
  rw [h]
  split <;> simp

lemma num_mono (P : ℕ → Prop) {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) :
    num P b c ≤ num P a d :=
  card_le_card fun _ hx => mem_where.mpr
    ⟨h.trans (mem_where.mp hx).1, (mem_where.mp hx).2.1.trans_le k, (mem_where.mp hx).2.2⟩

lemma num_pos {P : ℕ → Prop} {a b : ℕ} :
    0 < num P a b ↔ ∃ x, a ≤ x ∧ x < b ∧ P x := by
  simp only [num, card_pos, Finset.Nonempty, mem_where]

lemma num_none {P : ℕ → Prop} {a b : ℕ} :
    num P a b = 0 ↔ ∀ x, a ≤ x → x < b → ¬ P x := by
  rw [← Nat.le_zero, ← Nat.not_lt, num_pos]
  simp

lemma charge {P Q : ℕ → Prop} {a b c d : ℕ} (f : ℕ → ℕ)
    (hf : ∀ i, a ≤ i → i < b → P i → c ≤ f i ∧ f i < d ∧ Q (f i))
    (hinj : ∀ i j, a ≤ i → i < b → P i → a ≤ j → j < b → P j → f i = f j → i = j) :
    num P a b ≤ num Q c d := by
  apply card_le_card_of_injOn (s := whereIn P a b) (t := whereIn Q c d) f
  · intro i hi
    obtain ⟨l,r,p⟩ := mem_where.mp hi
    exact mem_where.mpr (hf i l r p)
  · intro i hi j hj he
    obtain ⟨l,r,p⟩ := mem_where.mp hi
    obtain ⟨l',r',p'⟩ := mem_where.mp hj
    exact hinj i j l r p l' r' p' he

lemma charge_inj {P Q : ℕ → Prop} {a b c d : ℕ} {f : ℕ → ℕ}
    (hinj : Function.Injective f)
    (hf : ∀ i, a ≤ i → i < b → P i → c ≤ f i ∧ f i < d ∧ Q (f i)) :
    num P a b ≤ num Q c d := charge f hf fun _ _ _ _ _ _ _ _ h => hinj h

lemma num_sub {P Q : ℕ → Prop} {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → P x → Q x) : num P a b ≤ num Q a b :=
  charge_inj Function.injective_id fun i l r p => ⟨l,r,h i l r p⟩

lemma num_sum {P Q R : ℕ → Prop} {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → P x → Q x ∨ R x) :
    num P a b ≤ num Q a b + num R a b := by
  refine le_trans (card_le_card (s := whereIn P a b)
    (t := whereIn Q a b ∪ whereIn R a b) ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨l,r,p⟩ := mem_where.mp hx
  exact mem_union.mpr ((h x l r p).imp (fun q => mem_where.mpr ⟨l,r,q⟩)
    (fun q => mem_where.mpr ⟨l,r,q⟩))

lemma num_both {P Q R : ℕ → Prop} {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → (P x ↔ Q x ∨ R x))
    (k : ∀ x, Q x → ¬ R x) :
    num P a b = num Q a b + num R a b := by
  have he : whereIn P a b = whereIn Q a b ∪ whereIn R a b := by
    ext x
    simp only [mem_where, mem_union]
    grind
  unfold num
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr fun {x} le re => k x (mem_where.mp le).2.2 (mem_where.mp re).2.2

lemma num_all {P : ℕ → Prop} {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → P x) : num P a b = b-a := by
  have he : whereIn P a b = Ico a b := by
    ext i
    rw [mem_where, mem_Ico]
    exact ⟨fun t => ⟨t.1,t.2.1⟩, fun t => ⟨t.1,t.2,h i t.1 t.2⟩⟩
  simp [num, he]

/-! ## Exceptional values and affected rounds -/

/-- Numeric exceptions, as opposed to rounds. -/
def Poor (x : ℕ) := ¬ high x ∧ ¬ rich x
def Miss (x : ℕ) := high x ∧ ¬ Record x

def PrevPoor (x : ℕ) := ∃ y, LowStep y x ∧ ¬ rich y
def PrevMiss (x : ℕ) := Miss (x-1)

/-- Also discard a low value immediately after a poor value in numeric low
order. A non-record high can similarly affect its immediate successor. -/
def Fault (i : ℕ) := (Poor (hit i) ∨ PrevPoor (hit i)) ∨ (Miss (hit i) ∨ PrevMiss (hit i))

lemma sound_high {i : ℕ} (hi : ¬Fault i) (hh : High i) : Record (hit i) :=
  Classical.byContradiction fun hn => hi (.inr (.inl ⟨hh,hn⟩))

lemma sound_low {i : ℕ} (hi : ¬Fault i) (hl : Low i) : rich (hit i) :=
  Classical.byContradiction fun hn => hi (.inl (.inl ⟨hl,hn⟩))

lemma skipped {v w : ℕ} (hv : ¬high v) (hw : ¬high w) (hlt : v < w)
    (hn : ¬LowStep v w) : ∃ x, v < x ∧ LowStep x w := by
  have hne : (whereIn (fun n => ¬high n) (v+1) w).Nonempty := by
    by_contra he
    refine hn ⟨hlt,hv,hw,?_⟩
    intro z hz hz'
    by_contra hx
    exact he ⟨z, mem_where.mpr ⟨hz,hz',hx⟩⟩
  let x := _root_.Finset.max' _ hne
  obtain ⟨hl,hr,hx⟩ := mem_where.mp (max'_mem _ hne)
  refine ⟨x,hl,hr,hx,hw,?_⟩
  intro t ht ht'
  by_contra hh
  exact ht.not_ge (le_max' _ t (mem_where.mpr ⟨le_trans hl ht.le,ht',hh⟩))

lemma clean_of_sound {a b : ℕ} (h : ∀ i, a ≤ i → i < b → ¬ Fault i) : Clean a b := by
  refine ⟨fun i l r => sound_low (h i l r), ?_⟩
  intro i j hi hij hj h₁ h₂ hmid
  have hf := h j (by omega) hj
  have hl := low_order hij h₁ (sound_low hf h₂)
  by_contra hn
  obtain ⟨z,hz,hk⟩ := skipped h₁ h₂ hl hn
  have hz' : rich z := Classical.byContradiction fun nh => hf (.inl (.inr ⟨z,hk,nh⟩))
  have hp := rich_pos hz'
  have hmem : z ∈ terms j := by
    by_contra hm
    exact hk.lt.not_ge (le_rich (by omega) hm hz' (low_gap h₂))
  obtain ⟨k,hkj,he⟩ := (mem_terms hp).mp hmem
  have hk₁ : Low k := by unfold Low; rw [he]; exact hk.left
  rcases lt_trichotomy k i with hki | hki | hki
  · have hh := low_order hki hk₁ (sound_low (h i hi (by omega)) h₁)
    omega
  · subst k
    omega
  · exact hk₁ (hmid k hki hkj)

lemma sound_march {p q i j : ℕ} (hp : stamp p ≤ i) (hij : i < j) (hq : j < stamp q)
    (hi : High i) (hj : High j) (fi : ¬Fault i) (fj : ¬Fault j)
    (h : ∀ x, p ≤ x → x < q → high x)
    (hmid : ∀ k, i < k → k < j → Low k) : hit j = hit i + 1 := by
  have ri := sound_high fi hi
  have rj := sound_high fj hj
  have hl := after hp ri
  have hr := before hq
  have ht := before (hij.trans_eq (rj.index rfl))
  by_contra hn
  have hw := h (hit j-1) (by omega) (by omega)
  have rm : Record (hit j-1) := Classical.byContradiction fun hh => fj (.inr (.inr ⟨hw,hh⟩))
  have hm := stamp_lt ri (by omega : hit i < hit j - 1)
  have hm' := stamp_lt rm (by omega : hit j - 1 < hit j)
  rw [← ri.index rfl] at hm
  rw [← rj.index rfl] at hm'
  apply hmid _ hm hm'
  unfold high
  rw [rm]
  exact hw

lemma strip_of_sound {p q a b : ℕ} (ha : stamp p ≤ a) (hb : b ≤ stamp q)
    (h : ∀ x, p ≤ x → x < q → high x) (hf : ∀ i, a ≤ i → i < b → ¬Fault i) : Strip a b := by
  refine ⟨clean_of_sound hf, ?_, ?_⟩
  · intro i j hi hi' hj hj' hl hh
    have hy := after (ha.trans hj) (sound_high (hf j hj hj') hh)
    exact lt_of_not_ge (fun hn => hl (h _ (hy.trans hn) (before (hi'.trans_le hb))))
  · intro i j hi hij hj h₁ h₂
    exact sound_march (ha.trans hi) hij (hj.trans_le hb) h₁ h₂
      (hf _ hi (by omega)) (hf _ (by omega) hj) h

lemma prevPoor_cost (p : ℕ) : num PrevPoor 0 p ≤ num Poor 0 p := by
  let w (x : ℕ) := if h : PrevPoor x then Classical.choose h else 0
  have hw {x} (h : PrevPoor x) : LowStep (w x) x ∧ ¬rich (w x) := by
    simp only [w, dif_pos h]
    exact Classical.choose_spec h
  apply charge w
  · intro x _ hx h
    have t := hw h
    exact ⟨Nat.zero_le _, t.1.lt.trans hx, t.1.left,t.2⟩
  · intro i j _ _ h _ _ k he
    have u := (hw h).1
    have v := (hw k).1
    rw [he] at u
    exact le_antisymm (le_of_not_gt fun hj => v.right (u.skip _ v.lt hj))
      (le_of_not_gt fun hi => u.right (v.skip _ u.lt hi))

lemma fault_cost (p : ℕ) : num Fault 0 (stamp p) ≤ 2*num Poor 0 p + 2*num Miss 0 p := by
  let A (x : ℕ) := Poor x ∨ PrevPoor x
  let B (x : ℕ) := Miss x ∨ PrevMiss x
  have h₁ : num Fault 0 (stamp p) ≤ num (fun x => A x ∨ B x) 0 p :=
    charge_inj hit_inj fun _ _ hr hx => ⟨Nat.zero_le _, before hr,hx⟩
  have h₂ : num (fun x => A x ∨ B x) 0 p ≤ num A 0 p + num B 0 p :=
    num_sum fun _ _ _ h => h
  have h₃ : num A 0 p ≤ num Poor 0 p + num PrevPoor 0 p :=
    num_sum fun _ _ _ h => h
  have h₄ : num B 0 p ≤ num Miss 0 p + num PrevMiss 0 p :=
    num_sum fun _ _ _ h => h
  have h₅ : num PrevMiss 0 p ≤ num Miss 0 p := by
    refine charge (fun n => n-1) (fun i _ hi h => ⟨Nat.zero_le _, by omega,h⟩) ?_
    have hx : ¬ PrevMiss 0 := by
      intro hz
      exact (show ¬ high 0 by decide) hz.1
    intro i j _ _ hi _ _ hj e
    have : i ≠ 0 := fun h => hx (h ▸ hi)
    have : j ≠ 0 := fun h => hx (h ▸ hj)
    omega
  have := prevPoor_cost p
  omega

/-- Joint cost of omitted numeric records and exceptional rounds. -/
noncomputable def fee (p q : ℕ) : ℕ :=
  num Miss p q + num Fault (stamp p) (stamp q)

noncomputable def vol (p q : ℕ) : ℕ := num Low (stamp p) (stamp q)

lemma fee_add {p q r : ℕ} (h : p ≤ q) (k : q ≤ r) :
    fee p r = fee p q + fee q r := by
  unfold fee
  rw [num_add Miss h k, num_add Fault (stamp_mono h) (stamp_mono k)]
  omega

lemma fee_mono {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : fee b c ≤ fee a d :=
  Nat.add_le_add (num_mono _ h k) (num_mono _ (stamp_mono h) (stamp_mono k))

lemma vol_add {p q r : ℕ} (h : p ≤ q) (k : q ≤ r) :
    vol p r = vol p q + vol q r :=
  num_add Low (stamp_mono h) (stamp_mono k)

lemma vol_mono {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : vol b c ≤ vol a d :=
  num_mono _ (stamp_mono h) (stamp_mono k)

lemma fee_total (p : ℕ) : fee 0 p ≤ 2*num Poor 0 p + 3*num Miss 0 p := by
  unfold fee
  rw [stamp0]
  have := fault_cost p
  omega

lemma fee_clean {p q : ℕ} (h : fee p q = 0) :
    (∀ x, p ≤ x → x < q → high x → Record x) ∧
    (∀ i, stamp p ≤ i → i < stamp q → ¬ Fault i) := by
  unfold fee at h
  obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp h
  refine ⟨?_,num_none.mp h₂⟩
  intro x hx hx' hh
  exact Classical.byContradiction fun hn => num_none.mp h₁ x hx hx' ⟨hh,hn⟩

/-! ## Splitting and reassembling estimates -/

/-- Split at each exceptional point, paying the boundary error once more and
paying separately for the point itself. -/
lemma cut {P Q R : ℕ → Prop} {a b : ℕ} (K M D : ℕ)
    (hd : ∀ i, Q i → num P i (i+1) ≤ D)
    (h : ∀ i j, a ≤ i → j ≤ b → (∀ t, i ≤ t → t < j → ¬ Q t) →
      num P i j ≤ K + M * num R i j) :
    num P a b ≤ K + M * num R a b + (K+D)*num Q a b := by
  induction he : num Q a b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · exact le_trans (h a b le_rfl le_rfl (num_none.mp (he.trans hn))) (Nat.le_add_right _ _)
    obtain ⟨x,hl,hr,hx⟩ := num_pos.mp (by omega : 0 < num Q a b)
    have ad (S : ℕ → Prop) :
        num S a b = num S a x + (num S x (x+1) + num S (x+1) b) := by
      rw [num_add S hl hr.le, num_add S (Nat.le_succ x) hr]
    have hh := ad Q
    rw [num_single, if_pos hx] at hh
    have l := ih (num Q a x) (by omega) (a := a) (b := x)
      (fun i j u v => h i j u (v.trans hr.le)) rfl
    have r := ih (num Q (x+1) b) (by omega) (a := x+1) (b := b)
      (fun i j u v => h i j (by omega) v) rfl
    rw [ad P, ad R, ← he, hh, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have := hd x hx
    omega

lemma cut_const {P Q : ℕ → Prop} {a b : ℕ} (K D : ℕ)
    (hd : ∀ i, Q i → num P i (i+1) ≤ D)
    (h : ∀ i j, a ≤ i → j ≤ b → (∀ t, i ≤ t → t < j → ¬ Q t) → num P i j ≤ K) :
    num P a b ≤ K + (K+D)*num Q a b := by
  simpa only [zero_mul,add_zero] using
    (cut (R := P) K 0 D hd (fun i j u v w =>
      (h i j u v w).trans (Nat.le_add_right _ _)))

lemma one_cost {P Q : ℕ → Prop} (i : ℕ) (_ : Q i) : num P i (i+1) ≤ 1 := by
  simpa using num_bound P i (i+1)

lemma long_cost {p q : ℕ} (h : ∀ x, p ≤ x → x < q → high x) :
    vol p q ≤ 175 + 176 * num Fault (stamp p) (stamp q) :=
  cut_const 175 1 one_cost fun _ _ l r hf => (strip_of_sound l r h hf).bound

lemma high_records {p q : ℕ} :
    num High (stamp p) (stamp q) ≤ num high p q + num Fault (stamp p) (stamp q) := by
  let P (i : ℕ) := High i ∧ Record (hit i)
  have hp : num P (stamp p) (stamp q) ≤ num high p q :=
    charge_inj hit_inj fun _ hi hi' hx => ⟨after hi hx.2, before hi',hx.1⟩
  apply le_trans _ (Nat.add_le_add hp (le_refl _))
  apply num_sum
  intro i _ _ hi
  by_cases hf : Fault i
  · exact Or.inr hf
  exact Or.inl ⟨hi,sound_high hf hi⟩

lemma only_records {p q : ℕ} :
    num high p q ≤ num High (stamp p) (stamp q) + num Miss p q := by
  let P (x : ℕ) := high x ∧ Record x
  have hp : num P p q ≤ num High (stamp p) (stamp q) := by
    apply charge stamp
    · intro i l r hi
      exact ⟨stamp_mono l, stamp_lt hi.2 r, by unfold High; rw [hi.2]; exact hi.1⟩
    · intro i j _ _ hi _ _ hj he
      have hr := hi.2
      unfold Record at hr
      rw [he, hj.2] at hr
      exact hr.symm
  apply le_trans _ (Nat.add_le_add hp (le_refl _))
  apply num_sum
  intro i _ _ hi
  exact (Classical.em (Record i)).imp (And.intro hi) (And.intro hi)

lemma no_lock {p q : ℕ} (h : ∀ x, p ≤ x → x < q → high x)
    (hn : ∀ x, p ≤ x → x < q → ¬ Locked x) :
    num High (stamp p) (stamp q) ≤ 2 + 2 * vol p q + 3 * num Fault (stamp p) (stamp q) := by
  refine cut 2 2 1 one_cost ?_
  intro a b ha hb hf
  have hu := strip_of_sound ha hb h hf
  refine cut_const 2 0 (fun t ht => ?_) ?_
  · rw [num_single, if_neg (show ¬ High t from ht)]
  intro i j hi hj hx
  have he (t) (ht : i ≤ t) (ht' : t < j) : High t :=
    Classical.byContradiction (hx t ht ht')
  have hl := ha.trans hi
  have hr := hj.trans hb
  by_cases hlen : i+2 < j
  · exfalso
    have e₁ := hu.march i (i+1) hi (by omega) (by omega)
      (he i le_rfl (by omega)) (he _ (by omega) (by omega)) (by intros; omega)
    have e₂ := hu.march (i+1) (i+2) (by omega) (by omega) (by omega)
      (he _ (by omega) (by omega)) (he _ (by omega) hlen) (by intros; omega)
    have hr₂ := sound_high (hf (i+2) (by omega) (by omega)) (he _ (by omega) hlen)
    have hm := after (hl.trans (show i ≤ i+2 by omega)) hr₂
    have ht := before (hlen.trans_le hr)
    rw [e₂,e₁] at hr₂ hm ht
    exact hn _ hm ht (triple rfl e₁ (e₂.trans (congrArg Nat.succ e₁)) hr₂)
  exact (num_bound _ _ _).trans (by omega)

lemma force_lock {p q : ℕ} (h : ∀ x, p ≤ x → x < q → high x)
    (hlen : 400 * (fee p q + 1) ≤ q-p) :
    ∃ x, p ≤ x ∧ x < q ∧ Locked x := by
  by_contra! hn
  have hh := only_records (p := p) (q := q)
  rw [num_all h] at hh
  have hl := no_lock h hn
  have hn' := long_cost h
  unfold fee at hlen
  omega

lemma force_end {p q : ℕ} (h : ∀ x, p ≤ x → x < q → high x)
    (hlen : 400 * (fee p q + 1) ≤ q-p) : Locked (q-1) := by
  obtain ⟨x,l,r,hx⟩ := force_lock h hlen
  exact hx.through (by omega) fun z hz hz' => h z (by omega) (by omega)

/-! ## A weighted count for short high runs -/

/-- Among three consecutive clean lows the middle one ends in 2.
Count these endings separately, once for the entire prefix. -/
def Paid (i : ℕ) := Low i ∧ hit i % 10 ≠ 2

noncomputable def toll (p q : ℕ) := num Paid (stamp p) (stamp q)

lemma toll_add {p q r : ℕ} (h : p ≤ q) (k : q ≤ r) :
    toll p r = toll p q + toll q r :=
  num_add Paid (stamp_mono h) (stamp_mono k)

lemma toll_long {p q : ℕ} (h : ∀ x, p ≤ x → x < q → high x) :
    toll p q ≤ 175 + 176 * num Fault (stamp p) (stamp q) :=
  le_trans (num_sub fun _ _ _ h' => h'.1) (long_cost h)

lemma paid_low {a b : ℕ} (hc : Clean a b) {i j : ℕ} (hi : a ≤ i) (hj : j ≤ b)
    (hn : ∀ t, i ≤ t → t < j → ¬High t) : num Paid i j ≤ 2 := by
  by_cases hlen : i+2 < j
  · have h₀ := hn i le_rfl (by omega)
    have h₁ := hn (i+1) (by omega) (by omega)
    have h₂ := hn (i+2) (by omega) hlen
    have hj' : j ≤ i+3 := le_of_not_gt fun h =>
      hc.no_four hi (h.trans_le hj) h₀ h₁ h₂ (hn _ (by omega) h)
    have u := hc.succ i (i+1) hi (by omega) (by omega) h₀ h₁ (by intros; omega)
    have g := low_gap h₂
    rw [gap_eq, Nat.sub_eq_zero_of_le u.lt.le, add_zero] at g
    have hx : ¬ Paid (i+1) := fun h => h.2 (u.at_least_one.resolve_left g)
    rw [num_add Paid (Nat.le_succ i) (by omega : i+1 ≤ j),
      num_add Paid (Nat.le_succ (i+1)) hlen.le, num_single Paid (i+1), if_neg hx]
    have := num_bound Paid i i.succ
    have := num_bound Paid (i+1).succ j
    omega
  exact (num_bound _ i j).trans (by omega)

lemma paid_cost (a b : ℕ) :
    num Paid a b ≤ 2 + 2 * num High a b + 3 * num Fault a b := by
  refine cut 2 2 1 one_cost ?_
  intro i j _ _ hf
  refine cut_const 2 0 (fun t ht => ?_) (fun _ _ => paid_low (clean_of_sound hf))
  rw [num_single, if_neg (show ¬ Paid t from fun h => h.1 ht)]

lemma toll_short (p q : ℕ) :
    toll p q ≤ 2 + 2 * num high p q + 5 * num Fault (stamp p) (stamp q) := by
  have h := paid_cost (stamp p) (stamp q)
  have := high_records (p := p) (q := q)
  unfold toll
  omega

lemma vol_le (p : ℕ) :
    vol 0 p ≤ toll 0 p + num (fun x => ¬high x ∧ x%10 = 2) 0 p := by
  let Q (i : ℕ) := Low i ∧ hit i % 10 = 2
  have h : num Q (stamp 0) (stamp p) ≤ num (fun x => ¬high x ∧ x%10 = 2) 0 p :=
    charge_inj hit_inj fun _ _ hi hx => ⟨Nat.zero_le _,before hi,hx⟩
  refine le_trans ?_ (Nat.add_le_add (le_refl _) h)
  exact num_sum fun i _ _ hi => (ne_or_eq (hit i % 10) 2).imp (And.intro hi) (And.intro hi)

/-! ## Decimal blocks and their populations -/

/-- Split digits at a power of ten. For digit 0, removing leading zeros
may shrink the set of digits, so we use just the two forward inclusions. -/
lemma head_has {n d k : ℕ} (h : has (n / 10^k) d) : has n d := by
  induction k generalizing n with
  | zero => simpa using h
  | succ k ih =>
    by_cases hn : n = 0
    · simpa [hn] using h
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    exact (has_eq hn).mpr (Or.inr (ih h))

lemma tail_has {n d k : ℕ} (h : has (n % 10^k) d) : has n d := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one, has] at h
  | succ k ih =>
    by_cases hn : n = 0
    · simpa [hn] using h
    rw [pow_succ'] at h
    have hm : n % (10*10^k) ≠ 0 := by intro he; simp [he, has] at h
    rw [has_eq hm, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    exact (has_eq hn).mpr (h.imp_right ih)

lemma has_split (n k : ℕ) {d : ℕ} (hd : d ≠ 0) :
    has n d ↔ has (n/10^k) d ∨ has (n%10^k) d := by
  refine ⟨?_, fun h => h.elim head_has tail_has⟩
  induction k generalizing n with
  | zero => simp [Nat.mod_one, has]
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul,
      has_ne_zero (n := n % (10 * 10^k)) hd, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      has_ne_zero (n := n) hd]
    exact fun h => h.elim (fun a => .inr (.inl a)) fun a =>
      (ih _ a).imp_right Or.inr

lemma div_in {x a M : ℕ} (hm : 0 < M) (hl : a*M ≤ x) (hr : x < (a+1)*M) :
    x / M = a :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr hr))
    ((Nat.le_div_iff_mul_le hm).mpr hl)

lemma div_cat {x M : ℕ} (a : ℕ) (hx : x < M) :
    (a*M+x) / M = a := by
  rw [Nat.mul_comm a, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, add_zero]

lemma mod_cat {x M : ℕ} (a : ℕ) (hx : x < M) :
    (a*M+x) % M = x := by
  rw [Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

lemma has_cat {d x k : ℕ} (a : ℕ) (hd : d ≠ 0) (hx : x < 10^k) :
    has (a*10^k + x) d ↔ has a d ∨ has x d := by
  rw [has_split _ k hd, div_cat a hx, mod_cat a hx]

lemma has_head {a d k x : ℕ} (hl : a*10^k ≤ x) (hr : x < (a+1)*10^k) (h : has a d) :
    has x d := by
  apply head_has (k := k)
  rwa [div_in (by positivity) hl hr]

lemma digit_at {k n d : ℕ} (hd : d ≠ 0) (h : (n/10^k)%10 = d) : has n d :=
  head_has ((has_ne_zero hd).mpr (Or.inl h))

lemma has_append {d b : ℕ} (a : ℕ) (hd : d ≠ 0) (hb : b < 10) :
    has (a*10 + b) d ↔ b = d ∨ has a d := by
  rw [has_ne_zero hd, show (a*10+b)%10 = b by omega, show (a*10+b)/10 = a by omega]

lemma high_append {b : ℕ} (a : ℕ) (hb : b < 10) :
    high (a*10 + b) ↔ b = 1 ∨ high a := has_append a (by decide) hb

lemma high_head {a k x : ℕ} (hl : a*10^k ≤ x) (hr : x < (a+1)*10^k) (h : high a) :
    high x := has_head hl hr h

lemma num_congr {a b : ℕ} {P Q : ℕ → Prop}
    (h : ∀ i, a ≤ i → i < b → (P i ↔ Q i)) :
    num P a b = num Q a b :=
  le_antisymm (num_sub fun i l r => (h i l r).mp) (num_sub fun i l r => (h i l r).mpr)

lemma product_count (P Q : ℕ → Prop) (a b : ℕ) {M : ℕ} (hm : 0 < M) :
    num (fun x => P (x/M) ∧ Q (x%M)) (a*M) (b*M) = num P a b * num Q 0 M := by
  unfold num
  rw [← card_product]
  refine card_bij (fun x _ => (x/M,x%M)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨l,r,u,v⟩ := mem_where.mp hi
    exact mem_product.mpr ⟨mem_where.mpr ⟨(Nat.le_div_iff_mul_le hm).mpr l,
      (Nat.div_lt_iff_lt_mul hm).mpr r,u⟩, mem_where.mpr ⟨Nat.zero_le _,Nat.mod_lt _ hm,v⟩⟩
  · intro i hi j hj he
    obtain ⟨e,e'⟩ := Prod.mk.inj he
    exact (Nat.div_add_mod i M).symm.trans (by rw [e,e',Nat.div_add_mod])
  · rintro ⟨i,j⟩ h
    obtain ⟨l,r,u⟩ := mem_where.mp (mem_product.mp h).1
    obtain ⟨_,hj,v⟩ := mem_where.mp (mem_product.mp h).2
    have he := div_cat i hj
    have he' := mod_cat i hj
    refine ⟨i*M+j, mem_where.mpr ?_, Prod.ext he he'⟩
    rw [← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm, he, he']
    exact ⟨l,r,u,v⟩

lemma by_digits {P : ℕ → Prop} {a b K : ℕ} {Q : ℕ → ℕ → Prop}
    (h : ∀ i, a ≤ i → i < b → P i → ∃ d < 10, Q d i)
    (k : ∀ d < 10, num (Q d) a b ≤ K) : num P a b ≤ 10 * K := by
  let s (d : ℕ) := whereIn (Q d) a b
  have hyp : whereIn P a b ⊆ (range 10).biUnion s := by
    intro i hi
    obtain ⟨l,r,u⟩ := mem_where.mp hi
    obtain ⟨d,hd,hq⟩ := h i l r u
    exact mem_biUnion.mpr ⟨d,mem_range.mpr hd,mem_where.mpr ⟨l,r,hq⟩⟩
  refine (card_le_card hyp).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun i hi => k i (mem_range.mp hi))).trans (by simp)

def Avoid (S : Finset ℕ) (x : ℕ) := ∀ d ∈ S, ¬ has x d

lemma avoid_digits (S : Finset ℕ) (h : S ⊆ range 10) :
    num (fun d => d ∉ S) 0 10 = 10 - S.card := by
  have he : whereIn (fun d => d ∉ S) 0 10 = range 10 \ S := by
    ext d
    simp [mem_where]
  rw [num, he, card_sdiff_of_subset h, card_range]

lemma avoid_count {S : Finset ℕ} (hs : S ⊆ range 10) (hz : 0 ∉ S) (a b : ℕ) :
    num (Avoid S) (a*10) (b*10) = num (Avoid S) a b * (10 - S.card) := by
  rw [← avoid_digits _ hs, ← product_count _ _ _ _ (by decide : 0 < 10)]
  apply num_congr
  intro i _ _
  refine ⟨fun hi => ⟨fun d hd hh => hi d hd (head_has (k := 1) hh),fun hm => ?_⟩,
    fun ⟨u,v⟩ d hd hh => ?_⟩
  · exact hi _ hm ((has_ne_zero (fun he => hz (he ▸ hm))).mpr (Or.inl rfl))
  · exact ((has_ne_zero (fun he => hz (he ▸ hd))).mp hh).elim
      (fun he => v (he.symm ▸ hd)) (u d hd)

lemma avoid_scale {S : Finset ℕ} (hs : S ⊆ range 10) (hz : 0 ∉ S) (a b k : ℕ) :
    num (Avoid S) (a*10^k) (b*10^k) = num (Avoid S) a b * (10 - S.card)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ← mul_assoc b, avoid_count hs hz, ih,
      pow_succ, mul_assoc]

lemma avoid_pow {S : Finset ℕ} (hs : S ⊆ range 10) (hz : 0 ∉ S) (k : ℕ) :
    num (Avoid S) 0 (10^k) = (10-S.card)^k := by
  have ht : Avoid S 0 := by simp [Avoid,has]
  simpa only [zero_mul, one_mul,num_single (Avoid S) 0, if_pos ht] using
    avoid_scale hs hz 0 1 k

/-- Even when one of the missing digits is zero, only the integer 0
can escape the bound after removal of the final digit. -/
lemma avoid_bound {S : Finset ℕ} (hs : S ⊆ range 10) (hc : S.card ≤ 8) (k : ℕ) :
    num (Avoid S) 0 (10^k) + 1 ≤ 2*(10-S.card)^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have := num_bound (Avoid S) 0 1
    omega
  | succ k ih =>
    let P (x : ℕ) := Avoid S (x/10) ∧ x%10 ∉ S
    have hp : num P 0 (10^(k+1)) = num (Avoid S) 0 (10^k) * (10-S.card) := by
      rw [pow_succ, ← avoid_digits _ hs]
      exact product_count (Avoid S) (fun d => d ∉ S) 0 (10^k) (by decide : 0 < 10)
    have he : num (fun x => x = 0) 0 (10^(k+1)) ≤ 1 := by
      have em := num_bound (fun x => x = 0) 0 1
      exact (charge_inj Function.injective_id fun _ _ _ hx => ⟨by simp,by simp [hx],hx⟩).trans em
    have hu : num (Avoid S) 0 (10^(k+1)) ≤ num P 0 (10^(k+1)) + num (fun x => x = 0) 0 (10^(k+1)) := by
      apply num_sum
      intro x _ _ hx
      by_cases hz : x = 0
      · exact .inr hz
      exact .inl ⟨fun d hd hh => hx d hd (head_has (k := 1) hh),
        fun hv => hx _ hv ((has_eq hz).mpr (Or.inl rfl))⟩
    rw [pow_succ (10-S.card), ← mul_assoc]
    have h := Nat.mul_le_mul_right (10-S.card) ih
    rw [add_mul,one_mul] at h
    omega

lemma missing_one {d : ℕ} (hd : d < 10) (k : ℕ) :
    num (fun x => ¬ has x d) 0 (10^k) ≤ 2*9^k := by
  have h := avoid_bound (S := {d}) (singleton_subset_iff.mpr (mem_range.mpr hd))
    (by simp) k
  simp only [card_singleton,show 10-1 = 9 by decide] at h
  exact (num_sub (Q := Avoid {d}) (by simp [Avoid])).trans (Nat.le_of_succ_le h)

lemma missing_two {d : ℕ} (hd : d < 10) (hn : d ≠ 1) (k : ℕ) :
    num (fun x => ¬ high x ∧ ¬ has x d) 0 (10^k) ≤ 2*8^k := by
  have hc : ({d,1} : Finset ℕ).card = 2 := by simp [hn]
  have h := avoid_bound (S := {d,1}) (by simp [insert_subset_iff,hd]) (by omega) k
  rw [hc,show 10-2 = 8 by decide] at h
  refine (num_sub (Q := Avoid {d,1}) ?_).trans (Nat.le_of_succ_le h)
  intro x _ _ hx
  simp [Avoid,hx.1,hx.2]

lemma poor_count (k : ℕ) : num Poor 0 (10^k) ≤ 20*8^k := by
  rw [show 20*8^k = 10*(2*8^k) by ring]
  refine by_digits (Q := fun d x => ¬high x ∧ ¬has x d ∧ d ≠ 1) ?_ ?_
  · rintro i _ _ ⟨hl,hn⟩
    unfold rich at hn
    push Not at hn
    obtain ⟨d,hd,ht,hx⟩ := hn
    exact ⟨d,hd,hl,hx,ht⟩
  · intro d hd
    by_cases he : d = 1
    · rw [num_none.mpr (by exact fun _ _ _ hx => hx.2.2 he)]
      exact Nat.zero_le _
    exact (num_sub fun _ _ _ hx => ⟨hx.1,hx.2.1⟩).trans (missing_two hd he k)

/-! ## Ranks in the list without 1 -/

/-- Ranks in the ordered list of numbers lacking 1. -/
def Free (x : ℕ) := ¬ high x
noncomputable def slots (n : ℕ) := num Free 0 n

lemma free_split (a b : ℕ) :
    num high a b + num Free a b = b-a := by
  rw [← num_both (P := fun _ => True) (Q := high) (R := Free) (fun i _ _ => iff_of_true trivial (Classical.em _))
    (fun _ h k => k h), num_all (fun _ _ _ => trivial)]

lemma free_scale (a b k : ℕ) :
    num Free (a*10^k) (b*10^k) = num Free a b * 9^k := by
  have he : Avoid {1} = Free := by funext x; simp [Avoid,Free,high]
  have h := avoid_scale (S := {1}) (by simp) (by simp) a b k
  rwa [he,card_singleton,show 10-1 = 9 by decide] at h

lemma slots_scale (a k : ℕ) : slots (a*10^k) = slots a * 9^k := by
  simpa only [slots, zero_mul] using free_scale 0 a k

lemma free_zero : Free 0 := by unfold Free; decide

lemma free_block {a : ℕ} (ha : Free a) (k : ℕ) :
    num Free (a*10^k) ((a+1)*10^k) = 9^k := by
  rw [free_scale, num_single,if_pos ha,one_mul]

lemma slots_pow (k : ℕ) : slots (10^k) = 9^k := by
  simpa only [zero_mul,zero_add,one_mul,slots] using free_block free_zero k

lemma slots_mono : Monotone slots := fun _ _ h => num_mono _ le_rfl h

lemma slots_add {a b : ℕ} (h : a ≤ b) : slots b = slots a + num Free a b :=
  num_add Free (Nat.zero_le _) h

lemma slots_succ {a : ℕ} (ha : Free a) : slots (a+1) = slots a + 1 := by
  rw [slots_add (Nat.le_succ a), num_single, if_pos ha]

lemma slots_gap {a : ℕ} (ha : high a) : slots (a+1) = slots a := by
  rw [slots_add (Nat.le_succ a), num_single, if_neg (show ¬ Free a from fun hn => hn ha), add_zero]

lemma high_block {a : ℕ} (ha : Free a) (k : ℕ) :
    num high (a*10^k) ((a+1)*10^k) + 9^k = 10^k := by
  rw [← free_block ha, free_split, add_mul, one_mul, Nat.add_sub_cancel_left]

lemma last_two (k : ℕ) :
    num (fun x => ¬high x ∧ x%10 = 2) 0 (10^(k+1)) ≤ 9^k := by
  rw [← slots_pow]
  apply charge (fun i => i/10)
  · intro i _ hi hx
    rw [pow_succ] at hi
    exact ⟨Nat.zero_le _,by omega,fun h => hx.1 ((high_eq i).mpr (Or.inr h))⟩
  · intro i j _ _ hi _ _ hj he
    have := hi.2
    have := hj.2
    omega

def Thin (x : ℕ) := Free x ∧ ¬has x 2 ∧ ¬has x 9

lemma thin_count (k : ℕ) : num Thin 0 (10^k) = 7^k := by
  have he : Avoid {1,2,9} = Thin := by funext x; simp [Avoid, Thin, Free, high]
  rw [← he, avoid_pow (S := {1,2,9}) (by decide) (by decide), show 10-({1,2,9} : Finset ℕ).card = 7 by decide]

/-! ## The global error bound -/

/-- A prefix not rich enough to certify every high and not protected
by two consecutive all-high blocks. -/
def Waste (p : ℕ) := ¬ rich p ∧ (Free p ∨ Free (p-1))

lemma head_not_rich {x : ℕ} (h : ¬ rich x) : ¬ rich (x/10) :=
  fun h' => h fun d hd hn => head_has (k := 1) (h' d hd hn)

lemma free_head {x k : ℕ} (h : Free x) : Free (x/10^k) := fun he => h (head_has he)

lemma waste_count (k : ℕ) : num Waste 0 (10^k) ≤ 40*8^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (num_bound _ _ _).trans (by decide)
  | succ k ih =>
    let P (x : ℕ) := Waste x ∧ x%10 = 0
    let Q (x : ℕ) := Poor (x/10) ∧ True
    have hp : num P 0 (10^(k+1)) ≤ num Waste 0 (10^k) := by
      apply charge (fun x => x/10)
      · rintro x _ hr ⟨⟨hx,hu⟩,hz⟩
        rw [pow_succ] at hr
        refine ⟨Nat.zero_le _,by omega,head_not_rich hx,?_⟩
        rcases hu with h | h
        · exact Or.inl (free_head (k := 1) h)
        · right
          rw [show x/10-1 = (x-1)/10 by omega]
          exact free_head (k := 1) h
      · rintro i j _ _ ⟨_,hi⟩ _ _ ⟨_,hj⟩ he
        omega
    have hq : num Q 0 (10^(k+1)) ≤ 20*8^k * 10 := by
      have h := product_count Poor (fun _ => True) 0 (10^k) (by decide : 0 < 10)
      rw [zero_mul,← pow_succ,num_all (P := fun _ => True) (fun _ _ _ => trivial),Nat.sub_zero] at h
      exact h.le.trans (Nat.mul_le_mul_right _ (poor_count k))
    have hu : num Waste 0 (10^(k+1)) ≤ num P 0 (10^(k+1)) + num Q 0 (10^(k+1)) := by
      apply num_sum
      intro x _ _ hx
      by_cases hz : x%10 = 0
      · exact Or.inl ⟨hx,hz⟩
      refine Or.inr ⟨⟨?_,head_not_rich hx.1⟩,trivial⟩
      rcases hx.2 with h | h
      · exact free_head (k := 1) h
      · rw [show x/10 = (x-1)/10 by omega]
        exact free_head (k := 1) h
    rw [pow_succ 8]
    omega

lemma missing_block {p k d : ℕ} (hd : d < 10) :
    num (fun x => ¬ has x d) (p*10^k) ((p+1)*10^k) ≤ 2*9^k := by
  apply le_trans _ (missing_one hd k)
  apply charge (fun x => x%10^k)
  · exact fun _ _ _ hx => ⟨Nat.zero_le _,Nat.mod_lt _ (by positivity),fun ht => hx (tail_has ht)⟩
  · intro i j l r _ l' r' _ he
    have hi := div_in (by positivity) l r
    have hj := div_in (by positivity) l' r'
    exact (Nat.div_add_mod i _).symm.trans (by rw [he,hi,← hj,Nat.div_add_mod])

lemma miss_block (p k : ℕ) :
    num Miss (p*10^k) ((p+1)*10^k) ≤ 20*9^k := by
  rw [show 20*9^k = 10*(2*9^k) by ring]
  refine by_digits (Q := fun d x => ¬ has x d) ?_ (fun _ hd => missing_block hd)
  intro x _ _ hx
  by_contra! he
  exact hx.2 (full.record he)

lemma rich_block {p k : ℕ} (h : rich p) :
    num Miss (p*10^k) ((p+1)*10^k) = 0 := by
  apply num_none.mpr
  intro x l r hx
  apply hx.2
  apply full.record
  intro d hd
  rcases eq_or_ne d 1 with he | hn
  · subst d
    exact hx.1
  exact has_head l r (h d hd hn)

/-- A lock anywhere in the preceding block shields the entire current block. -/
lemma shield {p k : ℕ} (hp : high p) (hu : high (p-1))
    (hb : 400*(fee ((p-1)*10^k) (p*10^k)+1) ≤ 10^k) :
    num Miss (p*10^k) ((p+1)*10^k) = 0 := by
  have hp' : 0 < p := Nat.pos_of_ne_zero (fun he => free_zero (he ▸ hp))
  have he : p-1+1 = p := by omega
  have hh : ∀ x, (p-1)*10^k ≤ x → x < p*10^k → high x :=
    fun _ l r => high_head l (by rwa [he]) hu
  have hl : p*10^k - (p-1)*10^k = 10^k := by
    rw [← Nat.sub_mul,show p-(p-1) = 1 by omega, one_mul]
  obtain ⟨a,l,r,h⟩ := force_lock hh (hl.symm ▸ hb)
  apply num_none.mpr
  intro x hx hx' hm
  apply hm.2
  exact (h.through (r.le.trans hx) (fun z hz hz' =>
    if h' : z < p*10^k then hh z (l.trans hz.le) h'
    else high_head (le_of_not_gt h') (hz'.trans_lt hx') hp)).recd

lemma absorb_cell {k : ℕ} (hl : 800 ≤ 10^k) (hs : 128000*9^k ≤ 10^k) (p : ℕ) :
    8*num Miss (p*10^k) ((p+1)*10^k) ≤ fee ((p-1)*10^k) (p*10^k) +
      (8*10^k)*num Waste p (p+1) := by
  rw [num_single]
  by_cases hw : Waste p
  · rw [if_pos hw,mul_one]
    have h := miss_block p k
    omega
  rw [if_neg hw,mul_zero,add_zero]
  by_cases hr : rich p
  · rw [rich_block hr,mul_zero]
    exact Nat.zero_le _
  have hp : high p := Classical.byContradiction fun h => hw ⟨hr,Or.inl h⟩
  have hu : high (p-1) := Classical.byContradiction fun h => hw ⟨hr,Or.inr h⟩
  by_cases hb : 400*(fee ((p-1)*10^k) (p*10^k)+1) ≤ 10^k
  · rw [shield hp hu hb,mul_zero]
    exact Nat.zero_le _
  have := miss_block p k
  omega

lemma absorb_sum {k : ℕ} (hl : 800 ≤ 10^k) (hs : 128000*9^k ≤ 10^k) (p : ℕ) :
    8*num Miss 0 (p*10^k) ≤ fee 0 ((p-1)*10^k) + (8*10^k)*num Waste 0 p := by
  induction p with
  | zero =>
    rw [zero_mul,num_zero Miss le_rfl,mul_zero]
    exact Nat.zero_le _
  | succ p ih =>
    have h := absorb_cell hl hs p
    rw [num_add Miss (Nat.zero_le (p*10^k)) (Nat.mul_le_mul_right _ (Nat.le_succ p)),
      Nat.succ_sub_one,fee_add (Nat.zero_le ((p-1)*10^k)) (Nat.mul_le_mul_right _ (Nat.sub_le p 1)),
      num_add Waste (Nat.zero_le p) (Nat.le_succ p),Nat.mul_add,Nat.mul_add]
    simp only [Nat.succ_eq_add_one]
    omega

/-- The numerical constant is intentionally loose. The strict separation
of the growth rates 7, 8, 9 and 10 is what matters. -/
def budget : ℕ := 1000*10^128

lemma fee_bound (n : ℕ) : fee 0 (10^n) ≤ budget * 8^n := by
  have ht := fee_total (10^n)
  have hp := poor_count n
  by_cases hn : 128 ≤ n
  · have he : 10^(n-128)*10^128 = 10^n := by rw [← pow_add,Nat.sub_add_cancel hn]
    have h := absorb_sum (k := 128) (by decide +kernel) (by decide +kernel) (10^(n-128))
    have hm := fee_mono (Nat.le_refl 0) (Nat.mul_le_mul_right (10^128) (Nat.sub_le (10^(n-128)) 1))
    rw [he] at h hm
    have hw := (waste_count (n-128)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 128)))
    unfold budget
    omega
  have hm := (num_bound Miss 0 (10^n)).trans
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (le_of_not_ge hn)))
  have h8 : 0 < 8^n := by positivity
  unfold budget
  omega

/-! ## Weighted counts over complete blocks -/

lemma toll_cells {M K a b : ℕ} (ha : a ≤ b)
    (h : ∀ i, a ≤ i → i < b →
      toll (i*M) ((i+1)*M) + 22 ≤ (if Free i then K else 197) + 176*fee (i*M) ((i+1)*M)) :
    toll (a*M) (b*M) + 22*(b-a) ≤
      num Free a b * K + 197*num high a b + 176*fee (a*M) (b*M) := by
  induction b, ha using Nat.le_induction with
  | base =>
    unfold toll
    rw [num_zero Paid le_rfl, Nat.sub_self, mul_zero, add_zero]
    exact Nat.zero_le _
  | succ b hb ih =>
    have e := h b hb (Nat.lt_succ_self _)
    have u := ih fun i l r => h i l (r.trans (Nat.lt_succ_self _))
    have hv := Nat.mul_le_mul_right M hb
    have hw := Nat.mul_le_mul_right M (Nat.le_succ b)
    rw [toll_add hv hw,fee_add hv hw,num_add Free hb (Nat.le_succ b),
      num_add high hb (Nat.le_succ b),num_single,num_single,
      show b.succ-a = b-a+1 by omega, add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    simp only [Nat.succ_eq_add_one]
    by_cases hx : Free b
    · rw [if_pos hx] at e
      rw [if_pos hx, if_neg (show ¬ high b from hx), one_mul]
      omega
    rw [if_neg hx] at e
    rw [if_neg hx, if_pos (show high b from Classical.byContradiction hx),zero_mul]
    omega

lemma toll_block {p : ℕ} (hp : Free p) (k : ℕ) :
    toll (p*10^(k+2)) ((p+1)*10^(k+2)) + 22 ≤
      62*9^k + 176*fee (p*10^(k+2)) ((p+1)*10^(k+2)) := by
  induction k generalizing p with
  | zero =>
    have := toll_short (p*10^2) ((p+1)*10^2)
    have := high_block hp 2
    rw [Nat.zero_add]
    unfold fee
    omega
  | succ k ih =>
    have h : ∀ i, p*10 ≤ i → i < (p+1)*10 →
        toll (i*10^(k+2)) ((i+1)*10^(k+2)) + 22 ≤
          (if Free i then 62*9^k else 197) + 176*fee (i*10^(k+2)) ((i+1)*10^(k+2)) := by
      intro i _ _
      split
      · exact ih (by assumption)
      · have hi : high i := Classical.byContradiction (by assumption)
        have := toll_long (p := i*10^(k+2)) (q := (i+1)*10^(k+2))
          (fun x l r => high_head l r hi)
        unfold fee
        omega
    have t := toll_cells (a := p*10) (b := (p+1)*10) (by omega) h
    have f : num Free (p*10) ((p+1)*10) = 9 := free_block hp 1
    have g : num high (p*10) ((p+1)*10) + 9 = 10 := high_block hp 1
    rw [f,show (p+1)*10-p*10 = 10 by omega,mul_assoc p,mul_assoc (p+1),
      ← pow_succ' (10:ℕ)] at t
    rw [show k+1+2 = k+2+1 by omega,pow_succ 9]
    omega

lemma toll_initial (k : ℕ) :
    toll 0 (10^(k+2)) + 22 ≤ 62*9^k + 176*fee 0 (10^(k+2)) := by
  simpa only [zero_mul,zero_add,one_mul] using toll_block free_zero k

lemma vol_initial (k : ℕ) :
    vol 0 (10^(k+2)) ≤ 71*9^k + 176*fee 0 (10^(k+2)) := by
  have := vol_le (10^(k+2))
  have := toll_initial k
  have hl := last_two (k+1)
  rw [pow_succ 9, show k+1+1 = k+2 by rfl] at hl
  omega

/-! ## Upper and lower estimates for the lag -/

/-- The macro window begins immediately to the right of an enormous
run of integers all having leading digit 1. -/
def gate (m : ℕ) := 2*10^(m+10)
def roof (m : ℕ) := gate m + 10^(m+2)
def point (m x : ℕ) := gate m + x*10^m
def err (m : ℕ) := budget * 8^(m+11)
def Large (m : ℕ) := 10^30*err m < 9^m

lemma err_pos (m : ℕ) : 0 < err m := by unfold err budget; positivity

lemma roof_le (m : ℕ) : roof m < 10^(m+11) := by
  unfold roof gate
  rw [pow_add,pow_add,pow_add]
  have h : 0 < 10^m := by positivity
  omega

lemma error_fee {a b m : ℕ} (hb : b ≤ 10^(m+11)) : fee a b ≤ err m :=
  le_trans (fee_mono (Nat.zero_le _) hb) (fee_bound (m+11))

lemma error_poor {a b m : ℕ} (hb : b ≤ 10^(m+11)) : num Poor a b ≤ err m :=
  le_trans (num_mono _ (Nat.zero_le _) hb)
    ((poor_count _).trans (Nat.mul_le_mul_right _ (show 20 ≤ budget by decide +kernel)))

lemma gate_flat (m : ℕ) : gate m = 20000000000*10^m := by
  unfold gate
  rw [pow_add]
  ring

lemma gate_edge (m : ℕ) : gate m = 200000000*10^(m+2) := by
  rw [gate_flat,pow_add]
  ring

lemma roof_edge (m : ℕ) : roof m = (200000000+1)*10^(m+2) := by
  rw [roof,gate_edge,add_mul,one_mul]

lemma point_flat (m x : ℕ) : point m x = (20000000000+x)*10^m := by
  rw [point,gate_flat,add_mul]

lemma point_zero (m : ℕ) : point m 0 = gate m := by simp [point]

lemma point_hundred (m : ℕ) : point m 100 = roof m := by
  rw [point,roof,pow_add]
  ring

lemma point_mono (m : ℕ) : StrictMono (point m) := by
  intro a b hab
  unfold point
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab (by positivity)) _

lemma gate_run (m : ℕ) (x : ℕ) (l : 10^(m+10) ≤ x) (r : x < gate m) : high x :=
  high_head (a := 1) (by simpa only [one_mul] using l) r high_one

lemma gate_free (m : ℕ) : Free (gate m) := by
  unfold gate Free high
  rw [has_split _ (m+10) (by decide : (1:ℕ) ≠ 0), Nat.mul_div_cancel _ (by positivity),
    Nat.mul_mod_left,or_iff_not_imp_left]
  exact fun h => free_zero (h low_two)

lemma gate_slots (m : ℕ) : slots (gate m) = 9^(m+10) := by
  rw [gate,slots_scale,show slots 2 = 1 by
    rw [slots_gap (a := 1) high_one,slots_succ (a := 0) free_zero]
    simp [slots,num_zero Free le_rfl],one_mul]

lemma roof_slots (m : ℕ) : slots (roof m) = 9^(m+10) + 9^(m+2) := by
  rw [slots_add (show gate m ≤ roof m from Nat.le_add_right _ _),gate_slots,gate_edge,roof_edge]
  rw [free_block (by unfold Free; decide +kernel : Free 200000000)]

lemma gate_toll (m : ℕ) :
    toll 0 (roof m) ≤ 62*9^(m+8) + 175 + 62*9^m + 176*fee 0 (roof m) := by
  have h₁ := toll_initial (m+8)
  rw [show m+8+2 = m+10 by omega] at h₁
  have h₂ := toll_long (gate_run m)
  have h₃ := toll_block (by unfold Free; decide +kernel : Free 200000000) m
  rw [← gate_edge, ← roof_edge] at h₃
  have h : 10^(m+10) ≤ gate m := by unfold gate; omega
  have k : gate m ≤ roof m := Nat.le_add_right _ _
  rw [toll_add (Nat.zero_le _) k, toll_add (Nat.zero_le _) h,
    fee_add (Nat.zero_le _) k, fee_add (Nat.zero_le _) h]
  have hf : num Fault (stamp (10^(m+10))) (stamp (gate m)) ≤ fee (10^(m+10)) (gate m) :=
    Nat.le_add_left _ _
  omega

lemma nine_toll (x : ℕ) : 9*vol 0 (x*10) ≤ 9*toll 0 (x*10) + slots (x*10) := by
  have hm : num (fun z => ¬high z ∧ z%10 = 2) 0 (x*10) ≤ slots x := by
    apply charge (fun i => i/10)
    · intro i _ hi hx
      exact ⟨Nat.zero_le _,by omega,fun h => hx.1 ((high_eq i).mpr (Or.inr h))⟩
    · intro i j _ _ hi _ _ hj he
      have := hi.2
      have := hj.2
      omega
  have he : slots (x*10) = slots x * 9 := slots_scale x 1
  have := vol_le (x*10)
  omega

lemma vol_roof {m : ℕ} (h : Large m) : vol 0 (roof m) + err m < 9^(m+10) := by
  have ht := gate_toll m
  have hv : 9*vol 0 (roof m) ≤ 9*toll 0 (roof m) + slots (roof m) := by
    rw [roof_edge,pow_succ,← mul_assoc]
    exact nine_toll _
  rw [roof_slots,pow_add,pow_add] at hv
  rw [pow_add] at ht
  have hf : fee 0 (roof m) ≤ err m := error_fee (roof_le m).le
  have hp := err_pos m
  unfold Large at h
  rw [pow_add]
  omega

def Pure (x : ℕ) := Free x ∧ rich x

lemma spent {a b i : ℕ} :
    num (fun x => Pure x ∧ x ∈ terms i) a b ≤ num Low 0 i := by
  have h (x) (hx : Pure x ∧ x ∈ terms i) : ∃ j < i, hit j = x :=
    (mem_terms (rich_pos hx.1.2)).mp hx.2
  let f (x : ℕ) := if hx : Pure x ∧ x ∈ terms i then (h x hx).choose else 0
  have hf (x) (hx : Pure x ∧ x ∈ terms i) : f x < i ∧ hit (f x) = x := by
    simp only [f,dif_pos hx]
    exact (h x hx).choose_spec
  apply charge f
  · intro x _ _ hx
    exact ⟨Nat.zero_le _,(hf x hx).1,by unfold Low; rw [(hf x hx).2]; exact hx.1.1⟩
  · intro x y _ _ hx _ _ hy he
    exact (hf x hx).2.symm.trans ((congrArg hit he).trans (hf y hy).2)

lemma available {x i : ℕ} (h : num Low 0 i + num Poor 0 x < slots x) :
    ∃ y < x, Pure y ∧ y ∉ terms i := by
  by_contra! hn
  have h₁ := spent (a := 0) (b := x) (i := i)
  have hu : slots x ≤ num (fun y => Pure y ∧ y ∈ terms i) 0 x + num Poor 0 x := by
    apply num_sum
    intro y _ hy hf
    by_cases hr : rich y
    · exact Or.inl ⟨⟨hf,hr⟩,hn y hy ⟨hf,hr⟩⟩
    exact Or.inr ⟨hf,hr⟩
  omega

lemma before_vol (p : ℕ) : num Low 0 (stamp p) = vol 0 p := by rw [vol,stamp0]

lemma supply {m : ℕ} (h : Large m) {i : ℕ} (hi : i ≤ stamp (roof m)) :
    ∃ y < 10^(m+10), Pure y ∧ y ∉ terms i := by
  apply available
  have h₁ := num_mono Low (Nat.le_refl 0) hi
  rw [before_vol] at h₁
  have h₂ : num Poor 0 (10^(m+10)) ≤ err m :=
    error_poor (Nat.pow_le_pow_right (by decide) (by omega))
  rw [slots_pow]
  exact (Nat.add_le_add h₁ h₂).trans_lt (vol_roof h)

lemma non_high_small {m : ℕ} (h : Large m) {i : ℕ} (hi : i ≤ stamp (roof m))
    (hg : ¬high (gap i)) : hit i < 10^(m+10) := by
  obtain ⟨y,hy,he,hn⟩ := supply h hi
  exact lt_of_le_of_lt (le_rich (by have := rich_pos he.2; omega) hn he.2 hg) hy

lemma low_small {m : ℕ} (h : Large m) {i : ℕ} (hi : i ≤ stamp (roof m))
    (hl : Low i) : hit i < 10^(m+10) := non_high_small h hi (low_gap hl)

/-! ## The carry at the end of a high run -/

lemma unused_above {i x : ℕ} (h : Record (hit i)) (hx : hit i < x) :
    x ∉ terms (i+1) := by
  intro hm
  obtain ⟨j,hj,he⟩ := (mem_terms ((hit_pos i).trans hx)).mp hm
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with he' | hl
  · exact hx.ne (he' ▸ he)
  have ht := before (hl.trans_eq (h.index rfl))
  omega

/-- Launch after a run ending in ...1999. The request after jumping
over the first free number A is exactly 2. -/
structure Leap (A i : ℕ) : Prop where
  lock : Locked (A-1)
  time : i = stamp (A-1)
  left : hit i = A-1
  right : hit (i+1) = A+1
  recd : Record (A+1)
  request : gap (i+2) = 2
  small : hit (i+2) ≤ A
  drop : Low (i+2)

lemma Leap.used {A i x : ℕ} (h : Leap A i) (hx : 0 < x) (hl : x < A) (hh : high x) :
    x ∈ terms (i+1) := by
  rw [h.time]
  exact h.lock.used hx (by omega) hh

lemma leap {A : ℕ} (hl : Locked (A-1)) (hf : Free A) (ht : has A 2)
    (hz : A%10 = 0) : Leap A (stamp (A-1)) := by
  let i := stamp (A-1)
  have he : hit i = A-1 := hl.recd
  have hp := hit_pos i
  have hh : high (A+1) := high_of_unit (by omega)
  obtain ⟨htm,hr⟩ := hl.next (show A-1 < A+1 by omega) hh (by
    intro z l r
    rwa [show z = A by omega])
  have he' : hit (i+1) = A+1 := by change hit (stamp (A-1)+1) = _; rw [← htm]; exact hr
  have hg : gap (i+2) = 2 := by rw [gap_eq,he,he']; omega
  have hnu : A ∉ terms (i+2) := by
    intro hm
    rcases List.mem_cons.mp hm with hv | hv
    · change A = hit (i+1) at hv
      omega
    exact unused_above (i := i) (he.symm ▸ hl.recd) (by omega : hit i < A) hv
  have hu : hit (i+2) ≤ A := by
    apply le_choice (by omega) hnu
    intro d hd
    unfold has at hd
    rw [hg, show Nat.digits 10 2 = [2] by decide,List.mem_singleton] at hd
    exact hd.symm ▸ ht
  refine ⟨hl,rfl,he,he',hr,hg,hu,?_⟩
  intro hs
  rcases hu.eq_or_lt with hu | hu
  · exact hf (hu ▸ hs)
  have hpos := hit_pos (i+2)
  exact fresh (i+2) (term_mono (Nat.le_succ (i+1)) (hl.used (by omega) (by omega) hs))

lemma Leap.vol {A i : ℕ} (h : Leap A i) :
    1 ≤ DigitReturn.vol A (A+2) := by
  apply num_pos.mpr
  have he := h.recd.index h.right
  have hl := stamp_mono (show A ≤ A+1 by omega)
  have hr := stamp_lt h.recd (show A+1 < A+2 by omega)
  have hx := h.small
  refine ⟨i+2, by omega, ?_,h.drop⟩
  have hs := stamp_le (A+2)
  by_contra! he'
  rw [show stamp (A+2) = i+2 by omega] at hs
  omega

lemma free_push {p : ℕ} (hp : Free p) (k : ℕ) : Free (p*10^k) := by
  unfold Free high
  rw [has_split _ k (by decide : (1:ℕ) ≠ 0), Nat.mul_div_cancel _ (by positivity),Nat.mul_mod_left]
  exact fun h => h.elim hp free_zero

lemma launch {p k : ℕ} (hp : Free p)
    (h : 400*(fee ((p*10+1)*10^k) ((p*10+2)*10^k)+1) ≤ 10^k) :
    Leap ((p*10+2)*10^k) (stamp ((p*10+2)*10^k-1)) := by
  have hu : high (p*10+1) := high_of_unit (by omega)
  have hf : Free (p*10+2) := by
    unfold Free
    rw [high_append _ (by decide)]
    exact fun h => hp (h.resolve_left (by decide))
  have ht : has (p*10+2) 2 := (has_append _ (by decide) (by decide)).mpr (Or.inl rfl)
  have hz : 0 < k := by by_contra! he; rw [Nat.eq_zero_of_le_zero he,pow_zero] at h; omega
  refine leap ?_ (free_push hf k) ?_ ?_
  · apply force_end (p := (p*10+1)*10^k) _ _
    · exact fun x l r => high_head l r hu
    · rw [← Nat.sub_mul,show p*10+2-(p*10+1) = 1 by omega,one_mul]
      exact h
  · apply head_has (k := k)
    rwa [Nat.mul_div_cancel _ (by positivity)]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    rw [pow_succ,← mul_assoc,Nat.mul_mod_left]

lemma seed {p : ℕ} (hp : Free p) :
    1 ≤ vol (p*10000) ((p+1)*10000) + fee (p*10000) ((p+1)*10000) := by
  by_cases hh : fee (p*10000) ((p+1)*10000) = 0
  · have hf := fee_mono (show p*10000 ≤ (p*10+1)*10^3 by omega)
      (show (p*10+2)*10^3 ≤ (p+1)*10000 by omega)
    have hl := launch (k := 3) hp (by omega)
    have h := hl.vol
    exact le_trans h ((vol_mono (by omega) (by omega)).trans (Nat.le_add_right _ _))
  omega

lemma seeds (p : ℕ) : slots p ≤ vol 0 (p*10000) + fee 0 (p*10000) := by
  induction p with
  | zero => rw [slots,num_zero Free le_rfl]; exact Nat.zero_le _
  | succ p ih =>
    have h : p*10000 ≤ (p+1)*10000 := by omega
    rw [vol_add (Nat.zero_le _) h,fee_add (Nat.zero_le _) h]
    rcases Classical.em (high p) with hp | hp
    · rw [slots_gap hp]
      omega
    · rw [slots_succ hp]
      have := seed hp
      omega

lemma gate_lower (m : ℕ) : 9^(m+6) ≤ vol 0 (gate m) + err m := by
  have hs := seeds (10^(m+6))
  rw [slots_pow,show 10^(m+6)*10000 = 10^(m+10) by rw [pow_add,pow_add]; ring] at hs
  exact hs.trans (Nat.add_le_add (vol_mono le_rfl (by unfold gate; omega))
    (error_fee (Nat.pow_le_pow_right (by decide) (by omega))))

lemma pure_large {m i : ℕ} (h : Large m) (hi : stamp (gate m) ≤ i)
    (hx : Pure (hit i)) : 10^(m+2) ≤ hit i := by
  have hu : num Low 0 (stamp (gate m)) ≤ slots (hit i) :=
    charge_inj hit_inj fun _ _ hj ht =>
      ⟨Nat.zero_le _,low_order (hj.trans_le hi) ht hx.2,ht⟩
  rw [before_vol] at hu
  by_contra! hn
  have hr := slots_mono hn.le
  rw [slots_pow,pow_add] at hr
  have hw := gate_lower m
  rw [pow_add] at hw
  unfold Large at h
  omega

/-! ## Isolated high values and changes of prefix -/

/-- The two kinds of change between successive decimal prefixes. -/
def Rise (x : ℕ) := high x ∧ Free (x-1)
def Fall (x : ℕ) := Free x ∧ high (x-1)
def Entry (x : ℕ) := x%10 = 0 ∧ Rise (x/10)
def Exit (x : ℕ) := x%10 = 1 ∧ Fall (x/10)
def Skipped (x : ℕ) := Entry x ∧ Fall (x/10-1)
def Nine (x : ℕ) := Entry x ∧ ¬ Fall (x/10-1)
def Pulse (x : ℕ) := Exit x ∨ Nine x

lemma high_ne {x : ℕ} (h : x%10 ≠ 1) : high x ↔ high (x/10) :=
  (high_eq x).trans (or_iff_right h)

lemma high_pred {x : ℕ} (hz : x%10 = 0) :
    high (x-1) ↔ high (x/10-1) := by
  rw [high_ne (by omega : (x-1)%10 ≠ 1),show (x-1)/10 = x/10-1 by omega]

lemma rise_iff (x : ℕ) :
    Rise x ↔ Entry x ∨ (x%10 = 1 ∧ Free (x/10)) := by
  unfold Entry Rise Free
  by_cases hz : x%10 = 0
  · simp [hz,high_pred hz,high_ne (by omega : x%10 ≠ 1)]
  rw [high_eq x,high_eq (x-1),show (x-1)/10 = x/10 by omega]
  simp only [hz,false_and,false_or]
  constructor
  · rintro ⟨h,hn⟩
    have hh : ¬ high (x/10) := fun t => hn (.inr t)
    exact ⟨h.resolve_right hh,hh⟩
  · rintro ⟨h,hn⟩
    exact ⟨Or.inl h,fun t => hn (t.resolve_left (by omega))⟩

lemma fall_zero {x : ℕ} (hz : x%10 = 0) :
    Fall x ↔ Fall (x/10) := by
  rw [Fall,Free,high_ne (by omega : x%10 ≠ 1),high_pred hz]
  rfl

lemma change_pair {x : ℕ} (hf : Fall x) (hr : Rise (x+1)) : x%10 = 0 := by
  have h₁ := hf.1
  have h₂ := hf.2
  have h₃ := hr.1
  unfold Free at h₁
  rw [high_eq] at h₁ h₂ h₃
  by_contra hn
  rw [show (x-1)/10 = x/10 by omega] at h₂
  have hu : x%10 = 2 := by
    rcases h₂ with h | h
    · omega
    exact False.elim (h₁ (Or.inr h))
  rw [show (x+1)/10 = x/10 by omega] at h₃
  exact h₁ (Or.inr (h₃.resolve_left (by omega)))

lemma skipped_iff (x : ℕ) :
    Skipped x ↔ x%100 = 10 ∧ Fall (x/100) := by
  refine ⟨fun ⟨⟨hz,hr⟩,hf⟩ => ?_, fun ⟨hz,hf⟩ => ?_⟩
  · have hp : 0 < x/10 := Nat.pos_of_ne_zero (fun e => free_zero (e ▸ hr.1))
    have hv := change_pair hf (by rwa [Nat.sub_add_cancel hp])
    rw [fall_zero hv,show (x/10-1)/10 = x/100 by omega] at hf
    exact ⟨by omega,hf⟩
  · rw [← show (x/10-1)/10 = x/100 by omega,← fall_zero (by omega)] at hf
    exact ⟨⟨by omega,high_of_unit (by omega),hf.1⟩,hf⟩

lemma Entry.high {x : ℕ} (h : Entry x) : high x :=
  (high_eq x).mpr (.inr h.2.1)

lemma Exit.high {x : ℕ} (h : Exit x) : high x := high_of_unit h.1

lemma Pulse.high {x : ℕ} (h : Pulse x) : high x := h.elim Exit.high fun t => t.1.high

structure HighStep (x y : ℕ) : Prop where
  lt : x < y
  left : high x
  right : high y
  skip : ∀ u, x < u → u < y → Free u

namespace HighStep

variable {x y : ℕ} (h : HighStep x y)
include h

lemma prev {z : ℕ} (hz : high z) (hr : z < y)
    (ht : ∀ u, z < u → u < y → Free u) : x = z :=
  le_antisymm (le_of_not_gt fun t => ht x t h.lt h.left)
    (le_of_not_gt fun t => h.skip z t hr hz)

lemma entry (hy : 10 ≤ y) (e : Entry y) : x = y-9 := by
  have hz := e.1
  apply h.prev (high_of_unit (by omega)) (by omega)
  intro u l r
  unfold Free
  rw [high_ne (by omega : u%10 ≠ 1),show u/10 = y/10-1 by omega]
  exact e.2.2

lemma exit (hy : 10 ≤ y) (e : Exit y) : x = y-2 := by
  have hz := e.1
  have ht : high (y-2) := by
    rw [high_ne (by omega : (y-2)%10 ≠ 1),show (y-2)/10 = y/10-1 by omega]
    exact e.2.2
  apply h.prev ht (by omega)
  intro u l r
  unfold Free
  rw [high_ne (by omega : u%10 ≠ 1),show u/10 = y/10 by omega]
  exact e.2.1

lemma regular (hy : 10 ≤ y) (hz : y%10 = 1) (hu : Free (y/10))
    (ht : Free (y/10-1)) : x = y-10 := by
  apply h.prev (high_of_unit (by omega)) (by omega)
  intro u l r
  unfold Free
  rw [high_ne (by omega : u%10 ≠ 1)]
  rcases (show u/10 = y/10 ∨ u/10 = y/10-1 by omega) with he | he
  · rw [he]
    exact hu
  rw [he]
  exact ht

lemma raw (hy : 10 ≤ y) (hn : ¬high (y-x)) : Entry y ∨ Exit y := by
  have hl := h.lt
  have he : x+1 < y := by
    by_contra! hw
    rw [show y-x = 1 by omega] at hn
    exact hn high_one
  have hf := h.skip (y-1) (by omega) (by omega)
  by_cases hz : y%10 = 0
  · left
    exact ⟨hz,(high_ne (by omega)).mp h.right, fun hu => hf ((high_pred hz).mpr hu)⟩
  have hp : Free (y/10) := by
    have := free_head (k := 1) hf
    rw [pow_one,show (y-1)/10 = y/10 by omega] at this
    exact this
  have hd := ((high_eq _).mp h.right).resolve_right hp
  right
  refine ⟨hd,hp,?_⟩
  by_contra hw
  have hu := h.regular hy hd hp hw
  rw [show y-x = 10 by omega] at hn
  exact hn (by decide +kernel)

lemma exit_prev (hy : 10 ≤ y) (e : Exit y) : ¬ (Entry x ∨ Exit x) := by
  have := h.exit hy e
  have := e.1
  exact fun t => t.elim (fun k => by have := k.1; omega) (fun k => by have := k.1; omega)

lemma entry_prev (hy : 10 ≤ y) (e : Entry y) :
    ¬ Entry x ∧ (Exit x ↔ Fall (y/10-1)) := by
  have := h.entry hy e
  have := e.1
  refine ⟨fun k => by have := k.1; omega,?_⟩
  rw [Exit,show x/10 = y/10-1 by omega,and_iff_right (by omega : x%10 = 1)]

end HighStep

/-! ## Local dynamics and the correction for adjacent requests -/

lemma mixed {m u v : ℕ} (hu : gate m ≤ u) (hu' : u < roof m)
    (hv : 10^(m+2) ≤ v) (hv' : v < 10^(m+10)) : high (u-v) := by
  apply gate_run m
  · unfold gate at hu
    omega
  unfold roof at hu'
  unfold gate at *
  omega

structure Window (m p q : ℕ) : Prop where
  big : Large m
  left : gate m ≤ p
  right : q ≤ roof m
  clear : fee p q = 0

namespace Window

variable {m p q : ℕ} (h : Window m p q)
include h

lemma sound : ∀ i, stamp p ≤ i → i < stamp q → ¬Fault i := (fee_clean h.clear).2

lemma pure {i : ℕ} (l : stamp p ≤ i) (r : i < stamp q) (hi : Low i) :
    Pure (hit i) := ⟨hi,sound_low (h.sound i l r) hi⟩

lemma record {i : ℕ} (l : stamp p ≤ i) (r : i < stamp q) (hi : High i) :
    Record (hit i) := sound_high (h.sound i l r) hi

lemma above {i : ℕ} (l : stamp p ≤ i) (r : i < stamp q) (hi : High i) :
    gate m ≤ hit i := h.left.trans (after l (h.record l r hi))

lemma far {i : ℕ} (l : stamp p ≤ i) (r : i < stamp q) (hi : High i) :
    10 ≤ hit i := by
  have ha := h.above l r hi
  rw [gate_flat] at ha
  have h₁ : 0 < 10^m := by positivity
  omega

lemma low_of_gap {i : ℕ} (l : stamp p ≤ i) (r : i < stamp q) (hi : ¬high (gap i)) :
    Low i := by
  have hu := non_high_small h.big (r.le.trans (stamp_mono h.right)) hi
  intro hh
  have ht := h.above l r hh
  unfold gate at ht
  omega

lemma cross {i j : ℕ} (li : stamp p ≤ i) (ri : i < stamp q) (lj : stamp p ≤ j)
    (rj : j < stamp q) (hi : High i) (hj : Low j) : high (hit i - hit j) ∧ hit j < hit i := by
  have ha := h.above li ri hi
  have hb := low_small h.big (rj.le.trans (stamp_mono h.right)) hj
  have hc := pure_large h.big ((stamp_mono h.left).trans lj) (h.pure lj rj hj)
  exact ⟨mixed ha ((before ri).trans_le h.right) hc hb, by unfold gate at ha; omega⟩

lemma cross_hl {i : ℕ} (l : stamp p ≤ i) (r : i+1 < stamp q) (hi : High i)
    (hj : Low (i+1)) : High (i+2) := by
  obtain ⟨hc,ht⟩ := h.cross l (by omega) (by omega) r hi hj
  apply carry_digit (d := 1)
  rw [gap_eq,Nat.sub_eq_zero_of_le ht.le,zero_add]
  exact hc

lemma cross_lh {i : ℕ} (l : stamp p ≤ i) (r : i+1 < stamp q) (hi : Low i)
    (hj : High (i+1)) : High (i+2) := by
  obtain ⟨hc,ht⟩ := h.cross (by omega) r l (by omega) hj hi
  apply carry_digit (d := 1)
  rw [gap_eq,Nat.sub_eq_zero_of_le ht.le,add_zero]
  exact hc

lemma steps {i j : ℕ} (l : stamp p ≤ i) (hij : i < j) (r : j < stamp q)
    (hi : High i) (hj : High j) (hg : ∀ t, i < t → t < j → Low t) :
    HighStep (hit i) (hit j) := by
  have he := h.record l (by omega) hi
  have he' := h.record (by omega) r hj
  refine ⟨before (hij.trans_eq (he'.index rfl)),hi,hj,?_⟩
  intro x hx hx' hh
  have hr := (fee_clean h.clear).1 x ((after l he).trans hx.le) (hx'.trans (before r)) hh
  have hl := (he.index rfl).trans_lt (stamp_lt he hx)
  have hu := (stamp_lt hr hx').trans_eq (he'.index rfl).symm
  apply hg _ hl hu
  unfold high
  rw [hr]
  exact hh

end Window

namespace Window

variable {m p q : ℕ} (h : Window m p q)
include h

lemma before_low {i : ℕ} (l : stamp p+3 ≤ i) (r : i < stamp q) (hl : Low i) :
    High (i-1) := by
  have he (j : ℕ) (hj : stamp p+2 ≤ j) (hj' : j < stamp q)
      (h₁ : Low (j-1)) (h₂ : Low j) : Low (j-2) := by
    intro hu
    have ha := h.cross_hl (i := j-2) (by omega) (by omega) hu
      (by rwa [show j-2+1 = j-1 by omega])
    rw [show j-2+2 = j by omega] at ha
    exact h₂ ha
  by_contra hu
  have hv := he i (by omega) r hu hl
  have hw := he (i-1) (by omega) (by omega) hv hu
  apply (clean_of_sound h.sound).no_four (i := i-3) (by omega) (by omega) hw
  · rwa [show i-3+1 = i-2 by omega]
  · rwa [show i-3+2 = i-1 by omega]
  · rwa [show i-3+3 = i by omega]

lemma request {i : ℕ} (l : stamp p+1 ≤ i) (r : i < stamp q)
    (h₁ : High (i-1)) (h₂ : High i) :
    HighStep (hit (i-1)) (hit i) ∧ gap (i+1) = hit i - hit (i-1) := by
  have hs := h.steps (i := i-1) (by omega) (by omega) r h₁ h₂ (by intros; omega)
  have he := gap_eq (i-1)
  rw [show i-1+1 = i by omega,show i-1+2 = i+1 by omega,
    Nat.sub_eq_zero_of_le hs.lt.le,add_zero] at he
  exact ⟨hs,he⟩

lemma raw {i : ℕ} (l : stamp p+1 ≤ i) (r : i < stamp q) (hi : High i)
    (hl : Low (i+1)) :
    High (i-1) ∧ (Entry (hit i) ∨ Exit (hit i)) := by
  have hx : High (i-1) := by
    by_contra hn
    have h₀ := h.cross_lh (i := i-1) (by omega) (by omega) hn (by rwa [Nat.sub_add_cancel (by omega)])
    rw [show i-1+2 = i+1 by omega] at h₀
    exact hl h₀
  obtain ⟨hs,he⟩ := h.request l r hx hi
  have hn := low_gap hl
  rw [he] at hn
  exact ⟨hx,hs.raw (h.far (by omega) r hi) hn⟩

lemma marked {i : ℕ} (l : stamp p+4 ≤ i) (r : i < stamp q) (ht : Pulse (hit i)) :
    gap (i+1) = if Exit (hit i) then 2 else 9 := by
  have hi : High i := ht.high
  have hy := h.far (by omega) r hi
  have hx : High (i-1) := by
    by_contra! hn
    have hh : High (i-2) := h.before_low (i := i-1) (by omega) (by omega) hn
    have hs := h.steps (i := i-2) (by omega) (by omega) r hh hi (by
      intro t hl hr
      rwa [show t = i-1 by omega])
    have hr := (h.raw (i := i-2) (by omega) (by omega) hh
      (by rwa [show i-2+1 = i-1 by omega])).2
    rcases ht with he | he
    · exact hs.exit_prev hy he hr
    obtain ⟨hn',hf⟩ := hs.entry_prev hy he.1
    exact he.2 (hf.mp (hr.resolve_left hn'))
  obtain ⟨hs,he⟩ := h.request (by omega) r hx hi
  rw [he]
  split
  next he => have := hs.exit hy he; omega
  next hn => have := hs.entry hy (ht.resolve_left hn).1; omega

lemma marked_low {i : ℕ} (l : stamp p+4 ≤ i) (r : i+1 < stamp q)
    (ht : Pulse (hit i)) : Low (i+1) := by
  apply h.low_of_gap (by omega) r
  rw [h.marked l (by omega) ht]
  split <;> decide +kernel

lemma pulse_of_low {i : ℕ} (l : stamp p+5 ≤ i) (r : i+1 < stamp q)
    (hl : Low (i+1)) : Pulse (hit i) := by
  have hi : High i := by simpa using h.before_low (i := i+1) (by omega) r hl
  obtain ⟨hx,he|he⟩ := h.raw (by omega) (by omega) hi hl
  · right
    refine ⟨he,fun hf => ?_⟩
    have hs := (h.request (i := i) (by omega) (by omega) hx hi).1
    have ht := (hs.entry_prev (h.far (by omega) (by omega) hi) he).2.mpr hf
    have hn := h.marked_low (i := i-1) (by omega) (by omega) (Or.inl ht)
    rw [Nat.sub_add_cancel (by omega)] at hn
    exact hn hi
  · exact Or.inl he

end Window

/-! ## Counting low requests with explicit errors -/

lemma trim_count (P : ℕ → Prop) (a b l r : ℕ) :
    num P a b ≤ num P (a+l) (b-r) + (l+r) := by
  by_cases h : a+l ≤ b-r
  · rw [num_add P (Nat.le_add_right a l) (by omega : a+l ≤ b),
      num_add P h (Nat.sub_le b r)]
    have := num_bound P a (a+l)
    have := num_bound P (b-r) b
    omega
  · have := num_bound P a b
    omega

namespace Window

variable {m p q : ℕ} (h : Window m p q)
include h

lemma witness {P T : ℕ → Prop} (hp : ∀ x, P x → high x)
    (ht : ∀ i, stamp p+4 ≤ i → i+1 < stamp q → P (hit i) → T (i+1)) :
    num P p q ≤ num T (stamp p) (stamp q) + 5 := by
  let U (i : ℕ) := P (hit i)
  have hn : num P p q ≤ num U (stamp p) (stamp q) := by
    apply charge stamp
    · intro x l r hx
      have hr := (fee_clean h.clear).1 x l r (hp _ hx)
      exact ⟨stamp_mono l,stamp_lt hr r,by unfold U; rwa [hr]⟩
    · intro x y l r hx l' r' hy e
      have hr := (fee_clean h.clear).1 x l r (hp _ hx)
      have hr' := (fee_clean h.clear).1 y l' r' (hp _ hy)
      unfold Record at hr
      rwa [e,hr',eq_comm] at hr
  apply (hn.trans (trim_count U _ _ 4 1)).trans
  refine Nat.add_le_add ?_ le_rfl
  apply charge_inj (f := fun i => i+1) (by intro i j he; exact Nat.succ.inj he)
  exact fun i l r hi => ⟨by omega,by omega,ht i l (by omega) hi⟩

lemma lower : num Pulse p q ≤ vol p q + 5 :=
  h.witness (T := Low) (fun _ => Pulse.high) (fun _ => h.marked_low)

lemma upper : vol p q ≤ num Pulse p q + 6 := by
  apply (trim_count Low (stamp p) (stamp q) 6 0).trans
  refine Nat.add_le_add ?_ le_rfl
  apply charge (fun i => hit (i-1))
  · intro i l r hi
    have hu := h.pulse_of_low (i := i-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
    have hl : stamp p ≤ i-1 := by omega
    have hr : i-1 < stamp q := by omega
    exact ⟨after hl (h.record hl hr hu.high),before hr,hu⟩
  · intro i j l _ _ l' _ _ he
    have := hit_inj he
    omega

end Window

/-- A crude bound used only on single integers with nonzero fee. -/
lemma vol_crude (p q : ℕ) : vol p q ≤ 3 + 3*(q-p) + 7*fee p q := by
  have h : vol p q ≤ 3 + 3*num High (stamp p) (stamp q) + 4*num Fault (stamp p) (stamp q) := by
    refine cut 3 3 1 one_cost ?_
    intro a b _ _ hf
    refine cut_const 3 0 (fun t ht => ?_) ?_
    · rw [num_single,if_neg (show ¬Low t from fun h => h ht)]
    intro i j hi hj hh
    have hl : j ≤ i+3 := by
      by_contra! he
      exact (clean_of_sound hf).no_four hi (he.trans_le hj)
        (hh i le_rfl (by omega)) (hh _ (by omega) (by omega))
        (hh _ (by omega) (by omega)) (hh _ (by omega) he)
    exact (num_bound _ _ _).trans (by omega)
  have := high_records (p := p) (q := q)
  have := num_bound high p q
  unfold fee
  omega

lemma fee_atom {p q : ℕ} (h : 0 < fee p q) :
    ∃ x, p ≤ x ∧ x < q ∧ 0 < fee x (x+1) := by
  have hp : p ≤ q := by
    by_contra! he
    unfold fee at h
    rw [num_zero Miss he.le,num_zero Fault (stamp_mono he.le)] at h
    omega
  induction q, hp using Nat.le_induction with
  | base =>
    unfold fee at h
    rw [num_zero Miss le_rfl,num_zero Fault le_rfl] at h
    omega
  | succ q hq ih =>
    by_cases hu : 0 < fee q (q+1)
    · exact ⟨q,hq,Nat.lt_succ_self q,hu⟩
    rw [fee_add hq (Nat.le_succ q),Nat.succ_eq_add_one] at h
    obtain ⟨x,l,r,hx⟩ := ih (by omega)
    exact ⟨x,l,by omega,hx⟩

def Folds (F : ℕ → ℕ → ℕ) := ∀ {a b c : ℕ}, a ≤ b → b ≤ c → F a c = F a b + F b c

lemma spread {F G : ℕ → ℕ → ℕ} {p q : ℕ} (f : Folds F) (g : Folds G)
    (one : ∀ i, F i (i+1) ≤ 6 + 7*fee i (i+1))
    (h : ∀ a b, p ≤ a → b ≤ q → fee a b = 0 → F a b ≤ G a b + 6) :
    F p q ≤ G p q + 6 + 19*fee p q := by
  induction he : fee p q using Nat.strong_induction_on generalizing p q with
  | h n ih =>
    by_cases hn : n = 0
    · exact (h p q le_rfl le_rfl (he.trans hn)).trans (Nat.le_add_right _ _)
    obtain ⟨x,l,r,hx⟩ := fee_atom (by omega : 0 < fee p q)
    have h₀ := fee_add l r.le
    rw [fee_add (Nat.le_succ x) r] at h₀
    rw [Nat.succ_eq_add_one] at h₀
    have h₁ := ih (fee p x) (by omega) (p := p) (q := x)
      (fun _ _ ha hb => h _ _ ha (hb.trans r.le)) rfl
    have h₂ := ih (fee (x+1) q) (by omega) (p := x+1) (q := q)
      (fun _ _ ha hb => h _ _ (by omega) hb) rfl
    have := one x
    rw [f l r.le, g l r.le, f (Nat.le_succ x) r, g (Nat.le_succ x) r, Nat.succ_eq_add_one]
    omega

lemma num_folds (P : ℕ → Prop) : Folds (num P) := fun h k => num_add P h k
lemma vol_folds : Folds vol := fun h k => vol_add h k

lemma unit_num (P : ℕ → Prop) (i : ℕ) : num P i (i+1) ≤ 6 + 7*fee i (i+1) :=
  (num_bound _ _ _).trans (by omega)

structure Region (m p q : ℕ) : Prop where
  big : Large m
  left : gate m ≤ p
  right : q ≤ roof m

def Ask (d i : ℕ) := Pure (hit i) ∧ gap i = d
def Mark (d x : ℕ) := if d = 2 then Exit x else Nine x

namespace Region

variable {m p q : ℕ} (h : Region m p q)
include h

lemma lower : num Pulse p q ≤ vol p q + 6 + 19*fee p q := by
  refine spread (num_folds _) vol_folds (unit_num _) ?_
  intro a b l r hf
  have hw : Window m a b := ⟨h.big,h.left.trans l,r.trans h.right,hf⟩
  exact hw.lower.trans (by omega)

lemma upper : vol p q ≤ num Pulse p q + 6 + 19*fee p q := by
  refine spread vol_folds (num_folds _) (fun i => (vol_crude i (i+1)).trans (by omega)) ?_
  intro a b l r hf
  exact (show Window m a b from ⟨h.big,h.left.trans l,r.trans h.right,hf⟩).upper

lemma asks {d : ℕ} (hd : d = 2 ∨ d = 9) :
    num (Mark d) p q ≤ num (Ask d) (stamp p) (stamp q) + 6 + 19*fee p q := by
  have hg : Folds (fun a b => num (Ask d) (stamp a) (stamp b)) :=
    fun l r => num_add _ (stamp_mono l) (stamp_mono r)
  refine spread (num_folds _) hg (unit_num _) ?_
  intro a b l r hf
  have hw : Window m a b := ⟨h.big,h.left.trans l,r.trans h.right,hf⟩
  have ht : ∀ x, Mark d x → Pulse x := by
    intro x hx
    unfold Mark at hx
    split at hx
    · exact Or.inl hx
    exact Or.inr hx
  apply le_trans _ (show num (Ask d) (stamp a) (stamp b) + 5 ≤
    num (Ask d) (stamp a) (stamp b) + 6 by omega)
  apply hw.witness (fun _ h₀ => (ht _ h₀).high)
  intro i hi hi' hm
  have hp := ht _ hm
  refine ⟨hw.pure (by omega) hi' (hw.marked_low hi hi' hp),?_⟩
  rw [hw.marked hi (by omega) hp]
  rcases hd with rfl | rfl
  · rw [if_pos (show Exit (hit i) from hm)]
  · rw [if_neg (show ¬ Exit (hit i) by
      intro he
      have hn : Nine (hit i) := hm
      have := he.1
      have := hn.1.1
      omega)]

end Region

/-! ## The density of effective requests -/

lemma digit_column (P : ℕ → Prop) (a b : ℕ) {j M : ℕ} (hj : j < M) :
    num (fun x => x%M = j ∧ P (x/M)) (a*M) (b*M) = num P a b := by
  have hc : whereIn (fun x => x = j) 0 M = {j} := by
    ext x
    simp [mem_where]
    exact fun he => he.symm ▸ hj
  have hn : num (fun x => x = j) 0 M = 1 := by rw [num,hc,card_singleton]
  have h := product_count P (fun x => x = j) a b (by omega : 0 < M)
  rw [hn,mul_one] at h
  exact (num_congr (fun _ _ _ => and_comm)).trans h

lemma count_entry (a b : ℕ) : num Entry (a*10) (b*10) = num Rise a b :=
  digit_column Rise a b (by decide : 0 < 10)

lemma count_exit (a b : ℕ) : num Exit (a*10) (b*10) = num Fall a b :=
  digit_column Fall a b (by decide : 1 < 10)

lemma count_skipped (a b : ℕ) : num Skipped (a*100) (b*100) = num Fall a b :=
  (num_congr fun x _ _ => skipped_iff x).trans
    (digit_column Fall a b (by decide : 10 < 100))

lemma count_rise (a b : ℕ) :
    num Rise (a*10) (b*10) = num Rise a b + num Free a b := by
  rw [← count_entry a b, ← digit_column Free a b (by decide : 1 < 10)]
  apply num_both (fun x _ _ => rise_iff x)
  intro x h₁ h₂
  have := h₁.1
  have := h₂.1
  omega

lemma count_change {a b : ℕ} (h : a ≤ b) :
    num Rise a b + (if high (a-1) then 1 else 0) =
    num Fall a b + (if high (b-1) then 1 else 0) := by
  induction b, h using Nat.le_induction with
  | base => rw [num_zero Rise le_rfl,num_zero Fall le_rfl]
  | succ b hb ih =>
    rw [num_add Rise hb (Nat.le_succ b),num_add Fall hb (Nat.le_succ b),
      num_single,num_single,Nat.succ_sub_one]
    unfold Rise Fall Free at ih ⊢
    by_cases h : high b <;> by_cases k : high (b-1) <;> simp [h,k] at ih ⊢ <;> omega

lemma count_nine (a b : ℕ) :
    num Entry a b = num Nine a b + num Skipped a b := by
  refine num_both ?_ (fun _ h k => h.2 k.2)
  intro x _ _
  unfold Nine Skipped
  tauto

lemma count_pulse (a b : ℕ) :
    num Pulse a b = num Exit a b + num Nine a b := by
  apply num_both (fun _ _ _ => Iff.rfl)
  intro x hx hy
  have := hx.1
  have := hy.1.1
  omega

lemma scaled_rise (a b k : ℕ) :
    8*num Rise (a*10^k) (b*10^k) + num Free a b =
    8*num Rise a b + num Free a b * 9^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc b,count_rise,free_scale,pow_succ 9,← mul_assoc]
    omega

def Near (u v e : ℕ) := u ≤ v + e ∧ v ≤ u + e

lemma transitions {a b : ℕ} (h : a ≤ b) : Near (num Rise a b) (num Fall a b) 1 := by
  have := count_change h
  unfold Near
  split_ifs at this <;> omega

/-- In a block extended by two digits, exactly one family of entries
is suppressed: those following an exit with no intervening high. -/
lemma nine_density {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    Near (num Nine (a*10^(k+2)) (b*10^(k+2))) (num Free a b * 9^k) 1 := by
  have hn := count_nine (a*10^(k+2)) (b*10^(k+2))
  have hs : num Skipped (a*10^(k+2)) (b*10^(k+2)) = num Fall (a*10^k) (b*10^k) := by
    rw [pow_add,← mul_assoc,← mul_assoc b]
    exact count_skipped _ _
  rw [hs] at hn
  have he : num Entry (a*10^(k+2)) (b*10^(k+2)) =
      num Rise (a*10^k) (b*10^k) + num Free a b * 9^k := by
    rw [pow_succ,← mul_assoc,← mul_assoc b,count_entry,pow_succ,
      ← mul_assoc,← mul_assoc b,count_rise,free_scale]
  have hu := transitions (Nat.mul_le_mul_right (10^k) h)
  unfold Near at *
  omega

lemma exit_density {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    Near (8*num Exit (a*10^(k+2)) (b*10^(k+2)) + num Free a b)
      (8*num Rise a b + 9*(num Free a b * 9^k)) 8 := by
  have hn := transitions (Nat.mul_le_mul_right (10^(k+1)) h)
  have hu := scaled_rise a b (k+1)
  rw [pow_succ 9,← mul_assoc] at hu
  rw [pow_succ,← mul_assoc,← mul_assoc b,count_exit]
  unfold Near at *
  omega

lemma mark_density {a b d : ℕ} (h : a ≤ b) (hd : d = 2 ∨ d = 9) (k : ℕ) :
    num Free a b * 9^k ≤ num (Mark d) (a*10^(k+2)) (b*10^(k+2)) + (b-a+1) := by
  have hu := num_bound Free a b
  rcases hd with rfl | rfl
  · change _ ≤ num Exit _ _ + _
    have := (exit_density h k).2
    omega
  · change _ ≤ num Nine _ _ + _
    have := (nine_density h k).2
    omega

lemma pulse_density {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    Near (648*num Pulse (a*10^(k+2)) (b*10^(k+2)))
      (17*(num Free a b * 9^(k+2))) (2000*(b-a+1)) := by
  have hn := nine_density h k
  have he := exit_density h k
  have := num_bound Rise a b
  have := num_bound Free a b
  rw [count_pulse,pow_add 9,← mul_assoc (num Free a b)]
  unfold Near at *
  omega

lemma scaled_density {a b k : ℕ} (h : a ≤ b) (hk : 2 ≤ k) :
    Near (648*num Pulse (a*10^k) (b*10^k))
      (17*(num Free a b * 9^k)) (2000*(b-a+1)) := by
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le hk
  rw [he,add_comm 2 t]
  exact pulse_density h _

/-! ## Locating low outputs by rank -/

lemma translated {P Q : ℕ → Prop} {a b : ℕ}
    (h : ∀ i, i < b → (P (a+i) ↔ Q i)) : num P a (a+b) = num Q 0 b := by
  apply le_antisymm
  · apply charge (fun x => x-a)
    · intro x l r hx
      exact ⟨Nat.zero_le _,by omega,(h _ (by omega)).mp (by rwa [Nat.add_sub_of_le l])⟩
    · intro x y l _ _ l' _ _ e
      omega
  · apply charge (fun x => a+x)
    · intro x _ r hx
      exact ⟨by omega,by omega,(h _ r).mpr hx⟩
    · intro x y _ _ _ _ _ _ e
      omega

lemma head_point {d x : ℕ} (hx : x < 100) (hd : d ≠ 0) (ht : d ≠ 2) :
    has (20000000000+x) d ↔ has x d := by
  have he : ¬has 2 d := by
    unfold has
    rw [show Nat.digits 10 2 = [2] by decide,List.mem_singleton]
    exact ht
  exact (has_cat (k := 10) 2 hd (by omega : x < 10^10)).trans (or_iff_right he)

lemma point_free {x : ℕ} (hx : x < 100) (hf : Free x) :
    Free (20000000000+x) := fun h => hf ((head_point hx (by decide) (by decide)).mp h)

lemma gate_rank {x : ℕ} (hx : x ≤ 100) :
    num Free 20000000000 (20000000000+x) = slots x := by
  apply translated
  intro i hi
  exact not_congr (head_point (hi.trans_le hx) (by decide) (by decide))

lemma point_region {m x : ℕ} (h : Large m) (hx : x ≤ 100) :
    Region m (gate m) (point m x) :=
  ⟨h,le_rfl,(point_hundred m) ▸ (point_mono m).monotone hx⟩

lemma Region.cost {m p q : ℕ} (h : Region m p q) : fee p q ≤ err m :=
  error_fee (h.right.trans (roof_le m).le)

lemma Region.approx {m p q : ℕ} (h : Region m p q) :
    Near (648*vol p q) (648*num Pulse p q) (17000*err m) := by
  have := h.lower
  have := h.upper
  have := h.cost
  have := err_pos m
  unfold Near
  omega

lemma position {m x : ℕ} (h : Large m) (hm : 2 ≤ m) (hx : x ≤ 100) :
    Near (648*vol (gate m) (point m x)) (17*(slots x*9^m)) (300000*err m) := by
  have ht := scaled_density (Nat.le_add_right 20000000000 x) hm
  rw [← point_flat, ← gate_flat,gate_rank hx] at ht
  have hu := (point_region h hx).approx
  have := err_pos m
  unfold Near at *
  omega

lemma point_inside {m x k : ℕ} (hx : x < 100) (hk : k ≤ m) :
    point m x + 10^k ≤ roof m := by
  have he := (point_mono m).monotone (show x+1 ≤ 100 by omega)
  rw [point_hundred,point,add_mul,one_mul,← add_assoc] at he
  exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) (point m x)).trans he

lemma point_scaled {m x k : ℕ} (hk : k ≤ m) :
    point m x = ((20000000000+x)*10^(m-k))*10^k := by
  rw [point_flat,mul_assoc,←pow_add,Nat.sub_add_cancel hk]

lemma subregion {m x k : ℕ} (h : Large m) (hx : x < 100) (hk : k ≤ m) :
    Region m (point m x) (point m x + 10^k) :=
  ⟨h,Nat.le_add_right _ _,point_inside hx hk⟩

lemma position_local {m x k : ℕ} (h : Large m) (hx : x < 100) (hk : k ≤ m) (hk' : 2 ≤ k) :
    vol (point m x) (point m x + 10^k) ≤ 9^k + 1000*err m := by
  let a := (20000000000+x)*10^(m-k)
  have ht := scaled_density (Nat.le_succ a) hk'
  have he : point m x = a*10^k := point_scaled hk
  have hb : (a+1)*10^k = point m x + 10^k := by rw [he,add_mul,one_mul]
  rw [Nat.succ_eq_add_one,hb,← he] at ht
  have hu := (subregion h hx hk).approx
  have hv : num Free a (a+1)*9^k ≤ 9^k :=
    (Nat.mul_le_mul_right _ ((num_bound Free a (a+1)).trans (by omega : a+1-a ≤ 1))).trans_eq (one_mul _)
  have := err_pos m
  unfold Near at *
  omega

/-- The first thousandth of a good macro block contains a pure choice
made under each of the two requests, 2 and 9. -/
lemma early_ask {m x d : ℕ} (h : Large m) (hm : 5 ≤ m) (hx : x < 100) (hf : Free x)
    (hd : d = 2 ∨ d = 9) :
    ∃ j, stamp (point m x) ≤ j ∧ j < stamp (point m x + 10^(m-3)) ∧ Ask d j := by
  let a := (20000000000+x)*10^(m-(m-3))
  have ha : Free a := free_push (point_free hx hf) _
  have ht := mark_density (Nat.le_succ a) hd (m-5)
  have he : point m x = a*10^(m-3) := point_scaled (Nat.sub_le _ _)
  have hb : (a+1)*10^(m-3) = point m x + 10^(m-3) := by rw [he,add_mul,one_mul]
  rw [Nat.succ_eq_add_one, num_single, if_pos ha,one_mul,show m-5+2 = m-3 by omega,hb,← he] at ht
  have hr := subregion h hx (Nat.sub_le m 3)
  have hu := hr.asks hd
  have hw := hr.cost
  have hh := err_pos m
  unfold Large at h
  rw [show 9^m = 9^(m-5)*9^5 by rw [← pow_add,Nat.sub_add_cancel hm]] at h
  apply num_pos.mp
  omega

lemma choice_after {d j i : ℕ} (ha : Ask d j) (hd : d = 2 ∨ d = 9) (hij : j < i)
    (hx : has (hit i) d) : hit j < hit i := by
  refine lt_of_le_of_ne (le_choice (by have := hit_pos i; omega) (unseen hij.le) ?_)
    (fun he => hij.ne (hit_inj he))
  intro e he
  have heq : e = d := by
    unfold has at he
    rw [ha.2] at he
    rcases hd with rfl | rfl
    · rwa [show Nat.digits 10 2 = [2] by decide,List.mem_singleton] at he
    · rwa [show Nat.digits 10 9 = [9] by decide,List.mem_singleton] at he
  rwa [heq]

lemma early_floor {m x i : ℕ} (h : Large m) (hm : 5 ≤ m) (hx : x < 100) (hf : Free x)
    (hi : stamp (point m x + 10^(m-3)) ≤ i) (hl : Low i) (ht : ¬ Thin (hit i)) :
    vol 0 (point m x) ≤ slots (hit i) := by
  obtain ⟨d,hd,h₁⟩ : ∃ d, (d = 2 ∨ d = 9) ∧ has (hit i) d := by
    by_cases h₂ : has (hit i) 2
    · exact ⟨2,Or.inl rfl,h₂⟩
    exact ⟨9,Or.inr rfl,Classical.byContradiction (fun h₉ => ht ⟨hl,h₂,h₉⟩)⟩
  obtain ⟨j,l,r,hj⟩ := early_ask h hm hx hf hd
  have hu := choice_after hj hd (r.trans_le hi) h₁
  rw [← before_vol]
  apply charge_inj hit_inj
  intro k _ hk hh
  exact ⟨Nat.zero_le _,(low_order (hk.trans_le l) hh hj.1.2).trans hu,hh⟩

lemma low_ceiling {i : ℕ} (hl : Low i) : slots (hit i) ≤ num Low 0 i + num Poor 0 (hit i) := by
  by_contra! h
  obtain ⟨y,hy,hp,hu⟩ := available h
  exact hy.not_ge (le_rich (by have := rich_pos hp.2; omega) hu hp.2 (low_gap hl))

lemma late_ceiling {m x i : ℕ} (h : Large m) (hm : 5 ≤ m) (hx : x < 100)
    (hi : i ≤ stamp (point m x + 10^(m-2))) (hl : Low i) :
    slots (hit i) ≤ vol 0 (point m x) + 9^(m-2) + 1001*err m := by
  have hv := low_ceiling hl
  have hr := subregion h hx (Nat.sub_le m 2)
  have ht := low_small h (hi.trans (stamp_mono hr.right)) hl
  have hp : num Poor 0 (hit i) ≤ err m :=
    error_poor (ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hu := num_mono Low (Nat.le_refl 0) hi
  rw [before_vol,vol_add (Nat.zero_le _) (Nat.le_add_right _ _)] at hu
  have := position_local h hx (Nat.sub_le m 2) (by omega)
  omega

/-! ## Reading the controlling digit in base nine -/

/-- Delete the digit 1 from the alphabet and read ranks in base 9. -/
def uncode (t : ℕ) := if t = 0 then 0 else t+1
def code (x : ℕ) := (x/10-1)*9 + (x%10-1)

lemma high_digit {d : ℕ} (hd : d < 10) : high d ↔ d = 1 := by
  rw [high_eq,Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd,or_iff_left free_zero]

lemma slots_digit {d : ℕ} (hd : d < 10) : slots d = if d = 1 then 1 else d-1 := by
  induction d with
  | zero => rw [slots, num_zero Free le_rfl]; decide
  | succ d ih =>
    rw [slots_add (Nat.le_succ d),num_single,ih (by omega)]
    have h : Free d ↔ d ≠ 1 := not_congr (high_digit (by omega))
    rw [if_congr h rfl rfl]
    split_ifs <;> omega

lemma slots_append {x : ℕ} (hx : Free x) :
    slots x = slots (x/10)*9 + (x%10-1) := by
  have hp : Free (x/10) := free_head (k := 1) hx
  have ht : x%10 ≠ 1 := fun he => hx (high_of_unit he)
  have h₁ : slots (x/10*10) = slots (x/10)*9 := slots_scale (x/10) 1
  have h₂ : num Free (x/10*10) x = slots (x%10) := by
    have he := translated (P := Free) (Q := Free) (a := x/10*10) (b := x%10) (by
      intro i hi
      unfold Free
      rw [high_append _ (by omega),high_digit (by omega : i < 10),or_iff_left hp])
    rwa [show x/10*10+x%10 = x by omega] at he
  rw [slots_add (by omega : x/10*10 ≤ x),h₁,h₂,slots_digit (by omega : x%10 < 10),if_neg ht]

lemma code_eq {x : ℕ} (h : Free x) (hx : x < 100) : code x = slots x := by
  have hp : Free (x/10) := free_head (k := 1) h
  have h₁ : x/10 ≠ 1 := fun he => hp (he.symm ▸ high_one)
  rw [code,slots_append h,slots_digit (by omega),if_neg h₁]

lemma uncode_eq {x : ℕ} (h : Free x) : uncode (slots x%9) = x%10 := by
  have hu : x%10 ≠ 1 := fun he => h (high_of_unit he)
  rw [slots_append h,uncode]
  split <;> omega

lemma slots_head {x : ℕ} (h : Free x) (m : ℕ) :
    slots x / 9^m = slots (x/10^m) := by
  have hh := free_head (k := m) h
  have hl := slots_mono ((Nat.le_div_iff_mul_le (show 0 < 10^m by positivity)).mp
    (le_rfl : x/10^m ≤ x/10^m))
  have hr := slots_mono ((Nat.div_lt_iff_lt_mul (show 0 < 10^m by positivity)).mp
    (Nat.lt_succ_self (x/10^m)))
  rw [slots_scale] at hl
  rw [Nat.succ_eq_add_one, slots_scale, slots_succ hh] at hr
  apply div_in (by positivity) hl
  rw [slots_succ h] at hr
  exact hr

lemma slots_small_suffix {x m : ℕ} (h : Free x) (hm : 1 ≤ m)
    (hx : x%10^m < 10^(m-1)) :
    slots x ≤ (slots x / 9^m) * 9^m + 9^(m-1) := by
  let u := x/10^m
  have hu : Free u := free_head h
  have he : u*10^m + x%10^m = x := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have ht : (u*10+1)*10^(m-1) = u*10^m+10^(m-1) := by
    rw [add_mul,one_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel hm]
  have hh : slots ((u*10+1)*10^(m-1)) = slots u * 9^m + 9^(m-1) := by
    have hg : Free (u*10) := free_push hu 1
    have hv : slots (u*10) = slots u*9 := slots_scale u 1
    rw [slots_scale,slots_succ hg,hv,add_mul,one_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel hm]
  rw [slots_head h,← hh]
  exact slots_mono (by omega)

/-! ## Choosing the high block and forcing the borrow -/

/-- Three digits suffice for all seven target gaps. Round the unknown
initial count down to quarters of a block. The 36 possible residues
give one byte per position in each row. -/
def Guide (c : ℕ) := c = 3 ∨ c = 4 ∨ c = 7

lemma Guide.bounds {c : ℕ} (h : Guide c) : 3 ≤ c ∧ c < 10 := by unfold Guide at h; omega

def pick (c s : ℕ) :=
  let row := if c = 3 then 0x2c2c36404a0202162a2a343e48521414282809091d3108081c3007074e2f061a2e040418
    else if c = 4 then 0x233737414b030317210202162034343e485214141e3209091d2708081c26070725390519
    else 0x1c263a445858061a242e0519230404182203031721020216202a343e525214141e280808
  (row / 256^s) % 256

def valid (c s : ℕ) : Bool :=
  let x := pick c s
  let r := 162*s + 17*code x
  decide (2 ≤ x ∧ x < 100 ∧ x%10 ≠ 1 ∧ x/10 ≠ 1 ∧ x%10 ≠ c ∧ x/10 ≠ c ∧
    96 ≤ r%648 ∧ r%648 ≤ 390 ∧ (x+9-uncode (r/648%9))%10 = c)

lemma table_check {c : ℕ} (hc : Guide c) : testAll (valid c) 36 = true := by
  rcases hc with rfl | rfl | rfl <;> decide +kernel

structure Aim (c x n : ℕ) : Prop where
  small : x < 100
  free : Free x
  miss : ¬has x c
  lower : 96 ≤ (162*n+17*slots x)%648
  upper : (162*n+17*slots x)%648 ≤ 390
  digit : (x+9-uncode ((162*n+17*slots x)/648%9))%10 = c

lemma aim {c : ℕ} (hc : Guide c) (n : ℕ) : ∃ x, Aim c x n := by
  let s := n%36
  let x := pick c s
  have ht := testAll_imp (table_check hc) s (by unfold s; omega)
  unfold valid at ht
  obtain ⟨hx,hb,h₁,h₂,h₃,h₄,l,r,d⟩ := of_decide_eq_true ht
  have hf : Free x := by
    unfold Free
    rw [high_eq,high_digit (by omega : x/10 < 10)]
    exact fun h => h.elim h₁ h₂
  have hq := hc.bounds
  have hv : ¬has x c := by
    rw [has_ne_zero (by omega : c ≠ 0),has_ne_zero (by omega : c ≠ 0),
      show x/10%10 = x/10 by omega,show x/10/10 = 0 by omega]
    simp [show x%10 ≠ c from h₃, show x/10 ≠ c from h₄,has]
  have e : code (pick c s) = slots x := code_eq hf hb
  rw [e] at l r d
  have he : 162*n+17*slots x = 648*(9*(n/36)) + (162*s+17*slots x) := by unfold s; omega
  refine ⟨x,hb,hf,hv,?_,?_,?_⟩
  · rwa [he,Nat.mul_add_mod]
  · rwa [he,Nat.mul_add_mod]
  rw [he,Nat.mul_add_div (by decide : 0 < 648),Nat.mul_add_mod]
  exact d

noncomputable def start (m : ℕ) := 4*vol 0 (gate m)/9^m

noncomputable def band (m x : ℕ) := (162*start m + 17*slots x)/648

lemma landing {m x c i : ℕ} (h : Large m) (hm : 5 ≤ m) (ha : Aim c x (start m))
    (hi : stamp (point m x + 10^(m-3)) ≤ i) (hi' : i ≤ stamp (point m x + 10^(m-2)))
    (hl : Low i) (ht : ¬ Thin (hit i)) :
    band m x * 9^m + 9^(m-1) < slots (hit i) ∧ slots (hit i) < (band m x + 1)*9^m := by
  have hd : 0 < 9^m := by positivity
  have l := early_floor h hm ha.small ha.free hi hl ht
  have r := late_ceiling h hm ha.small hi' hl
  have hp := position (x := x) h (by omega) ha.small.le
  have hv := vol_add (Nat.zero_le (gate m)) (show gate m ≤ point m x from Nat.le_add_right _ _)
  have h₀ : start m * 9^m ≤ 4*vol 0 (gate m) := Nat.div_mul_le_self _ _
  have h₁ : 4*vol 0 (gate m) < (start m+1)*9^m := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at h₁
  have he : 162*start m + 17*slots x =
      648*band m x + (162*start m + 17*slots x)%648 :=
    (Nat.div_add_mod _ _).symm
  have hw := congrArg (fun t => t*9^m) he
  rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc] at hw
  have hy := Nat.mul_le_mul_right (9^m) ha.lower
  have hz := Nat.mul_le_mul_right (9^m) ha.upper
  have h₂ : 9^(m-2)*81 = 9^m := by
    rw [show 81 = 9^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have h₃ : 9^(m-1)*9 = 9^m := by
    rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  unfold Near at hp
  unfold Large at h
  rw [add_mul (band m x),one_mul]
  omega

lemma located {m x c i : ℕ} (h : Large m) (hm : 5 ≤ m) (ha : Aim c x (start m))
    (hi : stamp (point m x + 10^(m-3)) ≤ i) (hi' : i ≤ stamp (point m x + 10^(m-2)))
    (hl : Low i) (ht : ¬ Thin (hit i)) :
    (x+9-(hit i/10^m)%10)%10 = c ∧ 10^(m-1) ≤ hit i%10^m := by
  obtain ⟨hl₀,hr⟩ := landing h hm ha hi hi' hl ht
  have he : slots (hit i) / 9^m = band m x := div_in (by positivity) ((Nat.le_add_right _ _).trans hl₀.le) hr
  constructor
  · have ha' : (x+9-uncode (band m x%9))%10 = c := ha.digit
    rw [← he,slots_head hl,uncode_eq (free_head hl)] at ha'
    exact ha'
  · by_contra! hn
    have hu := slots_small_suffix hl (by omega) hn
    rw [he] at hu
    omega

lemma borrow {u v M : ℕ} (hm : 0 < M) (h : v < u) (hr : u%M < v%M) :
    (u-v)/M + v/M + 1 = u/M := by
  have hu := Nat.div_add_mod u M
  have hv := Nat.div_add_mod v M
  have hw := Nat.div_add_mod (u-v) M
  have ht := Nat.mod_lt v hm
  have ht' := Nat.mod_lt (u-v) hm
  have hl : (u-v)/M + v/M < u/M := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [mul_add]
    omega
  have hh : u/M < (u-v)/M + v/M + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    rw [mul_add,mul_add]
    omega
  omega

lemma upper_digits {u m x : ℕ} (l : point m x ≤ u) (r : u < point m x + 10^(m-2)) :
    u/10^m = 20000000000+x ∧ u%10^m < 10^(m-2) := by
  rw [point_flat] at l r
  have hs : 10^(m-2) ≤ 10^m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m 2)
  have ht : u/10^m = 20000000000+x := div_in (by positivity) l (by rw [add_mul,one_mul]; omega)
  have hp := Nat.div_add_mod u (10^m)
  rw [ht,mul_comm] at hp
  exact ⟨ht,by omega⟩

/-- A low choice in the chosen band determines two digits of every
difference with the neighboring high numbers. -/
lemma controlled {m x c i u : ℕ} (h : Large m) (hm : 5 ≤ m) (ha : Aim c x (start m))
    (hc : Guide c) (hi : stamp (point m x + 10^(m-3)) ≤ i)
    (hi' : i ≤ stamp (point m x + 10^(m-2)))
    (hl : Low i) (ht : ¬ Thin (hit i)) (lu : point m x ≤ u) (ru : u < point m x + 10^(m-2)) :
    hit i < u ∧ high (u-hit i) ∧ has (u-hit i) c := by
  have hr := subregion h ha.small (Nat.sub_le m 2)
  have hu := hr.left.trans lu
  have hv := low_small h (hi'.trans (stamp_mono hr.right)) hl
  have hv' : 10^(m+2) ≤ hit i := by
    have h₁ := early_floor h hm ha.small ha.free hi hl ht
    have h₂ := vol_mono (Nat.le_refl 0) hr.left
    have h₃ := gate_lower m
    by_contra! hn
    have h₄ := slots_mono hn.le
    rw [slots_pow,pow_add] at h₄
    rw [pow_add] at h₃
    unfold Large at h
    omega
  have hh : hit i < u := by unfold gate at hu; omega
  refine ⟨hh,mixed hu (ru.trans_le hr.right) hv' hv,?_⟩
  obtain ⟨he,hf⟩ := located h hm ha hi hi' hl ht
  obtain ⟨he',hf'⟩ := upper_digits lu ru
  have hm' : 10^(m-2) ≤ 10^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw := borrow (by positivity : 0 < 10^m) hh (hf'.trans_le (hm'.trans hf))
  have := hc.bounds
  apply digit_at (k := m) (by omega)
  omega

/-! ## Finding an interval with no three-digit exception -/

/-- Keep entire time intervals free of choices missing 1, 2 and 9 together. -/
noncomputable def danger (p q : ℕ) :=
  num (fun i => Thin (hit i)) (stamp p) (stamp q)

lemma danger_add {p q r : ℕ} (h : p ≤ q) (k : q ≤ r) :
    danger p r = danger p q + danger q r := num_add _ (stamp_mono h) (stamp_mono k)

lemma danger_bound {p q m : ℕ} (hr : q ≤ 10^m) : danger p q ≤ 7^m := by
  rw [← thin_count]
  exact charge_inj hit_inj fun _ _ hi hx => ⟨Nat.zero_le _,(before hi).trans_le hr,hx⟩

lemma tile_sum {P : ℕ → Prop} {M W a b : ℕ} (l : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → P x →
      W ≤ 800*fee (x*M) ((x+1)*M) + W*danger (x*M) ((x+1)*M)) :
    W*num P a b ≤ 800*fee (a*M) (b*M) + W*danger (a*M) (b*M) := by
  induction b, l using Nat.le_induction with
  | base => rw [num_zero P le_rfl,mul_zero]; exact Nat.zero_le _
  | succ b hb ih =>
    have u := ih fun i l r => h i l (r.trans (Nat.lt_succ_self _))
    have v := Nat.mul_le_mul_right M hb
    have w := Nat.mul_le_mul_right M (Nat.le_succ b)
    rw [num_add P hb (Nat.le_succ b), num_single, fee_add v w, danger_add v w,
      mul_add, mul_add, mul_add, Nat.succ_eq_add_one]
    split
    next he =>
      have := h b hb (Nat.lt_succ_self b) he
      rw [mul_one]
      omega
    next => rw [mul_zero]; omega

lemma seek {P : ℕ → Prop} {M W a b m : ℕ} (l : a ≤ b)
    (hr : b*M ≤ 10^(m+11)) (hw : 800 ≤ W)
    (h : 800*err m + W*7^(m+11) < W*num P a b) :
    ∃ x, a ≤ x ∧ x < b ∧ P x ∧ 400*(fee (x*M) ((x+1)*M)+1) ≤ W ∧
      danger (x*M) ((x+1)*M) = 0 := by
  by_contra! hn
  have he : fee (a*M) (b*M) ≤ err m := error_fee hr
  have hd : danger (a*M) (b*M) ≤ 7^(m+11) := danger_bound hr
  apply h.not_ge
  refine le_trans (tile_sum l ?_) (Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ hd))
  intro x hx hx' hp
  by_cases hf : 400*(fee (x*M) ((x+1)*M)+1) ≤ W
  · have ht := hn x hx hx' hp hf
    have hu := Nat.mul_le_mul_left W (show 1 ≤ danger (x*M) ((x+1)*M) by omega)
    rw [mul_one] at hu
    omega
  omega

lemma avoid_total {p c : ℕ} (hc : Guide c) (hp : Free p) (hh : ¬has p c) (t : ℕ) :
    num (Avoid {1,c}) (p*10^t) ((p+1)*10^t) = 8^t := by
  have hb := hc.bounds
  have hs : ({1,c} : Finset ℕ) ⊆ range 10 := by simp [insert_subset_iff,hb.2]
  have hz : 0 ∉ ({1,c} : Finset ℕ) := by simp [show 0 ≠ c by omega]
  have ht : Avoid {1,c} p := by simp [Avoid,show ¬ has p 1 from hp,hh]
  have he : ({1,c} : Finset ℕ).card = 2 := by simp [show 1 ≠ c by omega]
  rw [avoid_scale hs hz,num_single,if_pos ht,one_mul,he]

/-! ## Separating the growth rates -/

/-- An elementary growth comparison, so that all choices of scale are
over natural numbers. -/
lemma grow (b n : ℕ) : (n+b)*b^n ≤ b*(b+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((n+b)*b+b)*b^n := by rw [pow_succ]; ring
      _ ≤ ((n+b)*b+(n+b))*b^n := Nat.mul_le_mul_right _ (by omega)
      _ = (n+b)*b^n*(b+1) := by ring
      _ ≤ b*(b+1)^n*(b+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

lemma beats {b C n : ℕ} (h : 0 < b) (hn : b*C < n) : C*b^n < (b+1)^n := by
  have ht := Nat.mul_lt_mul_of_pos_right (hn.trans_le (Nat.le_add_right n b))
    (show 0 < b^n by positivity)
  rw [mul_assoc] at ht
  exact Nat.lt_of_mul_lt_mul_left (ht.trans_le (grow b n))

lemma large_index (k b d c : ℕ) : ∃ t : ℕ, 7*c < t ∧ 8*d < t+k+12 ∧ b ≤ t+k+12 :=
  ⟨b+8*d+7*c+1,by omega,by omega,by omega⟩

lemma half_sum (u v w : ℕ) (h : 2*u < w) (k : 2*v < w) : u+v < w := by omega

lemma scales (B : ℕ) : ∃ k t : ℕ, 5 ≤ k ∧ B ≤ t+k+12 ∧ Large (t+k+12) ∧
    800*err (t+k+12) + 10^k*7^(t+k+12+11) < 10^k*8^t := by
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ, 5 ≤ k ∧ 8*(1600*budget*8^23) < k :=
    ⟨8*(1600*budget*8^23)+5,by omega,by omega⟩
  let D := 10^30*budget*8^11
  let C := 2*7^(k+23)
  obtain ⟨t,ht,hm,hB⟩ := large_index k B D C
  refine ⟨k,t,hk,hB,?_,?_⟩
  · have h := beats (by decide) hm
    unfold Large err
    rw [pow_add 8 _ 11]
    unfold D at h
    convert h using 1
    ring
  have h₁ := (beats (by decide) hk').trans_le (Nat.pow_le_pow_left (by decide : 9 ≤ 10) k)
  have h₂ := beats (by decide) ht
  have e : 2*(800*err (t+k+12)) < 10^k*8^t := by
    calc
      _ = (1600*budget*8^23*8^k)*8^t := by
        unfold err
        rw [show t+k+12+11 = t+k+23 by omega,pow_add,pow_add]
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
  have f : 2*(10^k*7^(t+k+12+11)) < 10^k*8^t := by
    calc
      _ = 10^k*(C*7^t) := by
        unfold C
        rw [show t+k+12+11 = t+(k+23) by omega,pow_add 7 t]
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_left h₂ (by positivity)
  exact half_sum _ _ _ e f

lemma late_time (N : ℕ) : ∃ B, ∀ i, B ≤ hit i → N ≤ i := by
  induction N with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨B,hB⟩ := ih
    exact ⟨max B (hit N+1),fun i hi => lt_of_le_of_ne
      (hB i ((le_max_left _ _).trans hi)) (by rintro rfl; omega)⟩

/-! ## Constructing the desired decimal prefix -/

def lid (c : ℕ) := if c = 3 then 20456789 else if c = 4 then 20356789 else 20345689
def cap (c w : ℕ) := w * 10^8 + lid c

structure Pattern (c z : ℕ) : Prop where
  free : Free z
  miss : ¬ has z c
  other : ∀ d < 10, d ≠ 1 → d ≠ c → has z d

lemma lid_spec {c : ℕ} (hc : Guide c) :
    lid c < 10^8 ∧ Pattern c (lid c) := by
  rcases hc with rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel,by unfold Free; decide +kernel, by decide +kernel,?_⟩
    intro d hd
    interval_cases d <;> decide +kernel

lemma cap_pattern {c w : ℕ} (hc : Guide c) (hw : Avoid {1,c} w) : Pattern c (cap c w) := by
  have hx := hc.bounds
  obtain ⟨hl,hp⟩ := lid_spec hc
  constructor
  · unfold Free high cap
    rw [has_cat _ (by decide) hl]
    exact fun h => h.elim (hw _ (by simp)) hp.free
  · unfold cap
    rw [has_cat _ (by omega) hl]
    exact fun h => h.elim (hw _ (by simp)) hp.miss
  · intro d hd ht hv
    apply tail_has (k := 8)
    rw [cap,mod_cat _ hl]
    exact hp.other d hd ht hv

lemma cap_end {c w : ℕ} (hc : Guide c) (hw : Avoid {1,c} w) :
    Pattern c (cap c w*10+2) := by
  have hp := cap_pattern hc hw
  have hb := hc.bounds
  constructor
  · unfold Free
    rw [high_append _ (by decide)]
    exact fun h => hp.free (h.resolve_left (by decide))
  · rw [has_append _ (by omega) (by decide)]
    exact fun h => hp.miss (h.resolve_left (by omega))
  · intro d hd ht hv
    apply head_has (k := 1)
    rw [pow_one,div_cat _ (by decide : 2 < 10)]
    exact hp.other d hd ht hv

lemma Pattern.profile {c z k y d : ℕ} (h : Pattern c z) (hc : Guide c) (hy : y < 10^k)
    (hd : d < 10) :
    has (z*10^k+y) d ↔ (d ≠ 1 ∧ d ≠ c) ∨ has y d := by
  have hb := hc.bounds
  by_cases ht : d = 1
  · subst d
    rw [has_cat _ (by decide) hy,or_iff_right h.free]
    simp
  by_cases hv : d = c
  · subst d
    rw [has_cat _ (by omega) hy,or_iff_right h.miss]
    simp
  have hp : has (z*10^k+y) d := by
    apply head_has (k := k)
    rw [div_cat _ hy]
    exact h.other d hd ht hv
  exact iff_of_true hp (Or.inl ⟨ht,hv⟩)

/-- A whole numerical cell, narrow enough for the digit calculation,
with enough room for a lock and free of the three-digit exception. -/
structure Site (m c x k w : ℕ) : Prop where
  guide : Guide c
  big : Large m
  scale : 5 ≤ m
  size : 100000 ≤ 10^k
  aim : Aim c x (start m)
  allowed : Avoid {1,c} w
  left : point m x + 10^(m-3) ≤ w*10^(k+9)
  right : (w+1)*10^(k+9) ≤ point m x + 10^(m-2)
  cost : 400*(fee (w*10^(k+9)) ((w+1)*10^(k+9))+1) ≤ 10^k
  safe : danger (w*10^(k+9)) ((w+1)*10^(k+9)) = 0

lemma selector {c x n : ℕ} (hc : Guide c) (ha : Aim c x n) :
    Free ((20000000000+x)*10^3+2) ∧ ¬has ((20000000000+x)*10^3+2) c := by
  have hb := hc.bounds
  constructor
  · unfold Free high
    rw [has_cat _ (by decide) (by decide)]
    exact fun h => h.elim (point_free ha.small ha.free) low_two
  · rw [has_cat _ (by omega) (by decide),head_point ha.small (by omega) (by omega)]
    have h₂ : ¬has 2 c := by
      unfold has
      rw [show Nat.digits 10 2 = [2] by decide,List.mem_singleton]
      omega
    exact fun h => h.elim ha.miss h₂

lemma find_site {c : ℕ} (hc : Guide c) (B : ℕ) : ∃ m x k w, B ≤ m ∧ Site m c x k w := by
  obtain ⟨k,t,hk,hB,hg,hs⟩ := scales B
  let m := t+k+12
  obtain ⟨x,ha⟩ := aim hc (start m)
  let p := (20000000000+x)*10^3+2
  have hp : Free p ∧ ¬has p c := selector hc ha
  have he (y : ℕ) :
      (((20000000000+x)*10^3+y)*10^t)*10^(k+9) = point m x + y*10^(m-3) := by
    rw [point_flat, mul_assoc,← pow_add, add_mul, mul_assoc,← pow_add,
      show 3+(t+(k+9)) = m by unfold m; omega,
      show t+(k+9) = m-3 by unfold m; omega]
  have l : point m x + 10^(m-3) ≤ p*10^t*10^(k+9) := by
    unfold p
    rw [he]
    have : 0 < 10^(m-3) := by positivity
    omega
  have r : (p+1)*10^t*10^(k+9) ≤ point m x + 10^(m-2) := by
    unfold p
    rw [show (20000000000+x)*10^3+2+1 = (20000000000+x)*10^3+3 by rfl,he]
    have he' : 10^(m-2) = 10^(m-3)*10 := by
      rw [←pow_succ,show m-3+1=m-2 by unfold m; omega]
    rw [he']
    have : 0 < 10^(m-3) := by positivity
    omega
  have hr := r.trans ((point_inside ha.small (Nat.sub_le m 2)).trans (roof_le m).le)
  have hw : 100000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hb : 800*err m + 10^k*7^(m+11) <
      10^k*num (Avoid {1,c}) (p*10^t) ((p+1)*10^t) := by
    rw [avoid_total hc hp.1 hp.2]
    exact hs
  obtain ⟨w,wl,wr,wa,wc,ws⟩ := seek (Nat.mul_le_mul_right _ (Nat.le_succ p)) hr
    (le_trans (by decide : 800 ≤ 100000) hw) hb
  exact ⟨m,x,k,w,hB,hc,hg,by unfold m; omega,hw,ha,wa,
    l.trans (Nat.mul_le_mul_right _ wl),(Nat.mul_le_mul_right _ wr).trans r,wc,ws⟩

/-! ## Providing room for the finite calculation -/

/-- Concrete data needed for the final, short, deterministic computation.
The bound on indices includes room on both sides of the computed gaps. -/
structure Runway (c A i : ℕ) : Prop where
  guide : Guide c
  leap : Leap A i
  profile : ∀ y < 2000, ∀ d < 10, has (A+y) d ↔ (d ≠ 1 ∧ d ≠ c) ∨ has y d
  falls : ∀ j, i+1 ≤ j → j ≤ i+205 → ¬high (gap j) → Low j
  pair : ∀ j, i ≤ j → j ≤ i+205 → Low j → ∀ y < 2000,
    hit j < A+y ∧ high (A+y-hit j) ∧ has (A+y-hit j) c

lemma record_run {a n : ℕ} (h : ∀ x, a ≤ x → x < a+n → Record x) :
    stamp a + n ≤ stamp (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl := ih fun x l r => h x l (by omega)
    have hr := stamp_lt (h (a+n) (by omega) (by omega)) (show a+n < a+(n+1) by omega)
    omega

lemma room {c z k : ℕ} (hc : Guide c) (hz : Pattern c z) (hk : 100000 ≤ 10^k) :
    stamp (z*10^k-1) + 205 < stamp (z*10^k+10^k) := by
  let A := z*10^k
  let s := (10+c)*1000
  have hb := hc.bounds
  have hr : ∀ x, A+s ≤ x → x < A+s+206 → Record x := by
    intro x l r
    let y := x-A
    have hv : x = z*10^k+y := by change x = A+y; unfold y; omega
    have hl : (10+c)*10^3 ≤ y := by unfold y; unfold s at l; omega
    have hr' : y < (10+c+1)*10^3 := by unfold y; unfold s at r; omega
    have hy : y < 10^k := by omega
    apply full.record
    intro d hd
    rw [hv,hz.profile hc hy hd]
    by_cases h₁ : d = 1
    · right
      apply has_head hl hr'
      rw [h₁,has_ne_zero (by decide : (1:ℕ) ≠ 0), show (10+c)/10 = 1 by omega]
      exact Or.inr high_one
    by_cases h₂ : d = c
    · right
      apply has_head hl hr'
      rw [h₂,has_ne_zero (by omega : c ≠ 0)]
      exact Or.inl (by omega)
    exact Or.inl ⟨h₁,h₂⟩
  have hs := Nat.add_le_add_right (stamp_mono (by omega : A-1 ≤ A+s)) 206
  have he := stamp_mono (show A+s+206 ≤ A+10^k by unfold s; omega)
  exact (show stamp (A-1)+205 < stamp (A-1)+206 by omega).trans_le
    (hs.trans ((record_run hr).trans he))

namespace Site

variable {m c x k w : ℕ} (h : Site m c x k w)
include h

lemma inside :
    w*10^(k+9) ≤ (cap c w*10+1)*10^k ∧
    (cap c w*10+2)*10^k + 10^k ≤ (w+1)*10^(k+9) := by
  have ht := (lid_spec h.guide).1
  rw [pow_add, mul_comm (10^k),← mul_assoc,← mul_assoc (w+1)]
  refine ⟨Nat.mul_le_mul_right _ (by unfold cap; omega),?_⟩
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by unfold cap; omega)

lemma ready :
    Leap ((cap c w*10+2)*10^k) (stamp ((cap c w*10+2)*10^k-1)) := by
  have h₁ := fee_mono h.inside.1 ((Nat.le_add_right _ _).trans h.inside.2)
  exact launch (cap_pattern h.guide h.allowed).free
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h₁ 1)).trans h.cost)

end Site

lemma exp_size (m : ℕ) : m < 10^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

lemma Site.run {m c x k w : ℕ} (h : Site m c x k w) :
    ∃ A i, m ≤ hit i ∧ Runway c A i := by
  let A := (cap c w*10+2)*10^k
  let i := stamp (A-1)
  have hc := h.guide
  have hk := h.size
  have hp := cap_end hc h.allowed
  have he : Leap A i := h.ready
  have hl : w*10^(k+9) ≤ A-1 := by
    have ha : A = (cap c w*10+1)*10^k + 10^k := by
      unfold A
      rw [show cap c w*10+2 = cap c w*10+1+1 by rfl,add_mul,one_mul]
    have := h.inside.1
    omega
  have hr : A+10^k ≤ (w+1)*10^(k+9) := h.inside.2
  have hj : stamp (w*10^(k+9)) ≤ i := stamp_mono hl
  have hj' : i+205 < stamp ((w+1)*10^(k+9)) :=
    (room hc hp hk).trans_le (stamp_mono hr)
  have hs := stamp_mono h.left
  have hs' := stamp_mono h.right
  have hroof := (point_inside h.aim.small (Nat.sub_le m 2))
  have hg : gate m ≤ A-1 := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (h.left.trans hl))
  have hv : m ≤ A-1 := by
    have hm := exp_size (m+10)
    unfold gate at hg
    omega
  refine ⟨A,i,by rw [he.left]; exact hv,hc,he,?_,?_,?_⟩
  · intro y hy d hd
    exact hp.profile hc (by omega : y < 10^k) hd
  · intro j l r hg' hh
    have hu := non_high_small h.big
      ((r.trans hj'.le).trans (hs'.trans (stamp_mono hroof))) hg'
    have ht := hit_pos j
    unfold gate at hg
    exact fresh j (term_mono l (he.used (by omega) (by omega) hh))
  · intro j l r hu y hy
    have ht := (num_none.mp h.safe) j (hj.trans l) (r.trans_lt hj')
    have hl' : point m x ≤ A+y := (Nat.le_add_right _ _).trans
      ((h.left.trans hl).trans (by omega))
    have hr' : A+y < point m x + 10^(m-2) := lt_of_lt_of_le
      (by omega : A+y < A+10^k) (hr.trans h.right)
    exact controlled h.big h.scale h.aim hc (hs.trans (hj.trans l))
      (r.trans (hj'.le.trans hs')) hu ht hl' hr'

lemma arbitrarily_late {c : ℕ} (hc : Guide c) (N : ℕ) :
    ∃ A i, N ≤ i ∧ Runway c A i := by
  obtain ⟨B,ht⟩ := late_time N
  obtain ⟨m,x,k,w,hm,hs⟩ := find_site hc B
  obtain ⟨A,i,hl,hr⟩ := hs.run
  exact ⟨A,i,ht i (hm.trans hl),hr⟩

/-! ## Bit sets of candidate offsets -/

namespace Burst

/-- A bit marks each four-digit offset containing a given nonzero digit. -/
def mask (d : ℕ) :=
  if d = 1 then 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc0200802008020080200802ffc02fffffffffffffffffffffffff00802008020080200802ffc02
  else if d = 3 then 0x20080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008fffffffffffffffffffffffff020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008fffffffffffffffffffffffff020080200802008ffc0802008020080200802008ffc0802008020080200802008ffc0802008
  else if d = 4 then 0x401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff0401004010fffffffffffffffffffffffff0401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff0401004010fffffffffffffffffffffffff0401004010043ff04010040100401004010043ff04010040100401004010043ff04010040100401004010043ff0401004010
  else 0x20080ffc8020080200802008020080ffc80200802008020080fffffffffffffffffffffffff20080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc80200802008020080fffffffffffffffffffffffff20080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc8020080200802008020080ffc80200802008020080

def lit (n x : ℕ) : Bool := n / 2^x % 2 == 1
def figure (d x : ℕ) : Bool :=
  x%10 == d || x/10%10 == d || x/100%10 == d || x/1000%10 == d

def maskValid (d : ℕ) := testAll (fun p => testAll (fun q =>
  lit (mask d) (100*p+q) == figure d (100*p+q)) 100) 20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
theorem mask_valid {d : ℕ} (h : d = 1 ∨ Guide d) : maskValid d = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

lemma lit_test (n x : ℕ) : lit n x = n.testBit x := by
  rw [lit,Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp

lemma figure_spec {d x : ℕ} (hd : d ≠ 0) (hx : x < 2000) :
    figure d x = true ↔ has x d := by
  rw [has_ne_zero hd,has_ne_zero (n := x/10) hd,Nat.div_div_eq_div_mul,
    show 10*10 = 100 by decide,has_ne_zero (n := x/100) hd,Nat.div_div_eq_div_mul,
    show 100*10 = 1000 by decide, has_ne_zero (n := x/1000) hd,
    show x/1000/10 = 0 by omega]
  simp [figure,has,or_assoc]

lemma lit_mask {d x : ℕ} (h : d = 1 ∨ Guide d) (hx : x < 2000) :
    lit (mask d) x = true ↔ has x d := by
  have hc := testAll_imp (mask_valid h) (x/100) (by omega)
  have hh := testAll_imp hc (x%100) (by omega)
  rw [Nat.div_add_mod,beq_iff_eq] at hh
  rw [hh,figure_spec _ hx]
  rcases h with rfl | h
  · decide
  have := h.bounds
  omega

end Burst

/-! ## Certificates of the seven exact gaps -/

namespace Burst

/-- Zero denotes a low output. All other codes give the actual offset
above A. On a mixed pair the request contains both 1 and c. -/
def delta (u v : ℕ) := v-u+(u-v)

def need (d u v : ℕ) : Bool := u == 0 || v == 0 || lit (mask d) (delta u v)

def pool (c u v H : ℕ) := if need c u v then H &&& mask c else H

def remove (H y : ℕ) := if y = 0 then H else H ^^^ 2^y

def legal (c u v H y : ℕ) : Bool :=
  (u != 0 || v != 0) && decide (y < 2000) &&
    (if need 1 u v then
      let L := pool c u v H
      y != 0 && lit L y && L % 2^y == 0
    else y == 0)

/-- Each step reads one eleven-bit code. The residue test on the pool
certifies minimality, including every smaller offset. -/
def verify (c d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, u, v, _, _ => u != 0 && v != 0 && delta u v == d
  | n+1, u, v, H, t =>
    let y := t%2048
    legal c u v H y && verify c d n v y (remove H y) (t/2048)

def tape (c : ℕ) : ℕ :=
  if c = 3 then 0x2458001492063b8001451ce390001431c6380001411be3700013f1b63600013d1ae3500013b18e2c80013913e228001370ee1880013509e0e80082703c0009881d0340009781902c000968150240009581101c004067fe0004a3f57d600049ba37220004933f65a00048adb5920004808e11a2313ba6500020509a01000200d799d0001fcc397d0001f8b99690001f4af9550001f03d0790f01dc3b0750e852ca08000e64fc9f0000e41c03786e0da1b03593d2780003513b27400034939270000340660ca4dc9b00025a39c000d51820003205b0a22dc5680008e28c4c80011e22c0003d1142240003311021c0002910c214000150260480881010820c000820f6000078710ce0000700c0160280f80d
  else if c = 4 then 0x24b48c00120a3e8001471f23d8001451ea3c8001431e23b8001411da3a8008e91b80009f8c91680009e8a11180009d8790c80009c8510780009b1322604b8961170660c00011505e0b0001130560a00011104e0900010e2144208382304000082815000000817ecfb0003ad724001a4b2e000b95650005029980021d404000401eb3c20003f9d739a0003f1c33720003e87b0f41e43c0770ec1d43a1af34a000398710e01bc3706d3466880006c3426800006b33e6780006a33a670000690ce1983299b334000c89550004e8788001ac308000641702b80005b1482680005112a250000471262480003d1222400003303e23c4700002a04c090110202344600001e0340600b10c1f0050720d00001480e
  else 0x530a514828c510a114027e49c920002784e09b1342644c09712c25647c850002504909112023c4747b8e200046c678ba000464538920021fc3700022e1b435000228440878690cc000868650c4000858610bc0042e8560004242182e00041c0d806000413f97de001e5b95000d9d98800102c5d868001001f83e87c0f61e83c878606be4000775deb94000760e81cc390710e0b6d688000deb3d670000dcb35660000dab2d650000d81a8348680ceb25640000ccb1d6300057aa7c00269476001029d7000684b980027a43c000d918a0005d8b3000194590b1000190580af00016c570ad0001441e83305207c560ab0002a85380002a04c4e8930000480800f01c0340600b1121fc050750d600023811

def checked (c d n : ℕ) := verify c d n 1 0 (remove (mask 1) 1) (tape c)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma reach {d : ℕ} (l : 3 ≤ d) (r : d < 10) :
    ∃ c n, Guide c ∧ n ≤ 200 ∧ checked c d n = true := by
  interval_cases d
  · exact ⟨7,23,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨3,36,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨4,195,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨4,176,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨3,13,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨7,46,by unfold Guide; decide,by decide,by decide +kernel⟩
  · exact ⟨3,46,by unfold Guide; decide,by decide,by decide +kernel⟩

end Burst

/-! ## Relating the computation to the greedy sequence -/

namespace Burst

def At (A j u : ℕ) :=
  u < 2000 ∧ ((u = 0 ∧ Low j) ∨ (u ≠ 0 ∧ hit j = A+u))

def Stored (A j H : ℕ) := ∀ z < 2000, lit H z = true ↔ high z ∧ A+z ∉ terms j

structure State (A j u v H : ℕ) : Prop where
  left : At A j u
  right : At A (j+1) v
  stored : Stored A (j+2) H

lemma first_lit {H y z : ℕ} (h : H % 2^y = 0) (hz : lit H z = true) : y ≤ z := by
  by_contra! hl
  have hn := Nat.testBit_mod_two_pow H y z
  rw [lit_test] at hz
  simp [h,hl,hz] at hn

lemma lit_remove {H y z : ℕ} (h : lit H y = true) (hy : y ≠ 0) :
    lit (remove H y) z = true ↔ lit H z = true ∧ z ≠ y := by
  rw [remove,if_neg hy,lit_test,lit_test,Nat.testBit_xor,Nat.testBit_two_pow]
  rw [lit_test] at h
  by_cases hz : z = y
  · subst z
    simp [h]
  simp [hz,Ne.symm hz]

lemma lit_pool {c H u v z : ℕ} (hc : Guide c) (hz : z < 2000) :
    lit (pool c u v H) z = true ↔
      lit H z = true ∧ (need c u v = true → has z c) := by
  unfold pool
  split
  next h =>
    rw [lit_test,Nat.testBit_and, Bool.and_eq_true, ← lit_test,← lit_test,lit_mask (.inr hc) hz]
    simp [h]
  next h => simp [h]

lemma hit_high {A i c y : ℕ} (h : Runway c A i) (hy : y < 2000) :
    high (A+y) ↔ high y := by
  unfold high
  rw [h.profile y hy 1 (by decide)]
  simp

lemma update {A i c j H y : ℕ} (h : Runway c A i) (hs : Stored A j H)
    (hy : At A j y) (hl : y ≠ 0 → lit H y = true) :
    Stored A (j+1) (remove H y) := by
  intro z hz
  have he : A+z ∉ terms (j+1) ↔ A+z ≠ hit j ∧ A+z ∉ terms j := by
    change A+z ∉ hit j :: terms j ↔ _
    rw [List.mem_cons,not_or]
  rw [he]
  rcases hy.2 with ⟨rfl,hj⟩ | ⟨hu,hj⟩
  · rw [remove,if_pos rfl,hs z hz]
    refine ⟨fun ⟨hh,hn⟩ => ⟨hh,fun he => hj (he ▸ (hit_high h hz).mpr hh),hn⟩,
      fun ⟨hh,_,hn⟩ => ⟨hh,hn⟩⟩
  · rw [lit_remove (hl hu) hu,hs z hz,hj,show A+z ≠ A+y ↔ z ≠ y by omega]
    tauto

lemma initial {A i c : ℕ} (h : Runway c A i) :
    State A (i+1) 1 0 (remove (mask 1) 1) := by
  have he := h.leap
  have hs : Stored A (i+1) (mask 1) := by
    intro z hz
    have hh : A+z ∉ terms (i+1) := by
      apply unused_above
      · rw [he.left]
        exact he.lock.recd
      · have h₁ := hit_pos i
        rw [he.left] at h₁ ⊢
        omega
    rw [lit_mask (.inl rfl) hz,and_iff_left hh]
  have h₁ : At A (i+1) 1 := ⟨by decide,Or.inr ⟨by decide,he.right⟩⟩
  have h₂ : At A (i+2) 0 := ⟨by decide,Or.inl ⟨rfl,he.drop⟩⟩
  have hs' := update h hs h₁ (fun _ => (lit_mask (.inl rfl) (by decide : 1 < 2000)).mpr high_one)
  have hs'' := update (y := 0) h hs' h₂ (fun hn => False.elim (hn rfl))
  rw [remove,if_pos rfl] at hs''
  exact ⟨h₁,h₂,hs''⟩

end Burst

/-! ## Eligibility and minimality -/

namespace Burst

variable {A i c j u v H : ℕ}

lemma actual (hs : State A j u v H) (hu : u ≠ 0) (hv : v ≠ 0) :
    gap (j+2) = delta u v := by
  have e₁ := (hs.left.2.resolve_left (fun h => hu h.1)).2
  have e₂ := (hs.right.2.resolve_left (fun h => hv h.1)).2
  rw [gap_eq,e₁,e₂,delta]
  omega

lemma requests (h : Runway c A i) (hs : State A j u v H) (l : i ≤ j) (r : j+2 ≤ i+205)
    (hp : u ≠ 0 ∨ v ≠ 0) {d : ℕ} (hd : d = 1 ∨ d = c) :
    need d u v = true ↔ has (gap (j+2)) d := by
  rcases hs.left.2 with ⟨rfl,h₁⟩ | ⟨hu,h₁⟩ <;>
    rcases hs.right.2 with ⟨rfl,h₂⟩ | ⟨hv,h₂⟩
  · omega
  · obtain ⟨ht,hx,hy⟩ := h.pair j l (by omega) h₁ v hs.right.1
    rw [gap_eq,h₂,Nat.sub_eq_zero_of_le ht.le,add_zero]
    exact iff_of_true (by simp [need]) (hd.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy))
  · obtain ⟨ht,hx,hy⟩ := h.pair (j+1) (by omega) (by omega) h₂ u hs.left.1
    rw [gap_eq,h₁,Nat.sub_eq_zero_of_le ht.le,zero_add]
    exact iff_of_true (by simp [need]) (hd.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy))
  · have hd' : d = 1 ∨ Guide d := hd.imp_right fun (e : d = c) => e.symm ▸ h.guide
    have hb : delta u v < 2000 := by
      have := hs.left.1
      have := hs.right.1
      unfold delta
      omega
    rw [actual hs hu hv]
    simpa [need,hu,hv] using lit_mask hd' hb

lemma usable (h : Runway c A i) (hs : State A j u v H) (l : i ≤ j) (r : j+2 ≤ i+205)
    (hp : u ≠ 0 ∨ v ≠ 0) {z : ℕ} (hz : z < 2000) :
    lit (pool c u v H) z = true ↔
      (high z ∧ A+z ∉ terms (j+2)) ∧ (has (gap (j+2)) c → has z c) := by
  rw [lit_pool h.guide hz,hs.stored z hz,requests h hs l r hp (Or.inr rfl)]

lemma enough (h : Runway c A i) (hs : State A j u v H) (l : i ≤ j) (r : j+2 ≤ i+205)
    (hp : u ≠ 0 ∨ v ≠ 0) {z : ℕ} (hz : z < 2000)
    (hs' : lit (pool c u v H) z = true) : hit (j+2) ≤ A+z := by
  obtain ⟨⟨ht,hn⟩,hc⟩ := (usable h hs l r hp hz).mp hs'
  have ha := hit_pos i
  rw [h.leap.left] at ha
  apply le_choice (by omega) hn
  intro d hd
  rw [h.profile z hz d (Nat.digits_lt_base (by decide) hd)]
  rcases eq_or_ne d 1 with rfl | h₁
  · exact Or.inr ht
  rcases eq_or_ne d c with rfl | h₂
  · exact Or.inr (hc hd)
  exact Or.inl ⟨h₁,h₂⟩

lemma least (h : Runway c A i) (hs : State A j u v H) (l : i ≤ j) (r : j+2 ≤ i+205)
    (hp : u ≠ 0 ∨ v ≠ 0) (hh : need 1 u v = true) {y : ℕ} (hy : y < 2000)
    (hs' : lit (pool c u v H) y = true) (he : pool c u v H % 2^y = 0) :
    hit (j+2) = A+y := by
  have hi := enough h hs l r hp hy hs'
  have ht : High (j+2) := carry_digit ((requests h hs l r hp (.inl rfl)).mp hh)
  have hl : A ≤ hit (j+2) := by
    by_contra! hn
    exact fresh _ (term_mono (by omega : i+1 ≤ j+2)
      (h.leap.used (by have := hit_pos (j+2); omega) hn ht))
  let z := hit (j+2)-A
  have hz : z < 2000 := by unfold z; omega
  have hv : A+z = hit (j+2) := Nat.add_sub_of_le hl
  have hs₁ : lit (pool c u v H) z = true := by
    rw [usable h hs l r hp hz]
    refine ⟨⟨(hit_high h hz).mp (by rw [hv]; exact ht),by rw [hv]; exact fresh _⟩,?_⟩
    intro hq
    have hg : has (A+z) c := by rw [hv]; exact carry_digit hq
    exact ((h.profile z hz c h.guide.bounds.2).mp hg).resolve_left (fun t => t.2 rfl)
  have := first_lit he hs₁
  omega

end Burst

/-! ## Soundness of replay and conclusion -/

namespace Burst

variable {A i c j u v H : ℕ}

lemma advance (h : Runway c A i) (hs : State A j u v H) (l : i ≤ j) (r : j+2 ≤ i+205)
    {y : ℕ} (hy : legal c u v H y = true) :
    State A (j+1) v y (remove H y) := by
  simp only [legal,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at hy
  obtain ⟨⟨hp,hy⟩,he⟩ := hy
  suffices ht : At A (j+2) y ∧ (y ≠ 0 → lit H y = true) from
    ⟨hs.right,ht.1,update h hs.stored ht.1 ht.2⟩
  split at he
  next hh =>
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at he
    obtain ⟨⟨hy',hl⟩,hz⟩ := he
    exact ⟨⟨hy,Or.inr ⟨hy',least h hs l r hp hh hy hl hz⟩⟩,
      fun _ => ((lit_pool h.guide hy).mp hl).1⟩
  next hn =>
    rw [beq_iff_eq] at he
    have hg : ¬high (gap (j+2)) := fun hh => hn ((requests h hs l r hp (.inl rfl)).mpr hh)
    exact ⟨⟨hy,Or.inl ⟨he,h.falls _ (by omega) r hg⟩⟩,fun hn => False.elim (hn he)⟩

lemma replay (h : Runway c A i) {d n t : ℕ} (hs : State A j u v H)
    (l : i ≤ j) (r : j+n+2 ≤ i+205) (ht : verify c d n u v H t = true) :
    gap (j+n+2) = d := by
  induction n generalizing j u v H t with
  | zero =>
    simp only [verify,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ht
    exact (actual hs ht.1.1 ht.1.2).trans ht.2
  | succ n ih =>
    rw [verify,Bool.and_eq_true] at ht
    have hs' := advance h hs l (by omega) ht.1
    rw [show j+n.succ+2 = j+1+n+2 by omega]
    exact ih hs' (by omega) (by omega) ht.2

end Burst

/-- In fact single-digit differences suffice. -/
theorem last_seven {d : ℕ} (l : 3 ≤ d) (r : d < 10) (N : ℕ) :
    ∃ j, N ≤ j ∧ gap j = d := by
  obtain ⟨c,n,hc,hn,ht⟩ := Burst.reach l r
  obtain ⟨A,i,hi,hs⟩ := arbitrarily_late hc N
  exact ⟨i+1+n+2,by omega,Burst.replay hs (Burst.initial hs) (by omega) (by omega) ht⟩

theorem finish : OMA.R_oeis_a368559_R1.H2 := by
  intro d l r N
  obtain ⟨j,hj,he⟩ := last_seven l r N
  refine ⟨j,hj,?_⟩
  change ∀ e ∈ Nat.digits 10 (gap j), e = d
  rw [he,Nat.digits_of_lt 10 d (by omega) r]
  simp


end DigitReturn

theorem result : OMA.R_oeis_a368559_R1.H2 := by
  exact DigitReturn.finish

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a368559.main := OMA.R_oeis_a368559_R1.main Child0.result Child1.result
