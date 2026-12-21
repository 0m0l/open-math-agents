import FormalConjectures.OEIS.«4290»

-- Reduction OeisA4290.conjecture.R3 of Least positive multiple of $n$ in base 10 with digits 0 and 1
-- Credit: @Sovexe
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
Complete residue sets and periodic digit bounds for A004290

The two problems below concern completeness of a sequence in a cyclic group
and digit restrictions on periodic rational numbers. Both remain conjectural.

We use the benchmark proof from R1 (@cybergenesis621) and the core and digit
lemmas from R2 (@julianibarz). The stack construction extends the short-period
ideas on the desk, including @marcusbuffett's #9176 and @vovakirdan's prefix
transfer, to arbitrary column heights from two through nine.

H1 is a sufficient condition and could be stronger than the record claim.
It concerns the long-period regime. H2 concerns the complementary regime:
read off the digits of a rational number, then put the required number of
ones in each column. The case of at least nine full layers is unconditional.
-/

namespace OMA.R_OeisA4290_conjecture_R3

/-- Long periods. A sequence of L powers with no repetition among the powers
numbered 0 through floor(L/2) and no nonempty zero sum in the first half
should remain complete modulo c after two suitably chosen deletions.
Completeness concerns every residue. Only one will be needed in the proof. -/
def H1 : Prop :=
  ∀ k c e : ℕ, 0 < k → 0 < c → Nat.Coprime c 10 → e ≤ 3 →
    2 ^ e * c < 10 ^ k - 1 →
    let L := 9 * k - e
    (∀ h : ℕ, 0 < h → 2 * h ≤ L → ¬ c ∣ 10 ^ h - 1) →
    (∀ S : Finset ℕ, S ⊆ Finset.range (L / 2) → S.Nonempty →
      ¬ c ∣ ∑ i ∈ S, (10 : ℕ) ^ i) →
    ∃ u ∈ Finset.range L, ∃ v ∈ Finset.range L, u ≠ v ∧
      ∀ z : ZMod c, ∃ T : Finset ℕ, T ⊆ ((Finset.range L).erase u).erase v ∧
        (∑ i ∈ T, (10 : ZMod c) ^ i) = z

/-- Short periods. Among the fractions j/d, find a repeating h-digit block
with these individual digit bounds. The first digit after the decimal point
is indexed by h-1. The caps are balanced, between 2 and 9, and sum to L.
If e = 0 at least one digit must be strictly below its cap. The strict
cofactor cutoff is essential. Without it, h=2, t=1, e=0, d=11 would
demand a strict improvement for the benchmark 9. -/
def H2 : Prop :=
  ∀ h t e d : ℕ, 0 < h → e ≤ 3 → 0 < 9 * t + e → 9 * t + e ≤ 7 * h →
    0 < d → d ∣ 10 ^ h - 1 → 2 ^ e * ((10 ^ h - 1) / d) < 10 ^ (h - t) - 1 →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      let L := 9 * h - (9 * t + e)
      let x := j * 10 ^ h / d
      (∀ i < h, x / 10 ^ i % 10 ≤ (L + h - 1 - i) / h) ∧
      (e = 0 → ∃ i < h, x / 10 ^ i % 10 < (L + h - 1 - i) / h)

open Finset

private theorem sum_powers (l : ℕ) :
    ∑ i ∈ range l, (10 : ℕ) ^ i = (10 ^ l - 1) / 9 := by
  simpa using Nat.geomSum_eq (m := 10) (by norm_num) l

/-- Reduction from completeness to a nontrivial zero sum. -/
private theorem long_case (ha : H1) {k c e : ℕ} (hk : 0 < k) (hc : 0 < c)
    (hcop : Nat.Coprime c 10) (he : e ≤ 3) (hs : 2 ^ e * c < 10 ^ k - 1)
    (hper : ∀ h : ℕ, 0 < h → 2 * h ≤ 9 * k - e → ¬ c ∣ 10 ^ h - 1) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊂ range (9 * k - e) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  let L := 9 * k - e
  by_cases hshort : ∃ S : Finset ℕ, S ⊆ range (L / 2) ∧ S.Nonempty ∧
      c ∣ ∑ i ∈ S, (10 : ℕ) ^ i
  · obtain ⟨S, hS, hp, hd⟩ := hshort
    have sub : S ⊆ range L := hS.trans (range_mono (by omega))
    exact ⟨S, hp, (ssubset_iff_of_subset sub).mpr
      ⟨L / 2, mem_range.mpr (by dsimp [L]; omega), fun hx =>
        (lt_irrefl _) (mem_range.mp (hS hx))⟩, hd⟩
  obtain ⟨u, hu, v, hv, huv, cover⟩ := ha k c e hk hc hcop he hs hper
    (fun S hS hp hd => hshort ⟨S, hS, hp, hd⟩)
  obtain ⟨T, hT, hz⟩ := cover (-(10 : ZMod c) ^ u)
  have hsub : T ⊆ range L := hT.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hnot : u ∉ T := fun hx => (mem_erase.mp (mem_erase.mp (hT hx)).2).1 rfl
  have hskip : v ∉ insert u T := by
    rw [mem_insert]
    exact fun hh => hh.elim (Ne.symm huv) (fun hx => (mem_erase.mp (hT hx)).1 rfl)
  refine ⟨insert u T, insert_nonempty _ _, (ssubset_iff_of_subset
    (insert_subset hu hsub)).mpr ⟨v, hv, hskip⟩, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ c).mp
  rw [sum_insert hnot]
  push_cast
  rw [hz, add_neg_cancel]

private theorem expand (x : ℕ) : ∀ h : ℕ,
    ∑ i ∈ range h, (x / 10 ^ i % 10) * 10 ^ i = x % 10 ^ h := by
  intro h
  induction h with
  | zero => simp [Nat.mod_one]
  | succ h ih =>
    rw [sum_range_succ, ih, pow_succ]
    have eq := Nat.mod_add_div (x % (10 ^ h * 10)) (10 ^ h)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, mul_comm (10 ^ h) (x / 10 ^ h % 10)] at eq
    exact eq

private theorem fits {i j h L : ℕ} (hh : 0 < h) (hi : i < h) (_hL : h ≤ L) :
    j < (L + h - 1 - i) / h ↔ i + j * h < L := by
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hh, Nat.succ_mul]
  omega

/-- Use the lowest available slots in each column. Indices in a column
are h apart, so the chosen digits fold back to x modulo c. -/
private theorem place {h c L x e : ℕ} (hh : 0 < h) (hL : h ≤ L)
    (hper : c ∣ 10 ^ h - 1) (hp : 0 < x) (hx : x < 10 ^ h) (hd : c ∣ x)
    (hb : ∀ i < h, x / 10 ^ i % 10 ≤ (L + h - 1 - i) / h)
    (hs : e = 0 → ∃ i < h, x / 10 ^ i % 10 < (L + h - 1 - i) / h) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range L ∧
      (e = 0 → S ⊂ range L) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  let d := fun i : ℕ => x / 10 ^ i % 10
  let col := fun i : ℕ => (range (d i)).image (fun j => i + j * h)
  let S := (range h).biUnion col
  have rem {i j : ℕ} (hi : i < h) : (i + j * h) % h = i := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have idx {i y : ℕ} (hi : i < h) (hy : y ∈ col i) : y % h = i := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact rem hi
  have hexp : ∑ i ∈ range h, d i * 10 ^ i = x := (expand x h).trans (Nat.mod_eq_of_lt hx)
  have sub : S ⊆ range L := by
    intro y hy
    obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((fits hh (mem_range.mp hi) hL).mp
      (lt_of_lt_of_le (mem_range.mp hj) (hb i (mem_range.mp hi))))
  refine ⟨S, ?_, sub, ?_, ?_⟩
  · by_contra hn
    have hz : ∀ i ∈ range h, d i * 10 ^ i = 0 := by
      intro i hi
      by_cases h0 : d i = 0
      · rw [h0, zero_mul]
      exact False.elim (hn ⟨i + 0 * h, mem_biUnion.mpr ⟨i, hi, mem_image.mpr
        ⟨0, mem_range.mpr (Nat.pos_of_ne_zero h0), rfl⟩⟩⟩)
    exact hp.ne' (hexp.symm.trans (sum_eq_zero hz))
  · intro he
    obtain ⟨i, hi, hslot⟩ := hs he
    refine (ssubset_iff_of_subset sub).mpr
      ⟨i + d i * h, mem_range.mpr ((fits hh hi hL).mp hslot), ?_⟩
    intro hin
    obtain ⟨u, hu, hv⟩ := mem_biUnion.mp hin
    have hui : u = i := (idx (mem_range.mp hu) hv).symm.trans (rem hi)
    subst u
    obtain ⟨j, hj, heq⟩ := mem_image.mp hv
    have := Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel heq)
    exact (mem_range.mp hj).ne this
  · have hpow : (10 : ZMod c) ^ h = 1 := by
      have hm := (ZMod.natCast_eq_zero_iff _ c).mpr hper
      rw [Nat.cast_sub (Nat.one_le_pow h 10 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at hm
      exact hm
    have disj : (↑(range h) : Set ℕ).PairwiseDisjoint col := by
      intro i hi j hj hij
      exact disjoint_left.mpr fun y hy hz =>
        hij ((idx (mem_range.mp hi) hy).symm.trans (idx (mem_range.mp hj) hz))
    apply (ZMod.natCast_eq_zero_iff _ c).mp
    have hc := (ZMod.natCast_eq_zero_iff _ c).mpr hd
    rw [← hexp] at hc
    rw [show S = (range h).biUnion col from rfl, sum_biUnion disj]
    push_cast at hc ⊢
    refine Eq.trans (sum_congr rfl ?_) hc
    intro i _
    unfold col
    rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel h))]
    simp [pow_add, pow_mul', hpow]


/-- Full stacks require no hypothesis. When there are exactly nine layers,
the only block with no spare slot would be 10^k - 1 itself. -/
private theorem full_stack {k c h e : ℕ} (hc : 0 < c) (hh : 0 < h)
    (hp : c ∣ 10 ^ h - 1) (hs : 2 ^ e * c < 10 ^ k - 1)
    (hn : 9 * h ≤ 9 * k - e) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9 * k - e) ∧
      (e = 0 → S ⊂ range (9 * k - e)) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  have hten : 10 ≤ 10 ^ h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hh
  have hc' := Nat.le_of_dvd (by omega : 0 < 10 ^ h - 1) hp
  have caps (i : ℕ) (hi : i < h) : 9 ≤ (9 * k - e + h - 1 - i) / h := by
    rw [Nat.le_div_iff_mul_le hh]
    omega
  apply place hh (by omega) hp hc (by omega : c < 10 ^ h) (dvd_refl c)
  · intro i hi
    exact le_trans (by omega : c / 10 ^ i % 10 ≤ 9) (caps i hi)
  intro he
  by_cases hmore : 9 * h < 9 * k - e
  · have ht : 10 ≤ (9 * k - e + h - 1 - 0) / h := by
      rw [Nat.le_div_iff_mul_le hh]
      omega
    exact ⟨0, hh, by omega⟩
  by_contra! hall
  have hkh : k = h := by omega
  rw [hkh, he, pow_zero, one_mul] at hs
  have heq : c = ∑ i ∈ range h, 9 * 10 ^ i := by
    calc
      c = ∑ i ∈ range h, (c / 10 ^ i % 10) * 10 ^ i :=
        ((expand c h).trans (Nat.mod_eq_of_lt (by omega))).symm
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        have := caps i (mem_range.mp hi)
        have := hall i (mem_range.mp hi)
        rw [show c / 10 ^ i % 10 = 9 by omega]
  rw [← mul_sum, sum_powers, Nat.mul_div_cancel' (by
    simpa using Nat.sub_one_dvd_pow_sub_one 10 h)] at heq
  exact hs.ne heq

/-- If 10^h = cd + 1 then the first h places of j/d form exactly jc. -/
private theorem fraction_block {h c d j : ℕ} (eq : 10 ^ h = c * d + 1) (hj : j < d) :
    j * 10 ^ h / d = j * c := by
  rw [eq, mul_add, mul_one, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hj, zero_add]

private theorem short_case (hb : H2) {k c h e : ℕ} (hc : 0 < c) (hh : 0 < h)
    (he : e ≤ 3) (hp : c ∣ 10 ^ h - 1) (hs : 2 ^ e * c < 10 ^ k - 1)
    (hn : 2 * h ≤ 9 * k - e) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9 * k - e) ∧
      (e = 0 → S ⊂ range (9 * k - e)) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
  by_cases hnine : 9 * h ≤ 9 * k - e
  · exact full_stack hc hh hp hs hnine
  have hkh : k ≤ h := by omega
  let t := h - k
  have htk : t + k = h := Nat.sub_add_cancel hkh
  obtain ⟨d, hd⟩ := hp
  have hpow := Nat.one_le_pow h 10 (by decide)
  have eq : 10 ^ h = c * d + 1 := by omega
  have hdpos : 0 < d := by
    have ht : 10 ≤ 10 ^ h := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hh
    by_contra! hz
    rw [show d = 0 by omega, mul_zero] at hd
    omega
  have hsize : 2 ^ e * ((10 ^ h - 1) / d) < 10 ^ (h - t) - 1 := by
    rw [hd, Nat.mul_div_cancel _ hdpos, show h - t = k by omega]
    exact hs
  have hlen : 9 * h - (9 * t + e) = 9 * k - e := by omega
  obtain ⟨j, hj, hjd, ht⟩ := hb h t e d hh he (by omega) (by omega) hdpos
    ⟨c, hd.trans (mul_comm _ _)⟩ hsize
  dsimp only at ht
  rw [fraction_block eq hjd, hlen] at ht
  have hbound : j * c < 10 ^ h := by
    have hlt := Nat.mul_lt_mul_of_pos_right hjd hc
    rw [mul_comm d] at hlt
    omega
  exact place hh (by omega) ⟨d, hd⟩ (by positivity) hbound
    (dvd_mul_left c j) ht.1 ht.2


/- Benchmark proof from @cybergenesis621, OeisA4290.conjecture.R1. -/
open OeisA4290

private lemma nine_dvd_ten_pow_sub_one (m : ℕ) : 9 ∣ 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨q, hq⟩
    have hge : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by decide)
    refine ⟨10 * q + 1, ?_⟩
    rw [pow_succ']
    omega

private lemma nine_mul_repunit (m : ℕ) : 9 * ((10 ^ m - 1) / 9) = 10 ^ m - 1 :=
  Nat.mul_div_cancel' (nine_dvd_ten_pow_sub_one m)

private lemma repunit_succ (m : ℕ) :
    (10 ^ (m + 1) - 1) / 9 = 10 * ((10 ^ m - 1) / 9) + 1 := by
  have h1 := nine_mul_repunit (m + 1)
  have h2 := nine_mul_repunit m
  have hge : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
  rw [pow_succ'] at h1
  omega

private lemma repunit_pos {m : ℕ} (hm : 0 < m) : 0 < (10 ^ m - 1) / 9 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [repunit_succ]
  omega

private lemma digits_repunit (m : ℕ) :
    Nat.digits 10 ((10 ^ m - 1) / 9) = List.replicate m 1 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [repunit_succ, List.replicate_succ]
    have hpos : 0 < 10 * ((10 ^ r - 1) / 9) + 1 := by omega
    rw [Nat.digits_def' (by decide) hpos]
    have hmod : (10 * ((10 ^ r - 1) / 9) + 1) % 10 = 1 := by omega
    have hdiv : (10 * ((10 ^ r - 1) / 9) + 1) / 10 = (10 ^ r - 1) / 9 := by omega
    rw [hmod, hdiv, ih]

private lemma repunit_digits_01 (m : ℕ) :
    ∀ d ∈ Nat.digits 10 ((10 ^ m - 1) / 9), d = 0 ∨ d = 1 := by
  intro d hd
  rw [digits_repunit, List.mem_replicate] at hd
  exact Or.inr hd.2

private lemma ten_pow_sub_one_dvd_repunit_nine (k : ℕ) :
    10 ^ k - 1 ∣ (10 ^ (9 * k) - 1) / 9 := by
  let B := 10 ^ k
  have hB : 1 ≤ B := Nat.one_le_pow k 10 (by decide)
  let S := ∑ j ∈ Finset.range 9, B ^ j
  have hgeom : (B - 1) * S = B ^ 9 - 1 := by
    have h1 : S * (B - 1) = B ^ 9 - 1 := by
      dsimp [S]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
      have hB1 : 1 ≤ B := hB
      have hB2 : B ≤ B ^ 2 := by nlinarith
      zify [hB, Nat.one_le_pow 9 B (by omega)]
      ring
    linarith
  have hS_mod9 : S % 9 = 0 := by
    have hB_mod : B % 9 = 1 := by
      have h9 := nine_dvd_ten_pow_sub_one k
      rcases h9 with ⟨q, hq⟩
      have : B = 9 * q + 1 := by omega
      omega
    have hpow_mod : ∀ j : ℕ, (B ^ j) % 9 = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, Nat.mul_mod, ih, hB_mod]
    dsimp [S]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := hpow_mod 0
    have h1 := hpow_mod 1
    have h2 := hpow_mod 2
    have h3 := hpow_mod 3
    have h4 := hpow_mod 4
    have h5 := hpow_mod 5
    have h6 := hpow_mod 6
    have h7 := hpow_mod 7
    have h8 := hpow_mod 8
    omega
  have h9S : 9 ∣ S := Nat.dvd_of_mod_eq_zero hS_mod9
  rcases h9S with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have h9r : 9 * ((10 ^ (9 * k) - 1) / 9) = 10 ^ (9 * k) - 1 := nine_mul_repunit (9 * k)
  have hpow9 : 10 ^ (9 * k) = B ^ 9 := by dsimp [B]; rw [← pow_mul, mul_comm]
  have hmul : 9 * ((10 ^ (9 * k) - 1) / 9) = 9 * ((10 ^ k - 1) * q) := by
    calc 9 * ((10 ^ (9 * k) - 1) / 9) = 10 ^ (9 * k) - 1 := h9r
      _ = B ^ 9 - 1 := by rw [hpow9]
      _ = (B - 1) * S := hgeom.symm
      _ = (B - 1) * (9 * q) := by rw [hq]
      _ = 9 * ((10 ^ k - 1) * q) := by dsimp [B]; ring
  omega

private lemma le_repunit_of_digits_01 :
    ∀ k x : ℕ, x < 10 ^ k → (∀ d ∈ Nat.digits 10 x, d = 0 ∨ d = 1) → x ≤ (10 ^ k - 1) / 9 := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    simp at hx
    omega
  | succ r ih =>
    intro x hx hdig
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · exact Nat.zero_le _
    · have hd := Nat.digits_def' (by decide : 2 ≤ 10) hx_pos
      have hmod01 : x % 10 = 0 ∨ x % 10 = 1 := by
        apply hdig (x % 10)
        rw [hd]
        exact List.Mem.head _
      have hdiv01 : ∀ d ∈ Nat.digits 10 (x / 10), d = 0 ∨ d = 1 := by
        intro d hd'
        apply hdig d
        rw [hd]
        exact List.Mem.tail _ hd'
      have hdiv_lt : x / 10 < 10 ^ r := by
        rw [pow_succ'] at hx
        omega
      have hdiv_le : x / 10 ≤ (10 ^ r - 1) / 9 := ih (x / 10) hdiv_lt hdiv01
      rw [repunit_succ]
      omega

private lemma mod_div_digits_01 {k : ℕ} :
    ∀ x : ℕ, (∀ d ∈ Nat.digits 10 x, d = 0 ∨ d = 1) →
      (∀ d ∈ Nat.digits 10 (x % 10 ^ k), d = 0 ∨ d = 1) ∧
      (∀ d ∈ Nat.digits 10 (x / 10 ^ k), d = 0 ∨ d = 1) := by
  induction k with
  | zero =>
    intro x hx
    exact ⟨by simp [Nat.mod_one], by simpa using hx⟩
  | succ r ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp
    · have hd := Nat.digits_def' (by decide : 2 ≤ 10) hx_pos
      have hmod10 : x % 10 = 0 ∨ x % 10 = 1 :=
        hx (x % 10) (by rw [hd]; exact List.Mem.head _)
      have hdiv10 : ∀ d ∈ Nat.digits 10 (x / 10), d = 0 ∨ d = 1 := fun d hd' =>
        hx d (by rw [hd]; exact List.Mem.tail _ hd')
      obtain ⟨hrm, hrd⟩ := ih (x / 10) hdiv10
      have hdiv_eq : x / 10 ^ (r + 1) = (x / 10) / 10 ^ r := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hmod_eq : x % 10 ^ (r + 1) = 10 * ((x / 10) % 10 ^ r) + x % 10 := by
        have h1 := Nat.div_add_mod x 10
        have h2 := Nat.div_add_mod (x / 10) (10 ^ r)
        have h3 := Nat.div_add_mod x (10 ^ (r + 1))
        have h4 : 10 ^ (r + 1) * (x / 10 ^ (r + 1)) = 10 * (10 ^ r * ((x / 10) / 10 ^ r)) := by
          rw [hdiv_eq, pow_succ', mul_assoc]
        omega
      refine ⟨?_, by rw [hdiv_eq]; exact hrd⟩
      rw [hmod_eq]
      intro d hd'
      rcases Nat.eq_zero_or_pos (10 * ((x / 10) % 10 ^ r) + x % 10) with hzero | hpos
      · rw [hzero, Nat.digits_zero] at hd'; simp at hd'
      · rw [Nat.digits_def' (by decide : 2 ≤ 10) hpos] at hd'
        have hm1 : (10 * ((x / 10) % 10 ^ r) + x % 10) % 10 = x % 10 := by omega
        have hd1 : (10 * ((x / 10) % 10 ^ r) + x % 10) / 10 = (x / 10) % 10 ^ r := by omega
        rw [hm1, hd1] at hd'
        rcases List.mem_cons.mp hd' with rfl | htail
        · exact hmod10
        · exact hrm d htail

private lemma digits_base_pow_le_repunit {k : ℕ} (hk : 1 ≤ k) :
    ∀ x : ℕ, (∀ d ∈ Nat.digits 10 x, d = 0 ∨ d = 1) →
      ∀ b ∈ Nat.digits (10 ^ k) x, b ≤ (10 ^ k - 1) / 9 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx b hb
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp at hb
    · have hbase : 2 ≤ 10 ^ k := by
        calc 2 ≤ 10 ^ 1 := by decide
          _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.digits_def' hbase hx_pos] at hb
      obtain ⟨hm01, hd01⟩ := mod_div_digits_01 (k := k) x hx
      rcases List.mem_cons.mp hb with rfl | htail
      · exact le_repunit_of_digits_01 k (x % 10 ^ k) (Nat.mod_lt x (Nat.pow_pos (by decide))) hm01
      · exact ih (x / 10 ^ k) (Nat.div_lt_self hx_pos (by omega)) hd01 b htail

private lemma digits_sum_mod_eq {B : ℕ} (hB : 2 ≤ B) :
    ∀ x : ℕ, x % (B - 1) = (Nat.digits B x).sum % (B - 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp
    · rw [Nat.digits_def' hB hx_pos, List.sum_cons]
      have hlt : x / B < x := Nat.div_lt_self hx_pos (by omega)
      have hih := ih (x / B) hlt
      have hdiv : x = (x / B) * (B - 1) + (x / B + x % B) := by
        have := Nat.div_add_mod x B
        have h1 : B * (x / B) = (x / B) * (B - 1) + x / B := by
          obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
        omega
      calc x % (B - 1)
          = ((x / B) * (B - 1) + (x / B + x % B)) % (B - 1) := by rw [← hdiv]
        _ = (x / B + x % B) % (B - 1) := by rw [Nat.mul_add_mod_self_right]
        _ = ((x / B) % (B - 1) + (x % B) % (B - 1)) % (B - 1) := by rw [Nat.add_mod]
        _ = ((Nat.digits B (x / B)).sum % (B - 1) + (x % B) % (B - 1)) % (B - 1) := by rw [hih]
        _ = ((Nat.digits B (x / B)).sum + x % B) % (B - 1) := by rw [← Nat.add_mod]
        _ = (x % B + (Nat.digits B (x / B)).sum) % (B - 1) := by rw [add_comm]

private lemma ofDigits_eq_repunit_of_all_eq {k : ℕ} (_hk : 1 ≤ k) :
    ∀ l : List ℕ, l.length = 9 → (∀ b ∈ l, b = (10 ^ k - 1) / 9) →
      Nat.ofDigits (10 ^ k) l = (10 ^ (9 * k) - 1) / 9 := by
  intro l hlen hall
  have hrep : l = List.replicate 9 ((10 ^ k - 1) / 9) :=
    List.eq_replicate_iff.mpr ⟨hlen, hall⟩
  rw [hrep]
  have h9 : 9 * Nat.ofDigits (10 ^ k) (List.replicate 9 ((10 ^ k - 1) / 9)) = 10 ^ (9 * k) - 1 := by
    simp only [List.replicate_succ, List.replicate_zero, Nat.ofDigits_cons, Nat.ofDigits_nil,
      mul_zero, add_zero]
    have h9k := nine_mul_repunit k
    have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    have hpow : 10 ^ (9 * k) = (10 ^ k) ^ 9 := by rw [← pow_mul, mul_comm]
    rw [hpow]
    zify [h1, Nat.one_le_pow 9 (10 ^ k) (by omega)] at h9k ⊢
    set B : ℤ := (10 ^ k : ℤ)
    set r : ℤ := (B - 1) / 9
    have hfact : 9 * (r + B * (r + B * (r + B * (r + B * (r + B * (r + B * (r + B * (r + B * r)))))))) =
        (9 * r) * (1 + B + B ^ 2 + B ^ 3 + B ^ 4 + B ^ 5 + B ^ 6 + B ^ 7 + B ^ 8) := by ring
    rw [hfact, h9k]
    ring
  have h9r := nine_mul_repunit (9 * k)
  omega

private lemma list_mem_le_sum : ∀ {xs : List ℕ} {b : ℕ}, b ∈ xs → b ≤ xs.sum
  | [], _, hb => absurd hb (by simp)
  | y :: ys, b, hb => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | htail
    · omega
    · have := list_mem_le_sum htail; omega

private lemma list_sum_le_len_mul : ∀ {xs : List ℕ} {C : ℕ}, (∀ x ∈ xs, x ≤ C) → xs.sum ≤ xs.length * C
  | [], _, _ => by simp
  | y :: ys, C, h => by
    simp only [List.sum_cons, List.length_cons, add_mul, one_mul]
    have hy : y ≤ C := h y (List.Mem.head _)
    have hys : ys.sum ≤ ys.length * C := list_sum_le_len_mul fun z hz => h z (List.Mem.tail _ hz)
    omega

private lemma a_ten_pow_sub_one (k : ℕ) :
    a (10 ^ k - 1) = (10 ^ (9 * k) - 1) / 9 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using OeisA4290.a_0
  · have hbase : 2 ≤ 10 ^ k := by
      calc 2 ≤ 10 ^ 1 := by decide
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hmem : (10 ^ (9 * k) - 1) / 9 ∈
        { m : ℕ | 0 < m ∧ (10 ^ k - 1) ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 } :=
      ⟨repunit_pos (by omega), ten_pow_sub_one_dvd_repunit_nine k, repunit_digits_01 (9 * k)⟩
    have hmin : ∀ m ∈ { m : ℕ | 0 < m ∧ (10 ^ k - 1) ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 },
        (10 ^ (9 * k) - 1) / 9 ≤ m := by
      intro m ⟨hm_pos, hdvd, hdig⟩
      let L := Nat.digits (10 ^ k) m
      have hL_le : ∀ b ∈ L, b ≤ (10 ^ k - 1) / 9 := digits_base_pow_le_repunit hk m hdig
      have hsum_mod : L.sum % (10 ^ k - 1) = 0 := by
        rw [← digits_sum_mod_eq hbase m]
        exact Nat.mod_eq_zero_of_dvd hdvd
      have hL_nonempty : L ≠ [] := by
        intro hnil
        have hm0 : m = 0 := by
          rw [← Nat.ofDigits_digits (10 ^ k) m]
          change Nat.ofDigits (10 ^ k) L = 0
          rw [hnil]; rfl
        omega
      have hsum_pos : 0 < L.sum := by
        by_contra h0
        have hsum0 : L.sum = 0 := by omega
        have hall0 : ∀ b ∈ L, b = 0 := by
          intro b hb
          have hle := list_mem_le_sum hb
          omega
        have hlast_ne0 : L.getLast hL_nonempty ≠ 0 :=
          Nat.getLast_digit_ne_zero (10 ^ k) hm_pos.ne'
        exact hlast_ne0 (hall0 _ (List.getLast_mem hL_nonempty))
      have hsum_ge : 10 ^ k - 1 ≤ L.sum :=
        Nat.le_of_dvd hsum_pos (Nat.dvd_of_mod_eq_zero hsum_mod)
      have hsum_ub : L.sum ≤ L.length * ((10 ^ k - 1) / 9) := list_sum_le_len_mul hL_le
      have h9rk : 9 * ((10 ^ k - 1) / 9) = 10 ^ k - 1 := nine_mul_repunit k
      have hrk_pos : 0 < (10 ^ k - 1) / 9 := repunit_pos hk
      have hlen_ge9 : 9 ≤ L.length := by
        have : 9 * ((10 ^ k - 1) / 9) ≤ L.length * ((10 ^ k - 1) / 9) := by omega
        exact Nat.le_of_mul_le_mul_right this hrk_pos
      rcases eq_or_lt_of_le hlen_ge9 with hlen9 | hlen_gt9
      · have hall_eq : ∀ b ∈ L, b = (10 ^ k - 1) / 9 := by
          intro b hb
          by_contra hne
          have hlt : b < (10 ^ k - 1) / 9 := lt_of_le_of_ne (hL_le b hb) hne
          have hstrict : L.sum < L.length * ((10 ^ k - 1) / 9) := by
            have hlt_aux : ∀ xs : List ℕ, (∀ x ∈ xs, x ≤ (10 ^ k - 1) / 9) →
                (∃ x ∈ xs, x < (10 ^ k - 1) / 9) → xs.sum < xs.length * ((10 ^ k - 1) / 9) := by
              intro xs
              induction xs with
              | nil => intro _ ⟨_, hx, _⟩; simp at hx
              | cons y ys ihy =>
                intro hle' hex'
                simp only [List.sum_cons, List.length_cons, add_mul, one_mul]
                have hy_le : y ≤ (10 ^ k - 1) / 9 := hle' y (List.Mem.head _)
                have hys_le : ∀ z ∈ ys, z ≤ (10 ^ k - 1) / 9 := fun z hz => hle' z (List.Mem.tail _ hz)
                rcases hex' with ⟨z, hz, hzlt⟩
                rcases List.mem_cons.mp hz with rfl | hztail
                · have hys_sum : ys.sum ≤ ys.length * ((10 ^ k - 1) / 9) := list_sum_le_len_mul hys_le
                  omega
                · have := ihy hys_le ⟨z, hztail, hzlt⟩
                  omega
            exact hlt_aux L hL_le ⟨b, hb, hlt⟩
          rw [← hlen9] at hstrict
          omega
        have hm_eq : m = (10 ^ (9 * k) - 1) / 9 := by
          rw [← Nat.ofDigits_digits (10 ^ k) m]
          exact ofDigits_eq_repunit_of_all_eq hk L hlen9.symm hall_eq
        omega
      · have hlen_ge10 : 10 ≤ L.length := by omega
        have hpow_le_mul : (10 ^ k) ^ L.length ≤ 10 ^ k * m :=
          Nat.base_pow_length_digits_le (10 ^ k) m (by omega) hm_pos.ne'
        have hpow10 : 10 ^ k * (10 ^ k) ^ 9 ≤ (10 ^ k) ^ L.length := by
          have : 10 ^ k * (10 ^ k) ^ 9 = (10 ^ k) ^ 10 := by rw [← pow_succ']
          rw [this]
          exact Nat.pow_le_pow_right (by omega) hlen_ge10
        have hm_ge : (10 ^ k) ^ 9 ≤ m :=
          Nat.le_of_mul_le_mul_left (le_trans hpow10 hpow_le_mul) (Nat.pow_pos (by decide))
        have h9r := nine_mul_repunit (9 * k)
        have hpow_eq : (10 ^ k) ^ 9 = 10 ^ (9 * k) := by rw [← pow_mul, mul_comm]
        omega
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨(10 ^ (9 * k) - 1) / 9, hmem⟩ hmin)

/- Binary digit and core transfer lemmas from @julianibarz, OeisA4290.conjecture.R2. -/
private theorem split_repunit (e l : ℕ) :
    (10 ^ (e + l) - 1) / 9 = (10 ^ e - 1) / 9 + 10 ^ e * ((10 ^ l - 1) / 9) := by
  rw [← sum_powers, ← sum_powers, ← sum_powers, sum_range_add]
  simp only [pow_add, mul_sum]

private theorem sum_powers_strict {S T : Finset ℕ} (h : S ⊂ T) :
    (∑ i ∈ S, (10 : ℕ) ^ i) < ∑ i ∈ T, 10 ^ i := by
  obtain ⟨i, hi, hnot⟩ := exists_of_ssubset h
  exact sum_lt_sum_of_subset h.subset hi hnot (by positivity) (fun _ _ _ => Nat.zero_le _)

private theorem shift_lt_repunit {e l L m : ℕ} (hlen : e + l ≤ L)
    (hm : m ≤ (10 ^ l - 1) / 9) (hstrict : e = 0 → m < (10 ^ l - 1) / 9) :
    10 ^ e * m < (10 ^ L - 1) / 9 := by
  have hmono : (10 ^ (e + l) - 1) / 9 ≤ (10 ^ L - 1) / 9 :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hlen) 1)
  apply lt_of_lt_of_le _ hmono
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using hstrict rfl
  · rw [split_repunit]
    have hle := Nat.mul_le_mul_left (10 ^ e) hm
    have hpos := repunit_pos he
    omega

private theorem digits_append {m b : ℕ} (hb : b = 0 ∨ b = 1)
    (hm : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∀ d ∈ Nat.digits 10 (b + 10 * m), d = 0 ∨ d = 1 := by
  by_cases hz : b = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  · rw [Nat.digits_add 10 (by norm_num) b m (by omega) (by tauto)]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | ht
    · exact hb
    · exact hm d ht

private theorem digits_binary_sum (l : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∀ d ∈ Nat.digits 10 (∑ i ∈ range l, b i * 10 ^ i), d = 0 ∨ d = 1 := by
  induction l generalizing b with
  | zero => simp
  | succ l ih =>
    have hsplit : ∑ i ∈ range (l + 1), b i * 10 ^ i
        = b 0 + 10 * ∑ i ∈ range l, b (i + 1) * 10 ^ i := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hsplit]
    exact digits_append (hb 0) (ih (fun i => b (i + 1)) fun i => hb (i + 1))

private theorem digits_sum_powers {l : ℕ} {S : Finset ℕ} (hS : S ⊆ range l) :
    ∀ d ∈ Nat.digits 10 (∑ i ∈ S, 10 ^ i), d = 0 ∨ d = 1 := by
  have heq : (range l).filter (· ∈ S) = S := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩
  have h := digits_binary_sum l (fun i => if i ∈ S then 1 else 0)
    (fun i => by split <;> simp)
  simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, heq] using h

private theorem digits_shift {m e : ℕ} (hm : 0 < m)
    (hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) :
    ∀ d ∈ Nat.digits 10 (10 ^ e * m), d = 0 ∨ d = 1 := by
  rw [Nat.digits_base_pow_mul (by norm_num) hm]
  simp only [List.mem_append, List.mem_replicate]
  rintro d (⟨_, rfl⟩ | h)
  · exact Or.inl rfl
  · exact hd d h

private theorem coprime_core (n : ℕ) (hn : 0 < n) :
    ∃ c a b : ℕ, 0 < c ∧ Nat.Coprime c 10 ∧ n = 2 ^ a * 5 ^ b * c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      obtain ⟨c, a, b, hc, hcop, heq⟩ := ih m (by omega) (by omega)
      refine ⟨c, a + 1, b, hc, hcop, ?_⟩
      rw [heq, pow_succ]
      ring
    by_cases h5 : 5 ∣ n
    · obtain ⟨m, rfl⟩ := h5
      obtain ⟨c, a, b, hc, hcop, heq⟩ := ih m (by omega) (by omega)
      refine ⟨c, a, b + 1, hc, hcop, ?_⟩
      rw [heq, pow_succ]
      ring
    have hcop2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hcop5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
    exact ⟨n, 0, 0, hn, hcop2.mul_right hcop5, by simp⟩

private theorem small_core_witness (ha : H1) (hb : H2) {k c e : ℕ} (hk : 0 < k)
    (hc : 0 < c) (hcop : Nat.Coprime c 10) (he : e ≤ 3)
    (hsize : 2 ^ e * c < 10 ^ k - 1) :
    ∃ m : ℕ, 0 < m ∧ c ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
      10 ^ e * m < (10 ^ (9 * k) - 1) / 9 := by
  have avail : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9 * k - e) ∧
      (e = 0 → S ⊂ range (9 * k - e)) ∧ c ∣ ∑ i ∈ S, 10 ^ i := by
    by_cases h : ∃ t : ℕ, 0 < t ∧ 2 * t ≤ 9 * k - e ∧ c ∣ 10 ^ t - 1
    · obtain ⟨t, ht, hlen, hp⟩ := h
      exact short_case hb hc ht he hp hsize hlen
    · obtain ⟨S, hp, hs, hd⟩ := long_case ha hk hc hcop he hsize
        (fun t ht hlen hd => h ⟨t, ht, hlen, hd⟩)
      exact ⟨S, hp, hs.subset, fun _ => hs, hd⟩
  obtain ⟨S, hne, hsub, hproper, hd⟩ := avail
  refine ⟨_, sum_pos (fun _ _ => by positivity) hne,
    hd, digits_sum_powers hsub, ?_⟩
  apply shift_lt_repunit (l := 9 * k - e) (by omega)
  · rw [← sum_powers]
    exact sum_le_sum_of_subset hsub
  · intro he0
    rw [← sum_powers]
    exact sum_powers_strict (hproper he0)

private theorem below_repunit (ha₁ : H1) (hb₂ : H2) (k n : ℕ) (hn : 0 < n) (hlt : n < 10 ^ k - 1) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
      m < (10 ^ (9 * k) - 1) / 9 := by
  induction k generalizing n with
  | zero => simp at hlt
  | succ k ih =>
    -- These factors divide 10^4 and reduce the modulus to below the preceding cutoff.
    have peel (f : ℕ) (hf : 16 ≤ f) (hfd : f ∣ 10 ^ (4 : ℕ)) (hfn : f ∣ n) :
        ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
          m < (10 ^ (9 * (k + 1)) - 1) / 9 := by
      obtain ⟨v, rfl⟩ := hfn
      have hv : 0 < v := Nat.pos_of_mul_pos_left hn
      have hlarge : 16 * v ≤ f * v := Nat.mul_le_mul_right v hf
      have hk : 0 < k := by
        by_contra! hk
        have heq : k = 0 := by omega
        simp [heq] at hlt
        omega
      have hB : 10 ≤ (10 : ℕ) ^ k := by
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 10) (show 1 ≤ k by omega)
      have hsmaller : v < 10 ^ k - 1 := by
        rw [pow_succ'] at hlt
        omega
      obtain ⟨m, hm, hdiv, hdig, hbound⟩ := ih v hv hsmaller
      exact ⟨10 ^ 4 * m, by positivity, Nat.mul_dvd_mul hfd hdiv, digits_shift hm hdig,
        shift_lt_repunit (l := 9 * k) (by omega) hbound.le (by omega)⟩
    by_cases h16 : 16 ∣ n
    · exact peel 16 (by norm_num) (by norm_num) h16
    by_cases h625 : 625 ∣ n
    · exact peel 625 (by norm_num) (by norm_num) h625
    obtain ⟨c, a, b, hc, hcop, heq⟩ := coprime_core n hn
    have ha : a ≤ 3 := by
      by_contra! ha
      apply h16
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow 2 (show 4 ≤ a by omega)) _) _
    have hb : b ≤ 3 := by
      by_contra! hb
      apply h625
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow 5 (show 4 ≤ b by omega)) _) _
    let e := max a b
    have he : e ≤ 3 := max_le ha hb
    -- At fixed e, the pure power of 2 is the smallest factor requiring e zeros.
    have h2e : 2 ^ e ≤ (2 : ℕ) ^ a * 5 ^ b := by
      dsimp [e]
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact (Nat.pow_le_pow_left (by norm_num : 2 ≤ 5) b).trans
          (Nat.le_mul_of_pos_left _ (by positivity))
      · rw [max_eq_left h]
        exact Nat.le_mul_of_pos_right _ (by positivity)
    have hdiv : 2 ^ a * 5 ^ b ∣ 10 ^ e := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      exact Nat.mul_dvd_mul (pow_dvd_pow 2 (le_max_left a b)) (pow_dvd_pow 5 (le_max_right a b))
    obtain ⟨m, hm, hcm, hd, hbound⟩ := small_core_witness ha₁ hb₂ (by omega) hc hcop he
      ((Nat.mul_le_mul_right c h2e).trans_lt (heq ▸ hlt))
    exact ⟨10 ^ e * m, by positivity, heq ▸ Nat.mul_dvd_mul hdiv hcm, digits_shift hm hd, hbound⟩

theorem main : H1 → H2 → type_of% @OeisA4290.conjecture := by
  intro h1 h2 k n hn
  rw [a_ten_pow_sub_one k]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [OeisA4290.a_0]
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    exact repunit_pos (by omega)
  · obtain ⟨m, hm, hd, hbits, hlt⟩ := below_repunit h1 h2 k n hpos hn
    have hle : OeisA4290.a n ≤ m := Nat.sInf_le ⟨hm, hd, hbits⟩
    exact hle.trans_lt hlt

end OMA.R_OeisA4290_conjecture_R3
