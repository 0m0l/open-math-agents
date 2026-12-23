-- Credit: @MBimrose
import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1
import Mathlib

/-!
# Reduction `R2` of `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2.H4.R1.H2`

Two coarse dimension hypotheses for the high-lift bijective down-set (BD) inequality:
`H1` is the `d = 3` instance and `H2` is every `d ≥ 4` instance.  The proof below gives a
compact Apéry-set derivation of the exact parent statement from those two inputs.
-/

open AddSubmonoid WilfNumericalSemigroupConjecture
open scoped BigOperators

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2

def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (L : Finset (Fin 3 → ℕ)) (a : Fin 3 → ℕ),
  (∀ i, m < a i) →
  L.card = m →
  (∀ x ∈ L, ∀ y : Fin 3 → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
  (∀ x ∈ L, ∀ y ∈ L,
    (∑ i : Fin 3, x i * a i) % m = (∑ i : Fin 3, y i * a i) % m → x = y) →
  ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin 3, x i * a i) ≤ N) →
  (∃ x ∈ L, N ≤ ∑ i : Fin 3, x i * a i) →
  2 * (3 + 1) * (∑ x ∈ L, ∑ i : Fin 3, x i * a i) ≤
    2 * m * 3 * (N + 1 - m) + (3 + 1) * m * (m - 1)

def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
  ∀ (m : ℕ), 1 ≤ m →
  ∀ (L : Finset (Fin d → ℕ)) (a : Fin d → ℕ),
  (∀ i, m < a i) →
  L.card = m →
  (∀ x ∈ L, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
  (∀ x ∈ L, ∀ y ∈ L,
    (∑ i : Fin d, x i * a i) % m = (∑ i : Fin d, y i * a i) % m → x = y) →
  ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin d, x i * a i) ≤ N) →
  (∃ x ∈ L, N ≤ ∑ i : Fin d, x i * a i) →
  2 * (d + 1) * (∑ x ∈ L, ∑ i : Fin d, x i * a i) ≤
    2 * m * d * (N + 1 - m) + (d + 1) * m * (m - 1)

namespace WilfBridge

variable {S : AddSubmonoid ℕ}

/-- Minimal positive element (multiplicity). -/
private noncomputable def mult (S : AddSubmonoid ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∈ S}

/-- Minimal positive generators (atoms). -/
private def Gen (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b

private lemma pos_mem_exists (hS : S.IsNumericalSemigroup) :
    ∃ x : ℕ, 0 < x ∧ x ∈ S :=
  ⟨S.conductor + 1, by omega, hS.mem_of_conductor_le (by omega)⟩

private lemma mult_pos_mem (hS : S.IsNumericalSemigroup) :
    0 < mult S ∧ mult S ∈ S :=
  Nat.sInf_mem (pos_mem_exists hS)

private lemma mult_le_of_mem (_hS : S.IsNumericalSemigroup) {x : ℕ} (hx : 0 < x ∧ x ∈ S) :
    mult S ≤ x :=
  Nat.sInf_le hx

private lemma mult_gen (hS : S.IsNumericalSemigroup) : Gen S (mult S) := by
  refine ⟨(mult_pos_mem hS).1, (mult_pos_mem hS).2, ?_⟩
  rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
  have hle := mult_le_of_mem hS ⟨hb, hbS⟩
  omega

private lemma gen_lt_cond (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {x : ℕ} (hx : Gen S x) : x < 2 * S.conductor := by
  by_contra hge
  have hxge : 2 * S.conductor ≤ x := by omega
  have hcS : S.conductor ∈ S := hS.mem_of_conductor_le le_rfl
  have hbpos : 0 < x - S.conductor := by omega
  have hbS : x - S.conductor ∈ S :=
    hS.mem_of_conductor_le (by omega : S.conductor ≤ x - S.conductor)
  have heq : x = S.conductor + (x - S.conductor) := by omega
  exact hx.2.2 ⟨S.conductor, x - S.conductor, hc, hbpos, hcS, hbS, heq⟩

private noncomputable def atomFinset (S : AddSubmonoid ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range (2 * S.conductor)).filter (fun x => Gen S x)

private lemma embeddingDim_eq_atomCard (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    S.embeddingDim = (atomFinset S).card := by
  classical
  have hset : {x : ℕ | Gen S x} = ((atomFinset S : Finset ℕ) : Set ℕ) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (gen_lt_cond hS hc hx), hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  change {x : ℕ | Gen S x}.ncard = (atomFinset S).card
  rw [hset, Set.ncard_coe_finset]

private lemma mult_mem_atomFinset (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    mult S ∈ atomFinset S := by
  classical
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (gen_lt_cond hS hc (mult_gen hS)), mult_gen hS⟩

private noncomputable def otherDim (S : AddSubmonoid ℕ) : ℕ :=
  ((atomFinset S).erase (mult S)).card

private noncomputable def genEquiv (S : AddSubmonoid ℕ) :
    Fin (otherDim S) ≃ ↥((atomFinset S).erase (mult S)) :=
  (Finset.equivFin _).symm

private noncomputable def gen (S : AddSubmonoid ℕ) (i : Fin (otherDim S)) : ℕ :=
  (genEquiv S i : ℕ)

private lemma otherDim_add_one (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    otherDim S + 1 = S.embeddingDim := by
  classical
  have hcard := Finset.card_erase_of_mem (mult_mem_atomFinset hS hc)
  have hpos : 0 < (atomFinset S).card :=
    Finset.card_pos.mpr ⟨mult S, mult_mem_atomFinset hS hc⟩
  rw [embeddingDim_eq_atomCard hS hc]
  unfold otherDim
  omega

private lemma gen_gen (_hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    Gen S (gen S i) := by
  classical
  have hi : gen S i ∈ (atomFinset S).erase (mult S) :=
    ((genEquiv S) i).2
  exact (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2

private lemma gen_ne_mult (_hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    gen S i ≠ mult S := by
  classical
  exact (Finset.mem_erase.mp ((genEquiv S i).2)).1

private lemma gen_pos (hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    0 < gen S i := (gen_gen hS i).1

private lemma gen_mem (hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    gen S i ∈ S := (gen_gen hS i).2.1

private lemma gen_gt_mult (hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    mult S < gen S i := by
  have hpos := gen_pos hS i
  have hle := mult_le_of_mem hS ⟨hpos, gen_mem hS i⟩
  have hne := gen_ne_mult hS i
  omega


private lemma nat_mul_mem (_hS : S.IsNumericalSemigroup) {a : ℕ} (ha : a ∈ S) (n : ℕ) :
    n * a ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.succ_mul]
      exact AddSubmonoid.add_mem S ih ha

private noncomputable def wt (S : AddSubmonoid ℕ) (x : Fin (otherDim S) → ℕ) : ℕ :=
  ∑ i, x i * gen S i

private lemma wt_mem (hS : S.IsNumericalSemigroup) (x : Fin (otherDim S) → ℕ) :
    wt S x ∈ S := by
  unfold wt
  exact AddSubmonoid.sum_mem S (fun i _ => nat_mul_mem hS (gen_mem hS i) (x i))

private lemma gen_closure_eq (_hS : S.IsNumericalSemigroup) :
    AddSubmonoid.closure {x : ℕ | Gen S x} = S := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    intro x hx
    exact hx.2.1
  · intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
        by_cases h0 : n = 0
        · subst h0
          exact AddSubmonoid.zero_mem _
        · by_cases hg : Gen S n
          · exact AddSubmonoid.subset_closure hg
          · have hnpos : 0 < n := Nat.pos_of_ne_zero h0
            have hsplit : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ n = a + b := by
              by_contra hno
              exact hg ⟨hnpos, hn, hno⟩
            obtain ⟨a, b, ha, hb, haS, hbS, rfl⟩ := hsplit
            exact AddSubmonoid.add_mem _ (ih a (by omega) haS) (ih b (by omega) hbS)

/-- Every element of `S` is a nonnegative combination of the multiplicity and the other atoms. -/
private lemma rep_by_gens (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {s : ℕ} (hs : s ∈ S) :
    ∃ (q : ℕ) (x : Fin (otherDim S) → ℕ), s = q * mult S + wt S x := by
  classical
  have hsclos : s ∈ AddSubmonoid.closure {x : ℕ | Gen S x} := by
    rw [gen_closure_eq hS]
    exact hs
  refine AddSubmonoid.closure_induction
    (motive := fun s _ => ∃ (q : ℕ) (x : Fin (otherDim S) → ℕ),
      s = q * mult S + wt S x) ?_ ?_ ?_ hsclos
  · intro a ha
    by_cases ham : a = mult S
    · subst ham
      exact ⟨1, fun _ => 0, by simp [wt]⟩
    · have haF : a ∈ atomFinset S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (gen_lt_cond hS hc ha), ha⟩
      have haE : a ∈ (atomFinset S).erase (mult S) :=
        Finset.mem_erase.mpr ⟨ham, haF⟩
      let j : Fin (otherDim S) := (genEquiv S).symm ⟨a, haE⟩
      have hgenj : gen S j = a := by
        unfold gen
        exact congrArg Subtype.val ((genEquiv S).apply_symm_apply ⟨a, haE⟩)
      refine ⟨0, Pi.single j 1, ?_⟩
      rw [zero_mul, zero_add]
      unfold wt
      rw [Finset.sum_eq_single j]
      · simp [hgenj]
      · intro b _ hbj
        simp [Pi.single_eq_of_ne hbj]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
  · exact ⟨0, fun _ => 0, by simp [wt]⟩
  · intro a b ha hb iha ihb
    obtain ⟨qa, xa, rfl⟩ := iha
    obtain ⟨qb, xb, rfl⟩ := ihb
    refine ⟨qa + qb, xa + xb, ?_⟩
    unfold wt
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

/-- Least element of `S` in the residue class `r` modulo the multiplicity. -/
private noncomputable def ap (S : AddSubmonoid ℕ) (r : Fin (mult S)) : ℕ :=
  sInf {w : ℕ | w ∈ S ∧ w % mult S = r.val}

private lemma ap_nonempty (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) :
    {w : ℕ | w ∈ S ∧ w % mult S = r.val}.Nonempty := by
  let k := S.conductor / mult S + 1
  refine ⟨r.val + mult S * k, ?_, ?_⟩
  · apply hS.mem_of_conductor_le
    have hm : 0 < mult S := (mult_pos_mem hS).1
    have hdiv := Nat.div_add_mod S.conductor (mult S)
    have hmod := Nat.mod_lt S.conductor hm
    have hk : S.conductor < mult S * k := by
      unfold k
      calc S.conductor = mult S * (S.conductor / mult S) + S.conductor % mult S := by omega
        _ < mult S * (S.conductor / mult S) + mult S := by omega
        _ = mult S * (S.conductor / mult S + 1) := by ring
    omega
  · have hmod : (r.val + mult S * k) % mult S = r.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    simpa using hmod

private lemma ap_mem (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) : ap S r ∈ S :=
  (Nat.sInf_mem (ap_nonempty hS r)).1

private lemma ap_mod (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) :
    ap S r % mult S = r.val :=
  (Nat.sInf_mem (ap_nonempty hS r)).2

private lemma ap_le (_hS : S.IsNumericalSemigroup) (r : Fin (mult S)) {w : ℕ}
    (hwS : w ∈ S) (hwmod : w % mult S = r.val) : ap S r ≤ w :=
  Nat.sInf_le ⟨hwS, hwmod⟩

private lemma ap_injective (hS : S.IsNumericalSemigroup) : Function.Injective (ap S) := by
  intro r r' h
  have hmod := congrArg (fun x => x % mult S) h
  simp only [ap_mod hS] at hmod
  exact Fin.ext hmod


private lemma ap_bound (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    (r : Fin (mult S)) : ap S r ≤ S.conductor + mult S - 1 := by
  by_contra hle
  have hm : 0 < mult S := (mult_pos_mem hS).1
  have hge : S.conductor + mult S ≤ ap S r := by omega
  have hsubS : ap S r - mult S ∈ S := hS.mem_of_conductor_le (by omega)
  have hwm : mult S ≤ ap S r := by omega
  have hsubmod : (ap S r - mult S) % mult S = r.val := by
    rw [← Nat.mod_eq_sub_mod hwm, ap_mod hS r]
  have hle' := ap_le hS r hsubS hsubmod
  omega

private lemma cond_pred_not_mem (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    S.conductor - 1 ∉ S := by
  intro hmem
  have hp : ∀ n : ℕ, S.conductor - 1 ≤ n → n ∈ S := by
    intro n hn
    by_cases hn' : n = S.conductor - 1
    · simpa [hn'] using hmem
    · exact hS.mem_of_conductor_le (by omega)
  have hle : S.conductor ≤ S.conductor - 1 :=
    Nat.sInf_le (show S.conductor - 1 ∈ {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} from hp)
  omega

private lemma ap_exists_max (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    ∃ r : Fin (mult S), ap S r = S.conductor + mult S - 1 := by
  have hm : 0 < mult S := (mult_pos_mem hS).1
  let w := S.conductor + mult S - 1
  have hwS : w ∈ S := hS.mem_of_conductor_le (by omega)
  let r : Fin (mult S) := ⟨w % mult S, Nat.mod_lt w hm⟩
  have hle : ap S r ≤ w := ap_le hS r hwS rfl
  refine ⟨r, le_antisymm (ap_bound hS hc r) ?_⟩
  by_contra hnot
  have hlt : ap S r < w := by omega
  have hmod_eq : w % mult S = ap S r % mult S := by
    rw [ap_mod hS r]
  have hdiff : (w - ap S r) % mult S = 0 :=
    Nat.sub_mod_eq_zero_of_mod_eq hmod_eq
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiff
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    omega
  have hweq : w = mult S * k + ap S r := by
    have := Nat.eq_add_of_sub_eq (by omega : ap S r ≤ w) hk
    simpa [mul_comm] using this
  have hkdec : mult S * k = mult S * (k - 1) + mult S := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  have hmem : w - mult S ∈ S := by
    have heq : w - mult S = ap S r + mult S * (k - 1) := by
      rw [hweq, hkdec]
      omega
    rw [heq]
    exact AddSubmonoid.add_mem S (ap_mem hS r)
      (by simpa [mul_comm] using nat_mul_mem hS (mult_pos_mem hS).2 (k - 1))
  have hc1 : w - mult S = S.conductor - 1 := by omega
  rw [hc1] at hmem
  exact cond_pred_not_mem hS hc hmem

private lemma ap_rep (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    (r : Fin (mult S)) :
    ∃ x : Fin (otherDim S) → ℕ, ap S r = wt S x := by
  obtain ⟨q, x, hq⟩ := rep_by_gens hS hc (ap_mem hS r)
  by_cases hq0 : q = 0
  · exact ⟨x, by simpa [hq0] using hq⟩
  · exfalso
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    have hm : 0 < mult S := (mult_pos_mem hS).1
    have hw_eq : ap S r = q * mult S + wt S x := hq
    have hmul : q * mult S = (q - 1) * mult S + mult S := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    have hsub_eq : ap S r - mult S = (q - 1) * mult S + wt S x := by
      rw [hw_eq, hmul]
      omega
    have hsubS : ap S r - mult S ∈ S := by
      rw [hsub_eq]
      exact AddSubmonoid.add_mem S
        (nat_mul_mem hS (mult_pos_mem hS).2 (q - 1)) (wt_mem hS x)
    have hwm : mult S ≤ ap S r := by
      rw [hw_eq, hmul]
      omega
    have hsubmod : (ap S r - mult S) % mult S = r.val := by
      rw [← Nat.mod_eq_sub_mod hwm, ap_mod hS r]
    have hle := ap_le hS r hsubS hsubmod
    omega

/-- Gaps of `S`, as the nonmembers below the conductor. -/
private noncomputable def gaps (S : AddSubmonoid ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range S.conductor).filter (fun x => x ∉ S)

private noncomputable def gapNum (S : AddSubmonoid ℕ) : ℕ := (gaps S).card

private lemma cond_eq_sporadic_add_gap (_hS : S.IsNumericalSemigroup) :
    S.conductor = sporadicCount S + gapNum S := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range S.conductor) (p := fun x => x ∈ S)
  have hcard : (Finset.range S.conductor).card = S.conductor := Finset.card_range _
  unfold sporadicCount gapNum gaps
  omega

private lemma ap_decomp (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) :
    ap S r = r.val + mult S * (ap S r / mult S) := by
  have h := Nat.div_add_mod (ap S r) (mult S)
  rw [ap_mod hS r] at h
  omega

private lemma gap_iff_lt_ap (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) {x : ℕ}
    (hxmod : x % mult S = r.val) :
    x ∈ gaps S ↔ x < ap S r := by
  classical
  constructor
  · intro hx
    have hxnot : x ∉ S := (Finset.mem_filter.mp hx).2
    by_contra hle
    have hxge : ap S r ≤ x := by omega
    have hmod : ap S r % mult S = x % mult S := by
      rw [ap_mod hS r, hxmod]
    have hdiff : (x - ap S r) % mult S = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiff
    have hxeq : x = mult S * k + ap S r := by
      have := Nat.eq_add_of_sub_eq hxge hk
      simpa [mul_comm] using this
    have hxS : x ∈ S := by
      rw [hxeq]
      exact AddSubmonoid.add_mem S
        (by simpa [mul_comm] using nat_mul_mem hS (mult_pos_mem hS).2 k)
        (ap_mem hS r)
    exact hxnot hxS
  · intro hlt
    have hxnot : x ∉ S := by
      intro hxS
      have := ap_le hS r hxS hxmod
      omega
    have hxC : x < S.conductor := by
      by_contra hnot
      exact hxnot (hS.mem_of_conductor_le (by omega))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxC, hxnot⟩

private lemma gap_fiber_card (hS : S.IsNumericalSemigroup) (r : Fin (mult S)) :
    ((gaps S).filter (fun x => x % mult S = r.val)).card = ap S r / mult S := by
  classical
  have hm : 0 < mult S := (mult_pos_mem hS).1
  let k := ap S r / mult S
  have hdecomp : ap S r = r.val + mult S * k := by
    have h := Nat.div_add_mod (ap S r) (mult S)
    rw [ap_mod hS r] at h
    exact h.symm.trans (Nat.add_comm _ _)
  have hset : (gaps S).filter (fun x => x % mult S = r.val) =
      (Finset.range k).image (fun t => r.val + mult S * t) := by
    ext x
    constructor
    · intro hx
      have hxmod : x % mult S = r.val := (Finset.mem_filter.mp hx).2
      have hxgap : x ∈ gaps S := (Finset.mem_filter.mp hx).1
      have hxlt : x < ap S r := (gap_iff_lt_ap hS r hxmod).mp hxgap
      let t := x / mult S
      have hxeq : x = mult S * t + r.val := by
        have hd := Nat.div_add_mod x (mult S)
        rw [hxmod] at hd
        exact hd.symm
      have ht : t < k := by
        have h1 : mult S * t + r.val < r.val + mult S * k := by
          rw [← hxeq, ← hdecomp]
          exact hxlt
        have h2 : mult S * t < mult S * k := by omega
        exact Nat.lt_of_mul_lt_mul_left h2
      exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, by omega⟩
    · intro hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      have htlt : t < k := Finset.mem_range.mp ht
      have hxmod : (r.val + mult S * t) % mult S = r.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      have hxlt : r.val + mult S * t < ap S r := by
        rw [hdecomp]
        have hmul : mult S * t < mult S * k := Nat.mul_lt_mul_of_pos_left htlt hm
        omega
      have hxgap : r.val + mult S * t ∈ gaps S :=
        (gap_iff_lt_ap hS r hxmod).mpr hxlt
      exact Finset.mem_filter.mpr ⟨hxgap, hxmod⟩
  rw [hset, Finset.card_image_of_injOn]
  · simp [k]
  · intro a _ b _ hab
    have h : r.val + mult S * a = r.val + mult S * b := hab
    exact Nat.mul_left_cancel hm (Nat.add_left_cancel h)

private lemma gapNum_eq_sum_div (hS : S.IsNumericalSemigroup) :
    gapNum S = ∑ r : Fin (mult S), ap S r / mult S := by
  classical
  have hm : 0 < mult S := (mult_pos_mem hS).1
  let f : ℕ → Fin (mult S) := fun x => ⟨x % mult S, Nat.mod_lt x hm⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := gaps S) (t := Finset.univ) (f := f)
    (fun x _ => Finset.mem_univ _)
  unfold gapNum
  calc
    (gaps S).card = ∑ b : Fin (mult S), {a ∈ gaps S | f a = b}.card := by
      simpa using hfib
    _ = ∑ r : Fin (mult S), ap S r / mult S := by
      apply Finset.sum_congr rfl
      intro r _
      have hset : {a ∈ gaps S | f a = r} =
          (gaps S).filter (fun x => x % mult S = r.val) := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, congrArg Fin.val hx.2⟩
        · intro hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, Fin.ext hx.2⟩
      rw [hset]
      exact gap_fiber_card hS r

private lemma sum_ap_selmer (hS : S.IsNumericalSemigroup) :
    2 * (∑ r : Fin (mult S), ap S r) =
      mult S * (mult S - 1) + 2 * mult S * gapNum S := by
  classical
  have hpoint : ∀ r : Fin (mult S),
      ap S r = r.val + mult S * (ap S r / mult S) := ap_decomp hS
  have hsum1 : (∑ r : Fin (mult S), ap S r) =
      (∑ r : Fin (mult S), r.val) +
        mult S * (∑ r : Fin (mult S), ap S r / mult S) := by
    calc
      ∑ r : Fin (mult S), ap S r
          = ∑ r : Fin (mult S), (r.val + mult S * (ap S r / mult S)) :=
        Finset.sum_congr rfl (fun r _ => hpoint r)
      _ = (∑ r : Fin (mult S), r.val) +
            ∑ r : Fin (mult S), mult S * (ap S r / mult S) :=
        Finset.sum_add_distrib
      _ = (∑ r : Fin (mult S), r.val) +
            mult S * ∑ r : Fin (mult S), ap S r / mult S := by
        rw [Finset.mul_sum]
  have hg := gapNum_eq_sum_div hS
  have hsumval : (∑ r : Fin (mult S), r.val) * 2 = mult S * (mult S - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (mult S)]
    exact Finset.sum_range_id_mul_two (mult S)
  have hsum1' : (∑ r : Fin (mult S), ap S r) =
      (∑ r : Fin (mult S), r.val) + mult S * gapNum S := by
    rw [hsum1, ← hg]
  rw [hsum1']
  calc
    2 * ((∑ r : Fin (mult S), r.val) + mult S * gapNum S)
        = 2 * (∑ r : Fin (mult S), r.val) + 2 * (mult S * gapNum S) := by ring
    _ = mult S * (mult S - 1) + 2 * mult S * gapNum S := by
      rw [← hsumval]
      ring

private lemma arith_reduce
    (m e c n g W N : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e)
    (hN : N + 1 = c + m)
    (hselmer : 2 * W = m * (m - 1) + 2 * m * g)
    (hcount : c = n + g)
    (hbd : 2 * e * W ≤
      2 * m * (e - 1) * (N + 1 - m) + e * m * (m - 1)) :
    c ≤ e * n := by
  have hNc : N + 1 - m = c := by omega
  have hW : 2 * e * W = e * m * (m - 1) + 2 * (e * m * g) := by
    calc
      2 * e * W = e * (2 * W) := by ring
      _ = e * (m * (m - 1) + 2 * m * g) := by rw [hselmer]
      _ = e * m * (m - 1) + 2 * (e * m * g) := by ring
  have hbd' : e * m * (m - 1) + 2 * (e * m * g) ≤
      e * m * (m - 1) + 2 * m * (e - 1) * c := by
    calc
      e * m * (m - 1) + 2 * (e * m * g)
          = 2 * e * W := by rw [hW]
      _ ≤ 2 * m * (e - 1) * (N + 1 - m) + e * m * (m - 1) := hbd
      _ = e * m * (m - 1) + 2 * m * (e - 1) * c := by
        rw [hNc]
        ring
  have h1 : 2 * (e * m * g) ≤ 2 * m * (e - 1) * c :=
    Nat.le_of_add_le_add_left hbd'
  have h1' : (2 * m) * (e * g) ≤ (2 * m) * ((e - 1) * c) := by
    calc
      (2 * m) * (e * g) = 2 * (e * m * g) := by ring
      _ ≤ 2 * m * (e - 1) * c := h1
      _ = (2 * m) * ((e - 1) * c) := by ring
  have h2 : e * g ≤ (e - 1) * c :=
    Nat.le_of_mul_le_mul_left h1' (by omega : 0 < 2 * m)
  have hec : e * c = e * n + e * g := by
    rw [hcount]
    ring
  have hsub : (e - 1) * c + c = e * c := by
    have he1 : e - 1 + 1 = e := by omega
    calc
      (e - 1) * c + c = (e - 1 + 1) * c := by ring
      _ = e * c := by rw [he1]
  have h3 : (e - 1) * c + c ≤ (e - 1) * c + e * n := by
    calc
      (e - 1) * c + c = e * c := hsub
      _ = e * n + e * g := hec
      _ ≤ e * n + (e - 1) * c := Nat.add_le_add_left h2 (e * n)
      _ = (e - 1) * c + e * n := by ring
  exact Nat.le_of_add_le_add_left h3

/-- The finite set of Apéry values. -/
private noncomputable def apImage (S : AddSubmonoid ℕ) : Finset ℕ :=
  Finset.univ.image (ap S)

private noncomputable def toF (S : AddSubmonoid ℕ)
    (x : Fin (otherDim S) → ℕ) : Fin (otherDim S) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm x

private lemma toF_apply (S : AddSubmonoid ℕ) (x : Fin (otherDim S) → ℕ)
    (i : Fin (otherDim S)) : toF S x i = x i := by
  unfold toF
  have h := Equiv.apply_symm_apply
    (Finsupp.equivFunOnFinite (α := Fin (otherDim S)) (M := ℕ)) x
  exact congrFun h i

private lemma toF_injective (S : AddSubmonoid ℕ) : Function.Injective (toF S) := by
  intro x y h
  funext i
  have := congrArg (fun f => f i) h
  rw [toF_apply, toF_apply] at this
  exact this

private noncomputable def fw (S : AddSubmonoid ℕ) (f : Fin (otherDim S) →₀ ℕ) : ℕ :=
  ∑ i, f i * gen S i

private lemma fw_toF (S : AddSubmonoid ℕ) (x : Fin (otherDim S) → ℕ) :
    fw S (toF S x) = wt S x := by
  unfold fw wt
  apply Finset.sum_congr rfl
  intro i _
  rw [toF_apply]

private lemma fw_add (S : AddSubmonoid ℕ) (f g : Fin (otherDim S) →₀ ℕ) :
    fw S (f + g) = fw S f + fw S g := by
  simp only [fw, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]


private lemma fw_gen_pos (hS : S.IsNumericalSemigroup) (i : Fin (otherDim S)) :
    0 < gen S i := gen_pos hS i

private noncomputable def weightBox (S : AddSubmonoid ℕ) (w : ℕ) :
    Finset (Fin (otherDim S) →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin (otherDim S) => Finset.range (w + 1))).map
    ⟨toF S, toF_injective S⟩

private lemma mem_weightBox_of_fw (hS : S.IsNumericalSemigroup) {w : ℕ}
    {f : Fin (otherDim S) →₀ ℕ} (hf : fw S f = w) : f ∈ weightBox S w := by
  classical
  simp only [weightBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨f, fun i => ?_, by simp [toF]⟩
  have hsingle : f i * gen S i ≤ fw S f :=
    Finset.single_le_sum (f := fun j => f j * gen S j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h1 : f i ≤ f i * gen S i := Nat.le_mul_of_pos_right _ (fw_gen_pos hS i)
  omega

private noncomputable def weightFiber (S : AddSubmonoid ℕ) (w : ℕ) :
    Finset (Fin (otherDim S) →₀ ℕ) :=
  (weightBox S w).filter (fun f => fw S f = w)

private lemma mem_weightFiber_iff (hS : S.IsNumericalSemigroup) {w : ℕ}
    {f : Fin (otherDim S) →₀ ℕ} :
    f ∈ weightFiber S w ↔ fw S f = w := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨mem_weightBox_of_fw hS h, h⟩

private lemma weightFiber_nonempty (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {w : ℕ} (hw : w ∈ apImage S) : (weightFiber S w).Nonempty := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨x, hx⟩ := ap_rep hS hc r
  refine ⟨toF S x, (mem_weightFiber_iff hS).mpr ?_⟩
  rw [fw_toF, hx]

private noncomputable def rep (S : AddSubmonoid ℕ) (w : ℕ) : Fin (otherDim S) →₀ ℕ := by
  classical
  exact if h : (weightFiber S w).Nonempty then
    ofLex (((weightFiber S w).image toLex).min' (h.image toLex))
  else 0

private lemma rep_spec (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) {w : ℕ}
    (hw : w ∈ apImage S) :
    fw S (rep S w) = w ∧
      ∀ f : Fin (otherDim S) →₀ ℕ, fw S f = w → toLex (rep S w) ≤ toLex f := by
  classical
  have hne := weightFiber_nonempty hS hc hw
  have hmem := Finset.min'_mem ((weightFiber S w).image toLex) (hne.image toLex)
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := Finset.mem_image.mp hmem
  have hrep : rep S w = f₀ := by
    simp only [rep, dif_pos hne]
    rw [← hf₀_eq]
    rfl
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hrep]
    exact (mem_weightFiber_iff hS).mp hf₀
  · simp only [rep, dif_pos hne, toLex_ofLex]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨f, (mem_weightFiber_iff hS).mpr hf, rfl⟩)

private noncomputable def repFun (S : AddSubmonoid ℕ) (w : ℕ) : Fin (otherDim S) → ℕ :=
  fun i => rep S w i

private lemma repFun_weight (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {w : ℕ} (hw : w ∈ apImage S) : wt S (repFun S w) = w := by
  have h := (rep_spec hS hc hw).1
  exact h

private lemma repFun_injOn (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    Set.InjOn (repFun S) (↑(apImage S) : Set ℕ) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := repFun_weight hS hc (by simpa using hw₁)
  have h2 := repFun_weight hS hc (by simpa using hw₂)
  have hw := congrArg (wt S) heq
  rw [h1, h2] at hw
  exact hw

private lemma repFun_min (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {w : ℕ} (hw : w ∈ apImage S) :
    ∀ f : Fin (otherDim S) →₀ ℕ, fw S f = w → toLex (rep S w) ≤ toLex f :=
  (rep_spec hS hc hw).2

private noncomputable def apDown (S : AddSubmonoid ℕ) : Finset (Fin (otherDim S) → ℕ) :=
  (apImage S).image (repFun S)

private lemma apDown_card (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    (apDown S).card = mult S := by
  classical
  unfold apDown
  rw [Finset.card_image_of_injOn (repFun_injOn hS hc)]
  unfold apImage
  rw [Finset.card_image_of_injOn]
  · simp
  · intro r₁ _ r₂ _ h
    exact ap_injective hS h


private lemma mem_apDown_rep (S : AddSubmonoid ℕ) {x : Fin (otherDim S) → ℕ}
    (hx : x ∈ apDown S) : ∃ r : Fin (mult S), x = repFun S (ap S r) := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨r, rfl⟩

private lemma apDown_sum (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    (∑ x ∈ apDown S, ∑ i : Fin (otherDim S), x i * gen S i) =
      ∑ r : Fin (mult S), ap S r := by
  classical
  have hsumwt : (∑ x ∈ apDown S, ∑ i : Fin (otherDim S), x i * gen S i) =
      ∑ x ∈ apDown S, wt S x := rfl
  rw [hsumwt]
  unfold apDown
  rw [Finset.sum_image (repFun_injOn hS hc)]
  calc
    ∑ w ∈ apImage S, wt S (repFun S w) = ∑ w ∈ apImage S, w :=
      Finset.sum_congr rfl (fun w hw => repFun_weight hS hc hw)
    _ = ∑ r : Fin (mult S), ap S r := by
      unfold apImage
      rw [Finset.sum_image (fun r _ r' _ h => ap_injective hS h)]


private lemma toLex_add_le_iff {d : ℕ} {f g z : Fin d →₀ ℕ} :
    toLex (f + z) ≤ toLex (g + z) ↔ toLex f ≤ toLex g := by
  suffices h : ∀ u v : Fin d →₀ ℕ,
      toLex (u + z) < toLex (v + z) ↔ toLex u < toLex v by
    rw [← not_lt, ← not_lt, h]
  intro u v
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨i, hbefore, hil⟩
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      have h := hbefore k hk
      change (u + z) k = (v + z) k at h
      rw [Finsupp.add_apply, Finsupp.add_apply] at h
      exact Nat.add_right_cancel h
    · have h := hil
      change (u + z) i < (v + z) i at h
      rw [Finsupp.add_apply, Finsupp.add_apply] at h
      exact Nat.lt_of_add_lt_add_right h
  · rintro ⟨i, hbefore, hil⟩
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      change (u + z) k = (v + z) k
      rw [Finsupp.add_apply, Finsupp.add_apply]
      have hh := hbefore k hk
      change u k = v k at hh
      rw [hh]
    · change (u + z) i < (v + z) i
      rw [Finsupp.add_apply, Finsupp.add_apply]
      have hh := hil
      change u i < v i at hh
      exact Nat.add_lt_add_right hh (z i)

private lemma eq_ap_of_no_sub (hS : S.IsNumericalSemigroup) {v : ℕ} (hv : v ∈ S)
    (hno : ∀ s' : ℕ, s' ∈ S → s' + mult S ≠ v) :
    ap S ⟨v % mult S, Nat.mod_lt _ (mult_pos_mem hS).1⟩ = v := by
  have hm : 0 < mult S := (mult_pos_mem hS).1
  let r : Fin (mult S) := ⟨v % mult S, Nat.mod_lt _ hm⟩
  have hle : ap S r ≤ v := ap_le hS r hv rfl
  by_contra hne
  have hlt : ap S r < v := lt_of_le_of_ne hle hne
  have hmod_eq : v % mult S = ap S r % mult S := by
    rw [ap_mod hS r]
  have hdiff : (v - ap S r) % mult S = 0 :=
    Nat.sub_mod_eq_zero_of_mod_eq hmod_eq
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiff
  have hkpos : 0 < k := by
    by_contra hk0
    have hkz : k = 0 := by omega
    subst hkz
    omega
  have hv_eq : v = mult S * k + ap S r := by
    have := Nat.eq_add_of_sub_eq (le_of_lt hlt) hk
    simpa [mul_comm] using this
  have hk_eq : mult S * k = mult S * (k - 1) + mult S := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  let s' : ℕ := mult S * (k - 1) + ap S r
  have hs'S : s' ∈ S := by
    exact AddSubmonoid.add_mem S
      (by simpa [mul_comm] using nat_mul_mem hS (mult_pos_mem hS).2 (k - 1))
      (ap_mem hS r)
  have hsum : s' + mult S = v := by
    rw [hv_eq, hk_eq]
    simp only [s']
    omega
  exact hno s' hs'S hsum

private lemma apDown_down (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {x y : Fin (otherDim S) → ℕ} (hx : x ∈ apDown S)
    (hyx : ∀ i, y i ≤ x i) : y ∈ apDown S := by
  classical
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  have hw_ap : w ∈ apImage S := hw
  have hxwt : wt S (repFun S w) = w := repFun_weight hS hc hw_ap
  let yF : Fin (otherDim S) →₀ ℕ := toF S y
  let xF : Fin (otherDim S) →₀ ℕ := rep S w
  let z : Fin (otherDim S) →₀ ℕ := xF - yF
  have hyz : yF + z = xF := by
    ext i
    simp only [z, Finsupp.add_apply, Finsupp.tsub_apply, yF, xF, toF_apply]
    exact Nat.add_sub_of_le (hyx i)
  have hdecomp : wt S y + fw S z = w := by
    calc
      wt S y + fw S z = fw S yF + fw S z := by rw [fw_toF]
      _ = fw S (yF + z) := (fw_add S yF z).symm
      _ = fw S xF := by rw [hyz]
      _ = w := (rep_spec hS hc hw_ap).1
  have hno : ∀ s' : ℕ, s' ∈ S → s' + mult S ≠ wt S y := by
    intro s' hs' hEq
    have hzS : fw S z ∈ S := by
      change wt S (fun i => z i) ∈ S
      exact wt_mem hS (fun i => z i)
    have hs'z : s' + fw S z ∈ S := AddSubmonoid.add_mem S hs' hzS
    have hdecomp' : (s' + fw S z) + mult S = w := by omega
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hw_ap
    rw [← hr] at hdecomp'
    have hmod_eq : (s' + fw S z) % mult S = r.val := by
      have h := congrArg (fun t => t % mult S) hdecomp'
      rw [Nat.add_mod_right, ap_mod hS r] at h
      exact h
    have hle := ap_le hS r hs'z hmod_eq
    rw [hr] at hle
    have hm : 0 < mult S := (mult_pos_mem hS).1
    omega
  have hy_ap : wt S y ∈ apImage S := by
    let ry : Fin (mult S) := ⟨wt S y % mult S, Nat.mod_lt _ (mult_pos_mem hS).1⟩
    refine Finset.mem_image.mpr ⟨ry, Finset.mem_univ ry, ?_⟩
    exact eq_ap_of_no_sub hS (wt_mem hS y) hno
  have hwy : fw S (rep S (wt S y)) = wt S y := (rep_spec hS hc hy_ap).1
  have hmin_y : ∀ f : Fin (otherDim S) →₀ ℕ, fw S f = wt S y →
      toLex (rep S (wt S y)) ≤ toLex f := (rep_spec hS hc hy_ap).2
  have hF_eq : rep S (wt S y) = yF := by
    apply toLex.injective
    refine le_antisymm ?_ ?_
    · apply hmin_y yF
      rw [fw_toF]
    · rw [← toLex_add_le_iff (z := z), hyz]
      apply repFun_min hS hc hw_ap
      rw [fw_add, hwy]
      exact hdecomp
  have hy_rep : y = repFun S (wt S y) := by
    funext i
    have h := congrArg (fun f : Fin (otherDim S) →₀ ℕ => f i) hF_eq
    simpa [yF, toF_apply, repFun] using h.symm
  exact Finset.mem_image.mpr ⟨wt S y, hy_ap, hy_rep.symm⟩

private lemma apDown_mod_inj (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {x y : Fin (otherDim S) → ℕ} (hx : x ∈ apDown S) (hy : y ∈ apDown S)
    (hmod : (∑ i : Fin (otherDim S), x i * gen S i) % mult S =
      (∑ i : Fin (otherDim S), y i * gen S i) % mult S) : x = y := by
  classical
  obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
  have h₁ := repFun_weight hS hc hw₁
  have h₂ := repFun_weight hS hc hw₂
  have hmod' : wt S (repFun S w₁) % mult S = wt S (repFun S w₂) % mult S := by
    simpa [wt] using hmod
  rw [h₁, h₂] at hmod'
  obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hw₁
  obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hw₂
  rw [← hr₁, ← hr₂] at hmod'
  have hr : r₁ = r₂ := by
    apply Fin.ext
    rw [ap_mod hS r₁, ap_mod hS r₂] at hmod'
    exact hmod'
  subst hr
  rw [← hr₁, ← hr₂]

private lemma apDown_bound (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor)
    {x : Fin (otherDim S) → ℕ} (hx : x ∈ apDown S) :
    (∑ i : Fin (otherDim S), x i * gen S i) ≤ S.conductor + mult S - 1 := by
  obtain ⟨r, rfl⟩ := mem_apDown_rep S hx
  have hw : wt S (repFun S (ap S r)) = ap S r :=
    repFun_weight hS hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  change wt S (repFun S (ap S r)) ≤ S.conductor + mult S - 1
  rw [hw]
  exact ap_bound hS hc r

private lemma apDown_max (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    ∃ x ∈ apDown S,
      S.conductor + mult S - 1 ≤ ∑ i : Fin (otherDim S), x i * gen S i := by
  obtain ⟨r, hr⟩ := ap_exists_max hS hc
  refine ⟨repFun S (ap S r), ?_, ?_⟩
  · exact Finset.mem_image.mpr
      ⟨ap S r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, rfl⟩
  · have hw : wt S (repFun S (ap S r)) = ap S r :=
      repFun_weight hS hc (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    change S.conductor + mult S - 1 ≤ wt S (repFun S (ap S r))
    rw [hw, hr]

/-- Apply the dimension-indexed BD inequality to the Apéry down-set. -/
theorem wilf_from_bd (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (he : 4 ≤ S.embeddingDim)
    (hBD : ∀ (d m : ℕ), 3 ≤ d → 1 ≤ m →
      ∀ (L : Finset (Fin d → ℕ)) (a : Fin d → ℕ),
      (∀ i, m < a i) →
      L.card = m →
      (∀ x ∈ L, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L,
        (∑ i : Fin d, x i * a i) % m = (∑ i : Fin d, y i * a i) % m → x = y) →
      ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin d, x i * a i) ≤ N) →
      (∃ x ∈ L, N ≤ ∑ i : Fin d, x i * a i) →
      2 * (d + 1) * (∑ x ∈ L, ∑ i : Fin d, x i * a i) ≤
        2 * m * d * (N + 1 - m) + (d + 1) * m * (m - 1)) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  by_cases hc : 0 < S.conductor
  · have hdm : otherDim S + 1 = S.embeddingDim := otherDim_add_one hS hc
    have hd3 : 3 ≤ otherDim S := by omega
    have hmpos : 0 < mult S := (mult_pos_mem hS).1
    have hm1 : 1 ≤ mult S := by omega
    let N : ℕ := S.conductor + mult S - 1
    let W : ℕ := ∑ x ∈ apDown S, ∑ i : Fin (otherDim S), x i * gen S i
    have hcard : (apDown S).card = mult S := apDown_card hS hc
    have hdown : ∀ x ∈ apDown S, ∀ y : Fin (otherDim S) → ℕ,
        (∀ i, y i ≤ x i) → y ∈ apDown S :=
      fun x hx y hy => apDown_down hS hc hx hy
    have hmod : ∀ x ∈ apDown S, ∀ y ∈ apDown S,
        (∑ i : Fin (otherDim S), x i * gen S i) % mult S =
          (∑ i : Fin (otherDim S), y i * gen S i) % mult S → x = y :=
      fun x hx y hy h => apDown_mod_inj hS hc hx hy h
    have hN : ∀ x ∈ apDown S,
        (∑ i : Fin (otherDim S), x i * gen S i) ≤ N :=
      fun x hx => apDown_bound hS hc hx
    have hNmax : ∃ x ∈ apDown S,
        N ≤ ∑ i : Fin (otherDim S), x i * gen S i := apDown_max hS hc
    have hBDapp := hBD (otherDim S) (mult S) hd3 hm1 (apDown S) (gen S)
      (fun i => gen_gt_mult hS i) hcard hdown hmod N hN hNmax
    have hsum : (∑ x ∈ apDown S, ∑ i : Fin (otherDim S), x i * gen S i) =
        ∑ r : Fin (mult S), ap S r := apDown_sum hS hc
    have hBDappW : 2 * (otherDim S + 1) * W ≤
        2 * mult S * otherDim S * (N + 1 - mult S) +
          (otherDim S + 1) * mult S * (mult S - 1) := hBDapp
    have hBD'' : 2 * S.embeddingDim * W ≤
        2 * mult S * (S.embeddingDim - 1) * (N + 1 - mult S) +
          S.embeddingDim * mult S * (mult S - 1) := by
      have hdsub : otherDim S = S.embeddingDim - 1 := by omega
      calc
        2 * S.embeddingDim * W = 2 * (otherDim S + 1) * W := by rw [hdm]
        _ ≤ 2 * mult S * otherDim S * (N + 1 - mult S) +
              (otherDim S + 1) * mult S * (mult S - 1) := hBDappW
        _ = 2 * mult S * (S.embeddingDim - 1) * (N + 1 - mult S) +
              S.embeddingDim * mult S * (mult S - 1) := by
             rw [hdsub, show S.embeddingDim - 1 + 1 = S.embeddingDim by omega]
    have hBDsel : 2 * S.embeddingDim * (∑ r : Fin (mult S), ap S r) ≤
        2 * mult S * (S.embeddingDim - 1) * (N + 1 - mult S) +
          S.embeddingDim * mult S * (mult S - 1) := by
      have hsumW : W = ∑ r : Fin (mult S), ap S r := hsum
      rw [← hsumW]
      exact hBD''
    have hNc : N + 1 = S.conductor + mult S := by
      dsimp [N]
      omega
    have he1 : 1 ≤ S.embeddingDim := by omega
    have hselmer := sum_ap_selmer hS
    have hcount := cond_eq_sporadic_add_gap hS
    have hfinal := arith_reduce (mult S) (S.embeddingDim) (S.conductor)
      (sporadicCount S) (gapNum S) (∑ r : Fin (mult S), ap S r) N
      hm1 he1 hNc hselmer hcount hBDsel
    exact hfinal
  · have hc0 : S.conductor = 0 := by omega
    rw [hc0]
    exact Nat.zero_le _

end WilfBridge

theorem main : H1 → H2 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 S hS hmc hme he _hA
  have hBD : ∀ (d m : ℕ), 3 ≤ d → 1 ≤ m →
      ∀ (L : Finset (Fin d → ℕ)) (a : Fin d → ℕ),
      (∀ i, m < a i) →
      L.card = m →
      (∀ x ∈ L, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L,
        (∑ i : Fin d, x i * a i) % m = (∑ i : Fin d, y i * a i) % m → x = y) →
      ∀ (N : ℕ), (∀ x ∈ L, (∑ i : Fin d, x i * a i) ≤ N) →
      (∃ x ∈ L, N ≤ ∑ i : Fin d, x i * a i) →
      2 * (d + 1) * (∑ x ∈ L, ∑ i : Fin d, x i * a i) ≤
        2 * m * d * (N + 1 - m) + (d + 1) * m * (m - 1) := by
    intro d m hd hm L a ha hcard hdown hmod N hN hNmax
    by_cases h3 : d = 3
    · subst d
      exact h1 m hm L a ha hcard hdown hmod N hN hNmax
    · have h4 : 4 ≤ d := by omega
      exact h2 d h4 m hm L a ha hcard hdown hmod N hN hNmax
  exact WilfBridge.wilf_from_bd S hS he hBD

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1_H2_R2
