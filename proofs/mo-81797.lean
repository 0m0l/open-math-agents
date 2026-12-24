import OMAStatements.S_mo_81797
import Mathlib

namespace OMA.S_mo_81797

open Filter

/-!
A local obstruction and a positive construction for JON's histogram
question. The answers on MathOverflow by Ori Gurel-Gurevich and domotorp
discuss mass escaping to infinity under ordinary empirical normalization.
To address the fixed-height normalization, we compare bins in a compact
interval and use a machine that clusters distinct values at one.
For the second question we reserve square-indexed programs for universality,
leaving successively finer rows of nearly uniform rational points.
-/

def Cluster : Machine := fun t =>
  Part.some (2 ^ t.2 * (t.1 + 2) / (t.1 + 1))

def Padded (U : Machine) : Machine := fun t =>
  let k := Nat.sqrt t.1
  let i := t.1 - k ^ 2
  if i = 0 then U (k, t.2) else
    Part.some (2 ^ t.2 * (2 ^ (k+1) * i + 1) / ((2*k+1) * 2 ^ (k+1)))

noncomputable def point (k i : ℕ) : ℝ :=
  ((2 : ℝ)^(k+1)*i+1)/((2*(k : ℝ)+1)*2^(k+1))

noncomputable def row (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (2*k)).image (point k)

noncomputable def full (k : ℕ) : Finset ℝ := (Finset.range k).biUnion row

-- Adapted from the following bound, with output ℝ in place of ℕ.
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_1323.lean#L246-L250 (via LTS Wiki)
theorem sample_card (M : Machine) (n : ℕ) : (sample M n).card ≤ n := by
  classical
  unfold sample
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1) ?_).trans (by simp)
  intro p _
  split <;> simp

theorem Denotes.unique {M : Machine} {p : ℕ} {x y : ℝ}
    (hx : Denotes M p x) (hy : Denotes M p y) : x = y := by
  by_contra h
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 / |x - y|) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨a,ha,ea⟩ := hx.2 k
  obtain ⟨b,hb,eb⟩ := hy.2 k
  have hab : a = b := Part.mem_unique ha hb
  subst b
  apply (not_le.mpr ((div_lt_iff₀ hp).mp hk))
  rw [← abs_of_pos (show 0 < (2 : ℝ)^k by positivity), ← abs_mul, mul_sub]
  exact (abs_sub_le _ (a : ℝ) _).trans (by rw [abs_sub_comm _ (a : ℝ)]; linarith)

theorem sample_contains {M : Machine} {n p : ℕ} {x : ℝ}
    (hp : p < n) (hx : Denotes M p x) : x ∈ sample M n := by
  classical
  refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr hp, ?_⟩
  have he : ∃ x, Denotes M p x := ⟨_, hx⟩
  rw [dif_pos he, Finset.mem_singleton]
  exact hx.unique he.choose_spec

theorem denotes_quot {M : Machine} {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k, M (p, k) = Part.some (2 ^ k * a / b)) :
    Denotes M p ((a : ℝ) / b) := by
  refine ⟨by positivity, fun k => ⟨2^k*a/b, by simp [h], ?_⟩⟩
  rw [← mul_div_assoc]
  have hl : ((2^k*a/b : ℕ) : ℝ) * b ≤ 2^k*(a : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2^k*a) b
  have hu : 2^k*(a : ℝ) < (((2^k*a/b : ℕ) : ℝ)+1) * b := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (2^k*a/b))
  have hb' : 0 < (b : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hb').mpr hl, (div_lt_iff₀ hb').mpr hu]

theorem sample_mem {M : Machine} {n p a b : ℕ} (hp : p < n) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k, M (p, k) = Part.some (2 ^ k * a / b)) :
    (a : ℝ) / b ∈ sample M n :=
  sample_contains hp (denotes_quot ha hb h)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-470307.lean#L1074-L1081 (via LTS Wiki)
private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ))
    (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  refine h.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ n ih => simpa [pow_succ] using congrArg (· * a) ih

theorem cluster_partrec : Partrec Cluster := by
  have h : Primrec (fun t : ℕ × ℕ => 2 ^ t.2 * (t.1 + 2) / (t.1 + 1)) :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  exact h.to_comp.partrec

/-- At square indices, invoke the given machine. The other branch always
halts and evaluates a rational approximation using natural arithmetic. -/
theorem padded_partrec (U : Machine) (hU : Partrec U) : Partrec (Padded U) := by
  let k := fun t : ℕ × ℕ => Nat.sqrt t.1
  let i := fun t : ℕ × ℕ => t.1 - k t ^ 2
  let D := fun t : ℕ × ℕ => 2 ^ (k t + 1)
  let g := fun t : ℕ × ℕ => 2 ^ t.2 * (D t * i t + 1) / ((2 * k t + 1) * D t)
  have hk : Primrec k := Primrec.nat_sqrt.comp Primrec.fst
  have hi : Primrec i := Primrec.nat_sub.comp Primrec.fst (primrec_nat_pow.comp hk (Primrec.const 2))
  have hD : Primrec D :=
    primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_add.comp hk (Primrec.const 1))
  have hg : Primrec g :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hD hi) (Primrec.const 1)))
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 1)) hD)
  have hc : Primrec (fun t => if i t = 0 then (1 : ℕ) else 0) :=
    Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  have hu : Partrec₂ (fun t (_ : ℕ) => U (k t, t.2)) :=
    (hU.comp ((hk.to_comp.pair Computable.snd).comp Computable.fst)).to₂
  refine (Partrec.nat_casesOn_right hc.to_comp hg.to_comp hu).of_eq fun t => ?_
  change _ = if i t = 0 then U (k t, t.2) else Part.some (g t)
  by_cases he : i t = 0
  · rw [if_pos he, if_pos he]
    rfl
  · rw [if_neg he, if_neg he]
    rfl


private lemma row_point_mul (k i : ℕ) :
    point k i * (2*(k:ℝ)+1) = (i:ℝ) + ((2:ℝ)^(k+1))⁻¹ := by
  unfold point
  field_simp

lemma row_point_injective (k : ℕ) : Function.Injective (point k) := by
  intro i j h
  have he := congrArg (fun x : ℝ => x * (2*(k:ℝ)+1)) h
  simp only [row_point_mul, add_left_inj] at he
  exact_mod_cast he

theorem row_card (k : ℕ) : (row k).card = 2*k := by
  rw [row, Finset.card_image_of_injective _ (row_point_injective k), Nat.card_Icc]
  omega

theorem row_inside (k : ℕ) : ∀ x ∈ row k, 0 < x ∧ x < 1 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · unfold point
    positivity
  · have hi' : (i:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hδ : ((2:ℝ)^(k+1))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 2*(k:ℝ)+1), row_point_mul, one_mul]
    linarith

/-- The exact power of two in the reduced denominator identifies the row. -/
theorem disjoint_rows : Pairwise fun i j => Disjoint (row i) (row j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxi
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxj
  have he : point i a = point j b := ha.trans hb.symm
  unfold point at he
  rw [div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, ← mul_assoc] at he
  have hn : (2^(i+1)*a+1)*(2*j+1)*2^(j+1) =
      (2^(j+1)*b+1)*(2*i+1)*2^(i+1) := by exact_mod_cast he
  have ho (u v c : ℕ) : Odd ((2^(u+1)*c+1)*(2*v+1)) :=
    Odd.mul ⟨2^u*c, by ring⟩ ⟨v, rfl⟩
  have h1 : 2^(i+1) ∣ (2^(i+1)*a+1)*(2*j+1)*2^(j+1) := hn.symm ▸ Nat.dvd_mul_left _ _
  have h2 : 2^(j+1) ∣ (2^(j+1)*b+1)*(2*i+1)*2^(i+1) := hn ▸ Nat.dvd_mul_left _ _
  have h3 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (((ho i j a).coprime_two_left.pow_left (i+1)).dvd_of_dvd_mul_left h1)
  have h4 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (((ho j i b).coprime_two_left.pow_left (j+1)).dvd_of_dvd_mul_left h2)
  omega

/-- After undoing the shift and scaling, each endpoint rounds by at most one. -/
theorem row_count (k q j : ℕ) (hj : j < q) :
    |(((bin (row k) q j).card : ℝ) - (2*(k:ℝ)+1)/q)| ≤ 3 := by
  let w := (2*(k:ℝ)+1)/q
  let δ := ((2:ℝ)^(k+1))⁻¹
  let cut (a : ℕ) := max 1 ⌈(a:ℝ)*w - δ⌉₊
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hw : 0 < w := by unfold w; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  have hcut (a i : ℕ) : cut a ≤ i ↔ 1 ≤ i ∧ (a:ℝ) ≤ q * point k i := by
    unfold cut w δ
    rw [max_le_iff, Nat.ceil_le, sub_le_iff_le_add, ← mul_div_assoc, div_le_iff₀' hq]
    rw [← mul_le_mul_iff_left₀ (b := (a:ℝ)) (by positivity : 0 < 2*(k:ℝ)+1)]
    rw [mul_assoc (q:ℝ) (point k i), row_point_mul]
  have hbound (a : ℕ) : (a:ℝ)*w - 1 ≤ (cut a:ℝ) ∧ (cut a:ℝ) ≤ (a:ℝ)*w + 1 := by
    have hz : 0 ≤ (a:ℝ)*w := by positivity
    unfold cut
    rw [Nat.cast_max, Nat.cast_one]
    constructor
    · exact le_trans (by linarith : (a:ℝ)*w-1 ≤ (a:ℝ)*w-δ)
        (le_trans (Nat.le_ceil _) (le_max_right _ _))
    · refine max_le (by linarith) ?_
      by_cases ht : 0 ≤ (a:ℝ)*w - δ
      · linarith [Nat.ceil_lt_add_one ht]
      · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge ht), Nat.cast_zero]
        linarith
  have hbin : bin (row k) q j = (Finset.Ico (cut j) (cut (j+1))).image (point k) := by
    ext x
    simp only [bin, row, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨i, ⟨hi, _⟩, rfl⟩, hl, hr⟩
      refine ⟨i, ⟨(hcut j i).mpr ⟨hi,hl⟩, ?_⟩, rfl⟩
      apply lt_of_not_ge
      intro h
      have := ((hcut (j+1) i).mp h).2
      push_cast at this
      exact hr.not_ge this
    · rintro ⟨i, ⟨hl, hr⟩, rfl⟩
      obtain ⟨hi, hz⟩ := (hcut j i).mp hl
      have ht : q * point k i < ((j+1:ℕ):ℝ) :=
        lt_of_not_ge fun h => hr.not_ge ((hcut (j+1) i).mpr ⟨hi,h⟩)
      have hx : point k i < 1 := by
        apply (mul_lt_mul_iff_right₀ hq).mp
        rw [mul_one]
        exact ht.trans_le (by exact_mod_cast hj)
      have hp := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2*(k:ℝ)+1)).mpr hx
      rw [one_mul, row_point_mul] at hp
      have hi' : (i:ℝ) < 2*(k:ℝ)+1 := by unfold δ at hδ; linarith
      have hi'' : i < 2*k+1 := by exact_mod_cast hi'
      exact ⟨⟨i, ⟨hi, by omega⟩, rfl⟩, hz, by push_cast at ht; exact ht⟩
  have hc : cut j ≤ cut (j+1) := by
    apply max_le_max le_rfl
    apply Nat.ceil_le_ceil
    push_cast
    linarith
  rw [hbin, Finset.card_image_of_injective _ (row_point_injective k), Nat.card_Ico,
    Nat.cast_sub hc, abs_le]
  change -3 ≤ ((cut (j+1):ℝ) - cut j) - w ∧ ((cut (j+1):ℝ) - cut j) - w ≤ 3
  have he := hbound (j+1)
  rw [Nat.cast_add, Nat.cast_one] at he
  constructor <;> linarith [hbound j]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/mo-354905.lean#L252-L268 (via LTS Wiki)
-- Adapt the simulator coding argument to a linear bound in the original code.

/- Nonvacuity of the obstruction for optimal machines. Write a positive
program number uniquely as 2^e (2p+1), with interpreter e and program p. -/
open Nat.Partrec Denumerable Encodable in
theorem optimal_exists : ∃ M, Optimal M := by
  let index (r : ℕ) := Nat.findGreatest (fun e => r % (2^e) = 0) r
  have hi : Primrec index := Primrec.nat_findGreatest (p := fun r e : ℕ => r % 2^e = 0)
    Primrec.id (Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 0))
  let arg (r : ℕ) := r / 2^(index r) / 2
  have ha : Primrec arg := Primrec.nat_div.comp
    (Primrec.nat_div.comp Primrec.id (primrec_nat_pow.comp (Primrec.const 2) hi)) (Primrec.const 2)
  let M : Machine := fun z => (ofNat Code (index z.1)).eval (Nat.pair (arg z.1) z.2)
  have hm : Partrec M := Code.eval_part.comp
    ((Computable.ofNat Code).comp (hi.to_comp.comp Computable.fst))
    (Primrec₂.natPair.comp (ha.comp Primrec.fst) Primrec.snd).to_comp
  have sim (V : Machine) (hV : Partrec V) :
      ∃ b : ℕ, 0 < b ∧ ∀ p k, M (b*(2*p+1),k) = V (p,k) := by
    have hv : Partrec₂ (fun p k => V (p,k)) := hV
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hv)
    let e := encode c
    refine ⟨2^e, by positivity, ?_⟩
    intro p k
    have hidx : index (2^e*(2*p+1)) = e := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨(show e < 2^e from Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega)),
        fun _ => Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), ?_⟩
      intro m hem _ hd
      have hh := dvd_trans (pow_dvd_pow 2 hem) (Nat.dvd_of_mod_eq_zero hd)
      rw [pow_succ] at hh
      have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^e) hh
      omega
    have harg : arg (2^e*(2*p+1)) = p := by
      unfold arg
      rw [hidx, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    simp [M, hidx, harg, e, hc, Nat.unpaired]
  refine ⟨M, ⟨hm, ?_⟩, ?_⟩
  · intro V hV
    obtain ⟨b, _, hb⟩ := sim V hV
    exact ⟨fun p => b * (2*p+1), (Primrec.nat_mul.comp (Primrec.const b)
      (Primrec.nat_add.comp Primrec.nat_double (Primrec.const 1))).to_comp, hb⟩
  intro V hV
  obtain ⟨b, hpos, hb⟩ := sim V hV
  refine ⟨2*b, by positivity, ?_⟩
  intro p x hx
  refine ⟨b*(2*p+1), by nlinarith, ?_⟩
  simpa only [Denotes, hb] using hx

/-- Square indices allow an arbitrary machine to be simulated. -/
theorem padded_univ (U : Machine) (hU : Universal U) : Universal (Padded U) := by
  refine ⟨padded_partrec U hU.1, ?_⟩
  intro V hV
  obtain ⟨f, hf, he⟩ := hU.2 V hV
  refine ⟨fun p => f p * f p, (Primrec.nat_mul.to_comp.comp hf hf), ?_⟩
  intro p k
  simp only [Padded, Nat.sqrt_eq, sq, Nat.sub_self, if_true]
  exact he p k

/-- The non-square indices from every completed row occur in the sample. -/
theorem full_subset (U : Machine) (n : ℕ) : full (Nat.sqrt n) ⊆ sample (Padded U) n := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  have hkn := Nat.le_sqrt'.mp (show k+1 ≤ Nat.sqrt n from Finset.mem_range.mp hk)
  have hp : k^2 + i < n := lt_of_lt_of_le (by nlinarith) hkn
  have hs := Nat.sqrt_add_eq' k (show i ≤ k+k by omega)
  have h := sample_mem (M := Padded U) (a := 2^(k+1)*i+1)
    (b := (2*k+1)*2^(k+1)) hp (by positivity) (by positivity) (by
      intro t
      simp [Padded, hs, show i ≠ 0 by omega])
  simpa [point] using h

private theorem estimate_odd_sum (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem estimate_full_size (k : ℕ) :
    ((full k).card : ℝ) + k = (k : ℝ)^2 := by
  classical
  have hd : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint row :=
    fun _ _ _ _ hij => disjoint_rows hij
  rw [full, Finset.card_biUnion hd, Nat.cast_sum, ← estimate_odd_sum, Finset.sum_add_distrib]
  simp [row_card]

private theorem estimate_full_bin (k q j : ℕ) (hq : 0 < q) :
    |((bin (full k) q j).card : ℝ) -
      (k : ℝ)^2 * (if j < q then (q : ℝ)⁻¹ else 0)| ≤ 3 * (k : ℝ) := by
  classical
  let a : ℝ := if j < q then (q : ℝ)⁻¹ else 0
  have he (i : ℕ) :
      |((bin (row i) q j).card : ℝ) - (2*(i : ℝ)+1) * a| ≤ 3 := by
    by_cases hj : j < q
    · simpa only [a, if_pos hj, div_eq_mul_inv] using row_count i q j hj
    have hzero : bin (row i) q j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hm, hjx, _⟩ := Finset.mem_filter.mp hx
      have hlt : (q : ℝ) * x < q :=
        mul_lt_of_lt_one_right (by exact_mod_cast hq) (row_inside i x hm).2
      exact hj (by exact_mod_cast (hjx.trans_lt hlt))
    simp [a, hj, hzero]
  have hd : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => bin (row i) q j) := by
    intro i _ l _ hil
    exact (disjoint_rows hil).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc : ((bin (full k) q j).card : ℝ) =
      ∑ i ∈ Finset.range k, ((bin (row i) q j).card : ℝ) := by
    unfold bin at hd ⊢
    rw [full, Finset.filter_biUnion, Finset.card_biUnion hd, Nat.cast_sum]
  rw [hc, ← estimate_odd_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => he i)).trans ?_
  simp [mul_comm]

private theorem estimate_bin_extra (s t : Finset ℝ) (h : s ⊆ t) (q j : ℕ) :
    ((bin t q j).card : ℝ) + s.card ≤ ((bin s q j).card : ℝ) + t.card := by
  classical
  let p : ℝ → Prop := fun x => (j : ℝ) ≤ q*x ∧ q*x < (j : ℝ)+1
  have hm := Finset.card_le_card (Finset.filter_subset_filter (fun x => ¬p x) h)
  have hs := Finset.card_filter_add_card_filter_not (s := s) p
  have ht := Finset.card_filter_add_card_filter_not (s := t) p
  have e : (t.filter p).card + s.card ≤ (s.filter p).card + t.card := by omega
  exact_mod_cast e

/-- The complete rows have a total discrepancy at most three per row.
The unfinished row and the simulation slots contribute at most three more
sample points per row, even if every one lies in the same bin. -/
theorem padded_estimate (U : Machine) (n q j : ℕ) (hq : 0 < q) :
    |((bin (sample (Padded U) n) q j).card : ℝ) -
      (if j < q then (n:ℝ)/q else 0)| ≤ 10 * (Nat.sqrt n + (1:ℝ)) := by
  let k := Nat.sqrt n
  let s := sample (Padded U) n
  let a : ℝ := if j < q then (q : ℝ)⁻¹ else 0
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    unfold a
    split
    · exact ⟨by positivity, inv_le_one_of_one_le₀ hq'⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have h₀ : (k : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have h₁ : (n : ℝ) ≤ (k : ℝ)*k + k + k := by exact_mod_cast Nat.sqrt_le_add n
  have h₂ : (k : ℝ)^2 * a ≤ n * a := mul_le_mul_of_nonneg_right h₀ ha.1
  have h₃ : ((n : ℝ) - (k : ℝ)^2) * a ≤ (n : ℝ) - (k : ℝ)^2 :=
    mul_le_of_le_one_right (sub_nonneg.mpr h₀) ha.2
  have h₄ : ((bin (full k) q j).card : ℝ) ≤ (bin s q j).card := by
    apply Nat.cast_le.mpr
    unfold bin
    exact Finset.card_le_card (Finset.filter_subset_filter _ (full_subset U n))
  have h₅ : (s.card : ℝ) ≤ n := by exact_mod_cast sample_card (Padded U) n
  have h₆ := estimate_bin_extra (full k) s (full_subset U n) q j
  have h₇ := estimate_full_size k
  have h₈ := abs_le.mp (estimate_full_bin k q j hq)
  have h₉ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have eq : (if j < q then (n : ℝ)/q else 0) = (n : ℝ) * a := by
    by_cases hj : j < q <;> simp [a, hj, div_eq_mul_inv]
  rw [eq, abs_le]
  constructor
  · linarith only [h₁, h₃, h₄, h₈.1, h₉]
  · linarith only [h₁, h₂, h₅, h₆, h₇, h₈.2, h₉]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L4654-L4659 (via LTS Wiki)
theorem tendsto_natSqrt_atTop :
    Tendsto Nat.sqrt atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b * b)] with n hn
  exact Nat.le_sqrt.mpr hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L4662-L4664 (via LTS Wiki)
theorem tendsto_natSqrt_natSqrt_atTop :
    Tendsto (fun n : ℕ ↦ n.sqrt.sqrt) atTop atTop :=
  tendsto_natSqrt_atTop.comp tendsto_natSqrt_atTop

/-- At the fourth-root scale the error in a bin is negligible compared
to the main term. Uniformity in the bin allows the reference to move. -/
theorem padded_flat (U : Machine) : Flat (Padded U) := by
  refine ⟨fun n => n.sqrt.sqrt, tendsto_natSqrt_natSqrt_atTop, ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (n.sqrt.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_natSqrt_natSqrt_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop (20 + 40 / ε))] with n hn
  let r := n.sqrt
  let q := r.sqrt
  change 20 + 40 / ε < (q : ℝ) at hn
  have hq20 : (20 : ℝ) < q := by linarith [show 0 < 40 / ε by positivity]
  have hq : (0 : ℝ) < q := by linarith
  have hq' : 0 < q := by exact_mod_cast hq
  have hr : (1 : ℝ) ≤ r := by
    have : (q : ℝ) ≤ r := by exact_mod_cast Nat.sqrt_le_self r
    linarith
  have hmain : (r : ℝ) * q ≤ (n : ℝ) / q := by
    rw [le_div_iff₀ hq, mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_left r (Nat.sqrt_le r)).trans (Nat.sqrt_le n)
  let m := (bin (sample (Padded U) n) q (q / 2)).card
  have hm := padded_estimate U n q (q / 2) hq'
  rw [if_pos (Nat.div_lt_self hq' (by decide)), abs_le] at hm
  have hm' : (r : ℝ) * (q - 20) ≤ m := by
    dsimp [m]
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hm0 : (0 : ℝ) < m :=
    lt_of_lt_of_le (mul_pos hr0 (sub_pos.mpr hq20)) hm'
  have hscale : 40 * (r : ℝ) < ε * m := by
    have h : (40 : ℝ) < (q - 20) * ε := (div_lt_iff₀ hε).mp (by linarith)
    linarith only [mul_lt_mul_of_pos_left h hr0, mul_le_mul_of_nonneg_left hm' hε.le]
  refine ⟨by exact_mod_cast hm0, ?_⟩
  intro j
  change |((bin (sample (Padded U) n) q j).card : ℝ) / m - (if j < q then 1 else 0)| < ε
  rw [div_sub' hm0.ne', abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
  apply lt_of_le_of_lt _ hscale
  have hj := abs_le.mp (padded_estimate U n q j hq')
  rw [abs_le]
  dsimp [m]
  split_ifs at hj ⊢ <;> constructor <;> linarith


theorem spread_arith (A c t n q : ℕ) (hc : 0 < c) (ht : t = 4*c*A+1)
    (hn : 4*c*(2*t+1) ≤ n) (hq : 2*t ≤ q) :
    q < (q/t) * (2*t+1) ∧ (q/t)*A*n < q * (n/c - 2*t) := by
  have ht' : 0 < t := by omega
  have hqt := (Nat.le_div_iff_mul_le ht').mpr hq
  constructor
  · nlinarith only [Nat.lt_div_mul_add (a := q) ht', Nat.mul_le_mul_right t hqt,
      Nat.zero_le (q/t), ht']
  have hnc : 2*t+1 ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr
    (by nlinarith only [hn, hc, Nat.zero_le (c*t)])
  have hpos : 0 < n/c - 2*t := by omega
  have he : c * (n/c - 2*t) + c * (2*t) = c * (n/c) := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have hlt : n < 2*c*(n/c - 2*t) := by
    nlinarith only [Nat.lt_div_mul_add (a := n) hc, hn, he, hc, Nat.zero_le (c*t)]
  have hA : A*n < t*(n/c - 2*t) := by
    have he' : t*(n/c - 2*t) = (4*c*A+1)*(n/c - 2*t) :=
      congrArg (fun x => x * (n/c - 2*t)) ht
    nlinarith only [Nat.mul_le_mul_left A hlt.le, he', hpos, Nat.zero_le (A*n)]
  rw [mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_left hA (by omega : 0 < q/t)).trans_le ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self q t)

/-- If the first r bins in a block of q contain enough sample points,
some bin in the block must exceed A times the size of another. -/
theorem spread (s : Finset ℝ) (q r A : ℕ) (hr : r ≤ q)
    (h : q * ((Finset.Ico q (q+r)).biUnion (bin s q)).card > r * A * s.card) :
    ∃ i ∈ Finset.Ico q (2*q), ∃ j ∈ Finset.Ico q (2*q),
      A * (bin s q i).card < (bin s q j).card := by
  classical
  have hd : ((Finset.Ico q (2*q) : Finset ℕ) : Set ℕ).PairwiseDisjoint (bin s q) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨_, li, ui⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, lj, uj⟩ := Finset.mem_filter.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ui.not_ge (hle.trans lj)
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact uj.not_ge (hle.trans li)
  have hb : (∑ i ∈ Finset.Ico q (2*q), (bin s q i).card) ≤ s.card := by
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  by_contra! hbad
  let m := ((Finset.Ico q (q+r)).biUnion (bin s q)).card
  have hm (i : ℕ) (hi : i ∈ Finset.Ico q (2*q)) :
      m ≤ r * A * (bin s q i).card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.Ico q (q+r), A * (bin s q i).card := by
        refine Finset.sum_le_sum fun j hj => hbad i hi j ?_
        rw [Finset.mem_Ico] at hj ⊢
        omega
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
        smul_eq_mul, mul_assoc]
  apply h.not_ge
  calc
    q * m = ∑ _i ∈ Finset.Ico q (2*q), m := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, show 2*q-q = q by omega]
    _ ≤ ∑ i ∈ Finset.Ico q (2*q), r * A * (bin s q i).card :=
      Finset.sum_le_sum hm
    _ ≤ r * A * s.card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hb

/-- A fixed program transformation puts linearly many distinct points
inside the first few bins to the right of one. -/
theorem cluster_size {M : Machine} {c : ℕ} (hc : 0 < c)
    (sim : ∀ p x, Denotes Cluster p x → ∃ r < c * (p + 1), Denotes M r x)
    (n q r t : ℕ) (hqt : q < r * (2*t+1)) :
    n/c - 2*t ≤ ((Finset.Ico q (q+r)).biUnion (bin (sample M n) q)).card := by
  let x : ℕ → ℝ := fun p => ((p : ℝ)+2)/(p+1)
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn x ?_ ?_
  · intro p hp
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hp
    have hdesc : Denotes Cluster p (x p) := by
      simpa [x] using denotes_quot (M := Cluster) (p := p)
        (show 0 < p+2 by omega) (show 0 < p+1 by omega) (fun k => rfl)
    obtain ⟨v,hv,hx⟩ := sim p (x p) hdesc
    have hvn : v < n := hv.trans_le (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).mp hu)
    have hmul : (q : ℝ) < r * ((p : ℝ)+1) := by
      exact_mod_cast hqt.trans_le (Nat.mul_le_mul_left r (Nat.add_le_add_right hl 1))
    have hlow : (q : ℝ) ≤ q * x p := by
      dsimp [x]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have hhigh : (q : ℝ) * x p < ↑(q+r) := by
      dsimp [x]
      rw [Nat.cast_add, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    refine Finset.mem_biUnion.mpr ⟨⌊(q : ℝ) * x p⌋₊, ?_, ?_⟩
    · exact Finset.mem_Ico.mpr ⟨Nat.le_floor hlow, (Nat.floor_lt (by positivity)).mpr hhigh⟩
    · exact Finset.mem_filter.mpr ⟨sample_contains hvn hx,
        Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  · intro p _ w _ he
    dsimp [x] at he
    have h := (div_eq_div_iff (by positivity) (by positivity)).mp he
    exact_mod_cast (show (p : ℝ) = w by linarith)

theorem optimal_peaks {M : Machine} (hM : Optimal M) : Peaks M := by
  obtain ⟨c,hc,sim⟩ := hM.2 Cluster cluster_partrec
  intro A
  let t := 4*c*A+1
  refine ⟨max (4*c*(2*t+1)) (2*t), fun n q hn hq => ?_⟩
  obtain ⟨hqt,hnum⟩ := spread_arith A c t n q hc rfl (le_of_max_le_left hn) (le_of_max_le_right hq)
  have hcount := cluster_size hc sim n q (q/t) t hqt
  apply spread (sample M n) q (q/t) A (Nat.div_le_self _ _)
  exact (Nat.mul_le_mul_left _ (sample_card M n)).trans_lt
    (hnum.trans_le (Nat.mul_le_mul_left q hcount))


/-- A positive continuous limit on the compact interval from one to two
would give one uniform upper bound on ratios of bin counts there. -/
theorem no_smooth {M : Machine} (h : Peaks M) : ¬ Smooth M := by
  rintro ⟨q, s, f, hq, hs, hc, hp, hconv⟩
  have hc' : ContinuousOn f (Set.Icc 1 2) :=
    hc.mono (fun _ hx => lt_of_lt_of_le zero_lt_one hx.1)
  have hne : (Set.Icc (1 : ℝ) 2).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc'
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc'
  have hδ : 0 < f a / 2 := half_pos (hp a (zero_lt_one.trans_le ha.1))
  obtain ⟨A, hA⟩ := exists_nat_gt ((f b + f a / 2) / (f a / 2))
  obtain ⟨N, hN⟩ := h A
  obtain ⟨n, hn, hnq, hgood⟩ := ((eventually_ge_atTop N).and
    ((hq.eventually (eventually_ge_atTop N)).and
      (hconv 1 2 zero_lt_one (by norm_num) _ hδ))).exists
  obtain ⟨i, hi, j, hj, hij⟩ := hN n (q n) hn hnq
  have hqpos : 0 < (q n : ℝ) := by
    have := Finset.mem_Ico.mp hi
    exact_mod_cast (show 0 < q n by omega)
  have hmem (k : ℕ) (hk : k ∈ Finset.Ico (q n) (2 * q n)) :
      (k : ℝ) / q n ∈ Set.Icc (1 : ℝ) 2 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
    refine ⟨(le_div_iff₀ hqpos).mpr ?_, (div_le_iff₀ hqpos).mpr ?_⟩
    · rw [one_mul]
      exact_mod_cast hl
    · exact_mod_cast hu.le
  have hl : f a / 2 ≤ s n * (bin (sample M n) (q n) i).card := by
    have hm : f a ≤ f ((i : ℝ) / q n) := hmin (hmem i hi)
    have he := (abs_lt.mp (hgood i (hmem i hi))).1
    linarith only [hm, he]
  have hu : s n * (bin (sample M n) (q n) j).card < f b + f a / 2 := by
    have hm : f ((j : ℝ) / q n) ≤ f b := hmax (hmem j hj)
    have he := (abs_lt.mp (hgood j (hmem j hj))).2
    linarith only [hm, he]
  have hij' : (A : ℝ) * (bin (sample M n) (q n) i).card <
      (bin (sample M n) (q n) j).card := by exact_mod_cast hij
  have he := mul_lt_mul_of_pos_left hij' (hs n)
  rw [mul_left_comm] at he
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg A)).trans
    (he.le.trans hu.le))) ((div_lt_iff₀ hδ).mp hA)

end OMA.S_mo_81797

open OMA.S_mo_81797 in
theorem OMA.solution : type_of% @OMA.S_mo_81797.main := by
  constructor
  · intro M hM
    have h := optimal_peaks hM
    exact ⟨h, no_smooth h⟩
  · obtain ⟨U,hU⟩ := optimal_exists
    exact ⟨Padded U, padded_univ U hU.1, padded_flat U⟩

