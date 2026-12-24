import OMAReductions.R_mo_13128_R1

/-!
# Bounds for balanced Jacobi spectra

The divided difference of a function constant on parity classes can be
computed using only odd denominators. This controls the possible size
of individual residue classes in a balanced spectrum.
Credit: @dywsy21
-/

open Finset OMA.S_mo_13128

namespace OMA.R_mo_13128_R1_H2_R2

/-- Smooth representatives for odd moduli in the strict range.
The unknowns are integer masses annihilating the alternating moments,
with their residue totals prescribed. No bound on the levels is assumed. -/
def H1 : Prop :=
  let P := fun (n m : ℕ) (x : List ℕ) (c : Fin x.length → ℕ) (q : ℕ) =>
    Valid n x ∧ (∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ x.get i) ∧
    (∀ i, 0 < c i ∧ c i < q) ∧
    (∀ t : ℕ, t + 1 < n → ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (x.get i : ℤ)^t = 0) ∧
    (∀ r < m, ∑ i, (if x.get i % m = r then c i else 0) = q)
  ∃ S : ℕ → ℕ, Computable S ∧ ∀ n m : ℕ,
    3 ≤ m → Odd m → 2*m < n → n ≠ 8 →
    (∃ x c q, P n m x c q) →
    ∃ x c q, P n m x c q ∧
      ∀ i, ∀ p : ℕ, p.Prime → p ∣ c i * (q - c i) * q → p ≤ S n

/-- Smooth representatives for even moduli which survive the dyadic and
odd-prime exclusions. Here the sign of a moment is fixed by the residue. -/
def H2 : Prop :=
  let P := fun (n m : ℕ) (x : List ℕ) (c : Fin x.length → ℕ) (q : ℕ) =>
    Valid n x ∧ (∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ x.get i) ∧
    (∀ i, 0 < c i ∧ c i < q) ∧
    (∀ t : ℕ, t + 1 < n → ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (x.get i : ℤ)^t = 0) ∧
    (∀ r < m, ∑ i, (if x.get i % m = r then c i else 0) = q)
  ∃ S : ℕ → ℕ, Computable S ∧ ∀ n m : ℕ,
    4 ≤ m → Even m → 2*m ≤ n → n ≠ 8 →
    (∀ l : ℕ, 0 < l → 2^(l+1) < n → n ≤ 2^(l+1) + 3 → ¬ 4 ∣ m) →
    (∀ p : ℕ, p.Prime → Odd p → 2*p ∣ m → (p-1)*(if p = 3 then 6 else p)+4 ≤ n) →
    (∃ x c q, P n m x c q) →
    ∃ x c q, P n m x c q ∧
      ∀ i, ∀ p : ℕ, p.Prime → p ∣ c i * (q - c i) * q → p ≤ S n

/-- The rational S-unit equation a/q + (q-a)/q = 1, in the weak form
of a computable bound on the denominator of a/q in lowest terms.
See Győry, Bounds for the solutions of S-unit equations and decomposable
form equations II, Theorem A, https://arxiv.org/abs/1901.11289. -/
def H3 : Prop :=
  ∃ L : ℕ → ℕ, Computable L ∧ ∀ B a q : ℕ,
    0 < a → a < q → (∀ p : ℕ, p.Prime → p ∣ a * (q-a) * q → p ≤ B) →
    ∃ d : ℕ, 0 < d ∧ d ≤ L B ∧ q ∣ d * a

namespace JacobiSpectrum

section DividedDifferences

variable {ι : Type*} [DecidableEq ι]

lemma dd_erase {x : ι → ℕ} (hx : Function.Injective x)
    {s : Finset ι} (f : ι → ℚ) {a : ι} (ha : a ∈ s) :
    (∑ i ∈ (s.erase a), f i / ∏ j ∈ (s.erase a).erase i, ((x j : ℚ) - x i)) =
      ∑ i ∈ s, ((x a : ℚ) - x i) * (f i / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) := by
  rw [← add_sum_erase s _ ha, sub_self, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hai := (mem_erase.mp hi).1.symm
  have hne : (x a : ℚ) - x i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne hai)
  rw [← mul_prod_erase (s.erase i) _ (mem_erase.mpr ⟨hai,ha⟩), erase_right_comm]
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hne]

theorem dd_rec {x : ι → ℕ} (hx : Function.Injective x)
    {s : Finset ι} (f : ι → ℚ) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    ((x a : ℚ) - x b) * (∑ i ∈ s, f i / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = (∑ i ∈ (s.erase a), f i / ∏ j ∈ (s.erase a).erase i, ((x j : ℚ) - x i)) - (∑ i ∈ (s.erase b), f i / ∏ j ∈ (s.erase b).erase i, ((x j : ℚ) - x i)) := by
  rw [dd_erase hx f ha, dd_erase hx f hb, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul, sub_sub_sub_cancel_right]

theorem dd_const {x : ι → ℕ} (hx : Function.Injective x)
    (f : ι → ℚ) (c : ℚ) (s : Finset ι) (hc : ∀ i ∈ s, f i = c) :
    (∑ i ∈ s, f i / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = if s.card = 1 then c else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with h | h | h
    · have hz := card_eq_zero.mp (show s.card = 0 by omega)
      simp [hz]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simp [hc i (mem_singleton_self _)]
    · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
      rw [if_neg h.ne']
      have hne : (x a : ℚ) - x b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne hab)
      apply (mul_right_inj' hne).mp
      rw [dd_rec hx f ha hb, ih _ (erase_ssubset ha) (fun i hi => hc i (mem_of_mem_erase hi)),
        ih _ (erase_ssubset hb) (fun i hi => hc i (mem_of_mem_erase hi)),
        card_erase_of_mem ha, card_erase_of_mem hb, sub_self, mul_zero]

lemma oddDen_int (a : ℤ) : (∃ d z : ℤ, Odd d ∧ (a : ℚ) * d = (z : ℚ)) :=
  ⟨1, a, odd_one, by simp⟩

lemma oddDen_sub {q r : ℚ} (hq : (∃ d z : ℤ, Odd d ∧ q * d = (z : ℚ))) (hr : (∃ d z : ℤ, Odd d ∧ r * d = (z : ℚ))) : (∃ d z : ℤ, Odd d ∧ (q - r) * d = (z : ℚ)) := by
  obtain ⟨d,z,hd,hz⟩ := hq
  obtain ⟨e,t,he,ht⟩ := hr
  refine ⟨d*e, z*e-t*d, hd.mul he, ?_⟩
  push_cast
  rw [← hz, ← ht]
  ring

lemma oddDen_cancel {q : ℚ} {a : ℤ} (ha : Odd a) (h : (∃ d z : ℤ, Odd d ∧ ((a : ℚ) * q) * d = (z : ℚ))) :
    (∃ d z : ℤ, Odd d ∧ q * d = (z : ℚ)) := by
  obtain ⟨d,z,hd,hz⟩ := h
  refine ⟨a*d, z, ha.mul hd, ?_⟩
  rw [Int.cast_mul, ← hz]
  ring

/-- When two nodes of opposite parity remain, remove them one at a time.
Otherwise the data are constant. -/
theorem dd_oddDen {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι) :
    (∃ d z : ℤ, Odd d ∧ ((∑ i ∈ s, (if x i % 2 = 0 then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) * d = (z : ℚ)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hm : ∃ a ∈ s, ∃ b ∈ s, x a % 2 ≠ x b % 2
    · obtain ⟨a,ha,b,hb,hab⟩ := hm
      have ho : Odd ((x a : ℤ) - x b) := Int.odd_iff.mpr (by omega)
      apply oddDen_cancel ho
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, dd_rec hx _ ha hb]
      exact oddDen_sub (ih _ (erase_ssubset ha)) (ih _ (erase_ssubset hb))
    · push Not at hm
      by_cases he : ∃ a ∈ s, x a % 2 = 0
      · obtain ⟨a,ha,ha0⟩ := he
        rw [dd_const hx _ 1 s (fun i hi => if_pos ((hm i hi a ha).trans ha0))]
        split
        · simpa using oddDen_int 1
        · simpa using oddDen_int 0
      · push Not at he
        rw [dd_const hx _ 0 s (fun i hi => if_neg (he i hi)), ite_self]
        simpa using oddDen_int 0

end DividedDifferences

variable {N M : ℕ} {v : List ℕ}

lemma weight_pos (hv : Valid N v) (i : Fin v.length) : 0 < weight v i := by
  apply inv_pos.mpr
  refine prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr ?_)
  exact_mod_cast hv.2.2.1.injective.ne (ne_of_mem_erase hj).symm

lemma signed_product (hv : Valid N v) (i : Fin v.length) :
    (∏ j ∈ univ.erase i, ((v.get j : ℚ) - v.get i)) =
      (-1 : ℚ)^i.val * ∏ j ∈ univ.erase i, |(v.get i : ℚ) - v.get j| := by
  have eq : ∀ j ∈ univ.erase i, (v.get j : ℚ) - v.get i =
      (if j < i then (-1 : ℚ) else 1) * |(v.get i : ℚ) - v.get j| := by
    intro j hj
    rcases (ne_of_mem_erase hj).lt_or_gt with h | h
    · have hlt : (v.get j : ℚ) < v.get i := by exact_mod_cast hv.2.2.1 h
      rw [if_pos h, abs_of_pos (sub_pos.mpr hlt)]
      ring
    · have hlt : (v.get i : ℚ) < v.get j := by exact_mod_cast hv.2.2.1 h
      rw [if_neg h.not_gt, abs_of_neg (sub_neg.mpr hlt), one_mul, neg_sub]
  have hset : ((univ.erase i).filter fun j => j < i) = Iio i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact and_iff_right_of_imp (fun h => h.ne)
  rw [prod_congr rfl eq, prod_mul_distrib, prod_ite, hset, prod_const, Fin.card_Iio,
    prod_const_one, mul_one]

lemma signed_weight (hv : Valid N v) (i : Fin v.length) :
    (1 : ℚ) / (∏ j ∈ univ.erase i, ((v.get j : ℚ) - v.get i)) =
      if v.get i % 2 = 0 then weight v i else -weight v i := by
  rw [signed_product hv i, one_div, mul_inv, neg_one_pow_eq_pow_mod_two, hv.2.2.2 i]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h, weight]

lemma parity_eq (hv : Valid N v) (hn : 2 ≤ N) : mass v 2 0 = mass v 2 1 := by
  have hcard : (univ : Finset (Fin v.length)).card ≠ 1 := by simp [hv.1]; omega
  have hd := dd_const hv.2.2.1.injective (fun _ => 1) 1 univ (fun _ _ => rfl)
  rw [if_neg hcard] at hd
  apply sub_eq_zero.mp
  refine Eq.trans ?_ hd
  rw [mass, mass, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [signed_weight hv i]
  rcases Nat.mod_two_eq_zero_or_one (v.get i) with h | h <;> rw [h] <;> simp

theorem balanced_two (hv : Valid N v) (hn : 2 ≤ N) : OMA.S_mo_13128.Balanced v 2 := by
  have hh := parity_eq hv hn
  refine ⟨by decide, ?_⟩
  intro r s
  fin_cases r <;> fin_cases s <;> first | rfl | exact hh | exact hh.symm

theorem range_baseline (hn : 0 < N) :
    Valid N (List.range N) ∧ OMA.S_mo_13128.Balanced (List.range N) (min N 2) := by
  let v := List.range N
  have lev (i : Fin v.length) : v.get i = i.val := by simp [v]
  have hv : Valid N v := by
    refine ⟨List.length_range, ?_, ?_, fun i => by rw [lev]⟩
    · cases N with
      | zero => omega
      | succ n => simp [v, List.range_succ_eq_map]
    · intro i j hij
      simp only [lev]
      exact hij
  refine ⟨hv, ?_⟩
  by_cases h : 2 ≤ N
  · rw [min_eq_right h]
    exact balanced_two hv h
  · rw [show min N 2 = 1 by omega]
    exact ⟨by decide, fun r s => congrArg (fun t : Fin 1 => mass v 1 t) (Subsingleton.elim r s)⟩

theorem baseline (hn : 0 < N) : Feasible N (min N 2) :=
  ⟨List.range N,range_baseline hn⟩

theorem parity_oddDen (hv : Valid N v) : (∃ d z : ℤ, Odd d ∧ (mass v 2 0) * d = (z : ℚ)) := by
  have he : mass v 2 0 = (∑ i ∈ (univ : Finset (Fin v.length)), (if v.get i % 2 = 0 then 1 else 0 : ℚ) / ∏ j ∈ (univ : Finset (Fin v.length)).erase i, ((v.get j : ℚ) - v.get i)) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : v.get i % 2 = 0
    · rw [if_pos h, if_pos h, signed_weight hv i, if_pos h]
    · rw [if_neg h, if_neg h, zero_div]
  rw [he]
  exact dd_oddDen hv.2.2.1.injective _

theorem total_parity (hv : Valid N v) (hn : 2 ≤ N) :
    ∑ i, weight v i = 2 * mass v 2 0 := by
  rw [two_mul]
  conv_rhs => rhs; rw [parity_eq hv hn]
  rw [mass, mass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (v.get i) with h | h <;> rw [h] <;> simp

lemma denom_cast (v : List ℕ) (i : Fin v.length) :
    (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) = ∏ j ∈ univ.erase i, |(v.get i : ℚ) - v.get j| := by
  rw [Int.cast_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_sub_comm]

lemma denom_mul_weight (hv : Valid N v) (i : Fin v.length) :
    (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) * weight v i = 1 := by
  rw [denom_cast]
  exact mul_inv_cancel₀ (inv_pos.mp (weight_pos hv i)).ne'

lemma denom_pos (hv : Valid N v) (i : Fin v.length) : 0 < ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) := by
  have h : 0 < (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) := by
    rw [denom_cast]
    exact inv_pos.mp (weight_pos hv i)
  exact_mod_cast h

/-- The level itself contributes the extra factor two. Every other level of
the same parity contributes an even distance. -/
lemma pow_dvd_twice_denom (hv : Valid N v) (i : Fin v.length) (k : ℕ)
    (hk : 2*k + i.val % 2 ≤ N+1) : (2 : ℤ)^k ∣ 2 * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) := by
  let F (j : Fin v.length) : ℤ := if j = i then 2 else |(v.get j : ℤ) - v.get i|
  let L : Fin k → Fin v.length := fun a => ⟨2*a.val + i.val % 2, by have := hv.1; omega⟩
  have hinj : Function.Injective L := by
    intro a b hab
    have he := congrArg Fin.val hab
    dsimp only [L] at he
    exact Fin.ext (by omega)
  let S := univ.image L
  have hc : S.card = k := by simp [S, card_image_of_injective _ hinj]
  have eq : (∏ j, F j) = 2 * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) := by
    rw [← mul_prod_erase univ F (mem_univ i)]
    have hi : F i = 2 := if_pos rfl
    rw [hi]
    congr 1
    exact prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)
  have hdiv : ∀ j ∈ S, (2 : ℤ) ∣ F j := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hj
    unfold F
    split
    · exact dvd_refl _
    · rw [dvd_abs]
      have hi := hv.2.2.2 i
      have ha := hv.2.2.2 (L a)
      dsimp only [L] at ha ⊢
      omega
  rw [← eq]
  have hprod := prod_dvd_prod_of_dvd (s := S) (fun _ => (2 : ℤ)) F hdiv
  rw [prod_const, hc] at hprod
  exact hprod.trans (prod_dvd_prod_of_subset S univ F (subset_univ _))

lemma mass_eq (v : List ℕ) (M r : ℕ) :
    mass v M r = ∑ i ∈ (univ.filter fun i : Fin v.length => v.get i % M = r), weight v i := by
  rw [mass, sum_filter]

lemma total_card (v : List ℕ) {M : ℕ} (hm : 0 < M) :
    ∑ r ∈ range M, ((univ.filter fun i : Fin v.length => v.get i % M = r)).card = v.length := by
  have h : Set.MapsTo (fun i => v.get i % M) (univ : Finset (Fin v.length)) (range M) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ hm)
  simpa only [card_univ, Fintype.card_fin] using (card_eq_sum_card_fiberwise h).symm

lemma total_mass {r : ℕ} (hb : OMA.S_mo_13128.Balanced v M) (hr : r < M) :
    (M : ℚ) * mass v M r = ∑ i, weight v i := by
  have hm : ∀ i ∈ (univ : Finset (Fin v.length)), v.get i % M ∈ range M :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ hb.1)
  calc
    _ = ∑ _ ∈ range M, mass v M r := by simp
    _ = ∑ s ∈ range M, ∑ i ∈ (univ.filter fun i : Fin v.length => v.get i % M = s), weight v i := by
      refine sum_congr rfl fun s hs => ?_
      rw [← mass_eq]
      exact hb.2 ⟨r,hr⟩ ⟨s,mem_range.mp hs⟩
    _ = _ := sum_fiberwise_of_maps_to (g := fun i => v.get i % M) hm _

lemma fiber_pos (hv : Valid N v) (hn : 0 < N) (hb : OMA.S_mo_13128.Balanced v M)
    {r : ℕ} (hr : r < M) : 0 < ((univ.filter fun i : Fin v.length => v.get i % M = r)).card := by
  have hpos : 0 < ∑ i, weight v i := by
    refine sum_pos (fun i _ => weight_pos hv i) ?_
    exact ⟨⟨0, by rw [hv.1]; exact hn⟩, mem_univ _⟩
  by_contra! hc
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  rw [← total_mass hb hr, mass_eq, he, sum_empty, mul_zero] at hpos
  exact (lt_irrefl _) hpos

theorem modulus_le (hv : Valid N v) (hn : 0 < N) (hb : OMA.S_mo_13128.Balanced v M) :
    M ≤ N := by
  have hh := sum_le_sum (s := range M) (f := fun _ => 1) (g := fun r => ((univ.filter fun i : Fin v.length => v.get i % M = r)).card)
    (fun _ hr => fiber_pos hv hn hb (mem_range.mp hr))
  rw [total_card v hb.1] at hh
  simpa [hv.1] using hh

/-- For a singleton residue class, the entire power of two from the parity
group must divide the modulus. -/
theorem singleton_dvd (hv : Valid N v) (hn : 2 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) {r : ℕ} (hr : r < M)
    {i : Fin v.length} (hi : (univ.filter fun i : Fin v.length => v.get i % M = r) = {i}) (k : ℕ)
    (hk : 2*k + i.val % 2 ≤ N+1) : 2^k ∣ M := by
  obtain ⟨d,z,hd,hz⟩ := parity_oddDen hv
  have he := total_mass hb hr
  rw [total_parity hv hn, mass_eq, hi, sum_singleton] at he
  have hq : (M : ℚ) * d = 2 * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) * (z : ℚ) := by
    calc
      _ = (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) * (weight v i) * (M * (d : ℚ)) := by rw [denom_mul_weight hv, one_mul]
      _ = (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) * (M * weight v i) * d := by ring
      _ = _ := by rw [he, ← hz]; ring
  have hi' : (M : ℤ) * d = 2 * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) * z := by exact_mod_cast hq
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  apply (Int.isCoprime_two_left.mpr hd).pow_left.dvd_of_dvd_mul_right
  rw [hi']
  exact dvd_mul_of_dvd_left (pow_dvd_twice_denom hv i k hk) z

lemma pow_gt_of_three (k : ℕ) (hk : 3 ≤ k) : 2*k+1 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem fiber_ge_two (hv : Valid N v) (hn : 2 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) (h3 : 3 ≤ M) (hne : M ≠ 4 ∨ 6 ≤ N)
    {r : ℕ} (hr : r < M) : 2 ≤ ((univ.filter fun i : Fin v.length => v.get i % M = r)).card := by
  have hpos := fiber_pos hv (by omega) hb hr
  by_contra! h
  obtain ⟨i,hi⟩ := card_eq_one.mp (show ((univ.filter fun i : Fin v.length => v.get i % M = r)).card = 1 by omega)
  have hdiv := singleton_dvd hv hn hb hr hi (N/2) (by omega)
  have hle := modulus_le hv (by omega) hb
  have hp := Nat.le_of_dvd hb.1 hdiv
  by_cases hl : 6 ≤ N
  · have := pow_gt_of_three (N/2) (by omega)
    omega
  · have h' : M ≠ 4 := hne.resolve_right hl
    interval_cases N <;> norm_num at hdiv <;> omega

lemma card_fiber_at_least (hv : Valid N v)
    (hb : OMA.S_mo_13128.Balanced v M) (k : ℕ) (hk : ∀ r < M, k ≤ ((univ.filter fun i : Fin v.length => v.get i % M = r)).card) :
    k * M ≤ N := by
  have hh := sum_le_sum (s := range M) (f := fun _ => k) (g := fun r => ((univ.filter fun i : Fin v.length => v.get i % M = r)).card)
    (fun r hr => hk r (mem_range.mp hr))
  rw [total_card v hb.1] at hh
  simpa [hv.1, mul_comm] using hh

lemma weight_first_lt_second (hv : Valid N v) (hn : 3 ≤ v.length) :
    weight v ⟨0, by omega⟩ < weight v ⟨1, by omega⟩ := by
  let a : Fin v.length := ⟨0, by omega⟩
  let b : Fin v.length := ⟨1, by omega⟩
  let c : Fin v.length := ⟨2, by omega⟩
  let u := ((univ : Finset (Fin v.length)).erase a).erase b
  let x (j : Fin v.length) : ℤ := v.get j
  have xm : StrictMono x := fun i j hij => by
    unfold x
    exact_mod_cast hv.2.2.1 hij
  have hab : a < b := by change 0 < 1; decide
  have hjb (j : Fin v.length) (hj : j ∈ u) : b < j := by
    have h1 : j.val ≠ 1 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
    have h0 : j.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
    change 1 < j.val
    omega
  have hpos (j : Fin v.length) (hj : j ∈ u) : 0 < |x j - x b| :=
    abs_pos.mpr (sub_ne_zero.mpr (xm (hjb j hj)).ne')
  have hp : (∏ j ∈ u, |x j - x b|) < ∏ j ∈ u, |x j - x a| := by
    refine prod_lt_prod_of_nonempty hpos ?_ ⟨c, by simp [u,a,b,c,Fin.ext_iff]⟩
    intro j hj
    rw [abs_of_pos (sub_pos.mpr (xm (hjb j hj))),
      abs_of_pos (sub_pos.mpr (xm (hab.trans (hjb j hj))))]
    exact sub_lt_sub_left (xm hab) _
  have hd : ((∏ j₀ ∈ univ.erase b, |(v.get j₀ : ℤ) - v.get b|) : ℤ) < ((∏ j₀ ∈ univ.erase a, |(v.get j₀ : ℤ) - v.get a|) : ℤ) := by
    change (∏ j ∈ univ.erase b, |x j - x b|) < ∏ j ∈ univ.erase a, |x j - x a|
    have ha : a ∈ univ.erase b := mem_erase.mpr ⟨hab.ne,mem_univ _⟩
    have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.ne',mem_univ _⟩
    rw [← mul_prod_erase _ _ ha, ← mul_prod_erase _ _ hb, erase_right_comm,
      abs_sub_comm (x a) (x b)]
    exact mul_lt_mul_of_pos_left hp (abs_pos.mpr (sub_ne_zero.mpr (xm hab).ne'))
  have hq : (((∏ j₀ ∈ univ.erase b, |(v.get j₀ : ℤ) - v.get b|) : ℤ) : ℚ) < ((∏ j₀ ∈ univ.erase a, |(v.get j₀ : ℤ) - v.get a|) : ℤ) := by exact_mod_cast hd
  rw [denom_cast, denom_cast] at hq
  exact (inv_lt_inv₀ (inv_pos.mp (weight_pos hv a)) (inv_pos.mp (weight_pos hv b))).mpr hq

lemma fiber_card_strict (hv : Valid N v) (hn : 3 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) : M < N := by
  have hlen : 3 ≤ v.length := hv.1.symm ▸ hn
  let a : Fin v.length := ⟨0, by omega⟩
  let b : Fin v.length := ⟨1, by omega⟩
  let r := v.get a % M
  have ha : a ∈ (univ.filter fun i : Fin v.length => v.get i % M = r) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hb' : b ∈ (univ.filter fun i : Fin v.length => v.get i % M = (v.get b % M)) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hr : r < M := Nat.mod_lt _ hb.1
  have hne : ((univ.filter fun i : Fin v.length => v.get i % M = r)).card ≠ 1 := by
    intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    rw [hi, mem_singleton] at ha
    subst i
    have hh := hb.2 ⟨r,hr⟩ ⟨v.get b % M, Nat.mod_lt _ hb.1⟩
    dsimp only at hh
    rw [mass_eq, mass_eq, hi, sum_singleton] at hh
    have hle : weight v b ≤ weight v a := by
      rw [hh]
      exact single_le_sum (f := weight v) (fun j _ => (weight_pos hv j).le) hb'
    exact (weight_first_lt_second hv hlen).not_ge hle
  have hf : ∀ s ∈ range M, 1 ≤ ((univ.filter fun i : Fin v.length => v.get i % M = s)).card :=
    fun s hs => fiber_pos hv (by omega) hb (mem_range.mp hs)
  have H := sum_lt_sum hf ⟨r, mem_range.mpr hr, lt_of_le_of_ne (hf r (mem_range.mpr hr)) hne.symm⟩
  rw [total_card v hb.1] at H
  simpa [hv.1] using H

lemma not_five_four (hv : Valid 5 v) (hb : OMA.S_mo_13128.Balanced v 4) : False := by
  have he (r : ℕ) (hr : r = 0 ∨ r = 2) (i : Fin v.length) (hi : i ∈ (univ.filter fun i : Fin v.length => v.get i % 4 = r)) :
      i.val % 2 = 0 := by
    have h := (mem_filter.mp hi).2
    have hp := hv.2.2.2 i
    omega
  have hc (r : ℕ) (hr : r = 0 ∨ r = 2) : 2 ≤ ((univ.filter fun i : Fin v.length => v.get i % 4 = r)).card := by
    have hlt : r < 4 := by omega
    have hpos := fiber_pos hv (by decide) hb hlt
    by_contra! h
    obtain ⟨i,hi⟩ := card_eq_one.mp (show ((univ.filter fun i : Fin v.length => v.get i % 4 = r)).card = 1 by omega)
    have hp := he r hr i (by rw [hi]; simp)
    have hd := singleton_dvd hv (by decide) hb hlt hi 3 (by omega)
    revert hd
    decide
  have hd : Disjoint ((univ.filter fun i : Fin v.length => v.get i % 4 = 0)) ((univ.filter fun i : Fin v.length => v.get i % 4 = 2)) := by
    rw [disjoint_left]
    intro i h0 h2
    have := (mem_filter.mp h0).2.symm.trans (mem_filter.mp h2).2
    contradiction
  have hle : ((univ.filter fun i : Fin v.length => v.get i % 4 = 0) ∪ (univ.filter fun i : Fin v.length => v.get i % 4 = 2)).card ≤ (range 3).card := by
    apply card_le_card_of_injOn (fun i => i.val / 2)
    · intro i _
      rw [SetLike.mem_coe, mem_range]
      have := hv.1
      dsimp only
      omega
    · have hh (i : Fin v.length) (hi : i ∈ (univ.filter fun i : Fin v.length => v.get i % 4 = 0) ∪ (univ.filter fun i : Fin v.length => v.get i % 4 = 2)) : i.val % 2 = 0 := by
        rcases mem_union.mp hi with h | h
        · exact he 0 (Or.inl rfl) i h
        · exact he 2 (Or.inr rfl) i h
      intro i hi j hj hij
      have := hh i hi
      have := hh j hj
      exact Fin.ext (by dsimp only at hij; omega)
  rw [card_union_of_disjoint hd, card_range] at hle
  have := hc 0 (Or.inl rfl)
  have := hc 2 (Or.inr rfl)
  omega

/-- For every nontrivial improvement on parity, each class needs two levels. -/
theorem two_per_class (hv : Valid N v) (hn : 0 < N)
    (hb : OMA.S_mo_13128.Balanced v M) (hm : 3 ≤ M) (r : ℕ) (hr : r < M) :
    2 ≤ ((univ.filter fun i : Fin v.length => v.get i % M = r)).card := by
  have hle := modulus_le hv hn hb
  apply fiber_ge_two hv (by omega) hb hm _ hr
  by_cases h : M = 4
  · subst M
    have hlt := fiber_card_strict hv (by omega) hb
    by_cases hn5 : N = 5
    · subst N
      exact (not_five_four hv hb).elim
    · omega
  · exact Or.inl h

theorem twice_le (hn : 0 < N) (hm : 3 ≤ M) (hf : Feasible N M) : 2 * M ≤ N := by
  obtain ⟨v,hv,hb⟩ := hf
  exact card_fiber_at_least hv hb 2 (two_per_class hv hn hb hm)

lemma fiber_card_two (hv : Valid (2*M) v) (hb : OMA.S_mo_13128.Balanced v M) (hm : 3 ≤ M)
    {r : ℕ} (hr : r < M) : ((univ.filter fun i : Fin v.length => v.get i % M = r)).card = 2 := by
  have hle : ∀ s ∈ range M, 2 ≤ ((univ.filter fun i : Fin v.length => v.get i % M = s)).card :=
    fun s hs => two_per_class hv (by omega) hb hm s (mem_range.mp hs)
  have he : (∑ _ ∈ range M, 2) = ∑ s ∈ range M, ((univ.filter fun i : Fin v.length => v.get i % M = s)).card := by
    rw [total_card v hb.1]
    simp [hv.1, mul_comm]
  exact ((sum_eq_sum_iff_of_le hle).mp he r (mem_range.mpr hr)).symm

lemma sqClass_mul {m n c d : ℤ} (hm : (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ c*b₀ [ZMOD 4] ∧ m*b₀ = a₀*t₀^2)) (hn : (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ d*b₀ [ZMOD 4] ∧ n*b₀ = a₀*t₀^2)) :
    (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ (c*d)*b₀ [ZMOD 4] ∧ (m*n)*b₀ = a₀*t₀^2) := by
  obtain ⟨a,b,t,hb,ht,ha,he⟩ := hm
  obtain ⟨u,v',w,hv',hw,hu,hf⟩ := hn
  refine ⟨a*u, b*v', t*w, hb.mul hv', mul_ne_zero ht hw, ?_, ?_⟩
  · rw [mul_mul_mul_comm c d b v']
    exact ha.mul hu
  · rw [mul_mul_mul_comm m n b v', he, hf]
    ring

lemma sqClass_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) (c : ℤ)
    (h : ∀ i ∈ s, (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ c*b₀ [ZMOD 4] ∧ (f i)*b₀ = a₀*t₀^2)) : (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ (c^s.card)*b₀ [ZMOD 4] ∧ (∏ i ∈ s, f i)*b₀ = a₀*t₀^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, card_empty, pow_zero]; exact ⟨1,1,1,odd_one,one_ne_zero,by simp,by norm_num⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact sqClass_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma not_sqClass_neg (x : ℤ) : ¬ (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ (-1)*b₀ [ZMOD 4] ∧ (x^2)*b₀ = a₀*t₀^2) := by
  rintro ⟨a,b,t,hb,ht,ha,he⟩
  have hs : IsSquare ((a*b : ℤ) : ℚ) := by
    refine ⟨((x : ℚ)*b)/t, ?_⟩
    have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
    have hq : (x : ℚ)^2 * b = a * (t : ℚ)^2 := by exact_mod_cast he
    push_cast
    field_simp
    linear_combination - (b : ℚ) * hq
  obtain ⟨y, hy⟩ := Rat.isSquare_intCast_iff.mp hs
  have hm := ha.mul (Int.ModEq.refl b)
  rw [hy, ← sq, neg_one_mul, neg_mul, ← sq] at hm
  have hbs := Int.sq_mod_four_eq_one_of_odd hb
  change y^2 % 4 = (-(b^2)) % 4 at hm
  rcases Int.even_or_odd y with ⟨k,hk⟩ | h
  · have hd : (4 : ℤ) ∣ y^2 := ⟨k^2, by rw [hk]; ring⟩
    omega
  · have := Int.sq_mod_four_eq_one_of_odd h
    omega

/-- The full product is a square since each distance occurs in both orders. -/
lemma denom_product_square (v : List ℕ) : ∃ x : ℤ, (∏ i, ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ)) = x^2 := by
  let f (i j : Fin v.length) : ℤ := if i < j then |(v.get j : ℤ) - v.get i| else 1
  have h (i : Fin v.length) : ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) = (∏ j, f i j) * ∏ j, f j i := by
    rw [← prod_mul_distrib, ← filter_ne', prod_filter]
    refine prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h' | h' | h'
    · simp [f, h', h'.not_gt, h'.ne']
    · subst j; simp [f]
    · rw [if_pos h'.ne]
      simp only [f, if_neg h'.not_gt, if_pos h', one_mul, abs_sub_comm (v.get i : ℤ)]
  refine ⟨∏ i, ∏ j, f i j, ?_⟩
  rw [prod_congr rfl (fun i _ => h i), prod_mul_distrib, sq]
  congr 1
  exact prod_comm

lemma pair_sqClass (hv : Valid N v) (hn : 4 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) (ho : Odd M)
    {r : ℕ} (hr : r < M) (hc : ((univ.filter fun i : Fin v.length => v.get i % M = r)).card = 2) :
    (∃ a₀ b₀ t₀ : ℤ, Odd b₀ ∧ t₀ ≠ 0 ∧ a₀ ≡ (-1)*b₀ [ZMOD 4] ∧ (∏ i ∈ (univ.filter fun i : Fin v.length => v.get i % M = r), ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ))*b₀ = a₀*t₀^2) := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc
  obtain ⟨d,z,hd,hz⟩ := parity_oddDen hv
  have hsum := total_mass hb hr
  rw [total_parity hv (by omega), mass_eq, he, sum_pair hij] at hsum
  have hmul : (M : ℚ) * d * (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) + (((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) : ℚ)) =
      2 * z * (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) * ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) := by
    calc
      _ = M * (weight v i + weight v j) * d * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) * ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) := by
        have h1 := denom_mul_weight hv i
        have h2 := denom_mul_weight hv j
        linear_combination -M * (d : ℚ) * (((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) : ℚ) * h1 -
          M * (d : ℚ) * (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) : ℚ) * h2
      _ = _ := by rw [hsum, ← hz]; ring
  have hi : (M : ℤ) * d * (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) + ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ)) = 2 * z * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) * ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) := by
    exact_mod_cast hmul
  rw [he, prod_pair hij]
  refine ⟨2*z*((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) - M*d, M*d, ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ), ((Int.odd_coe_nat M).mpr ho).mul hd,
    (denom_pos hv j).ne', ?_, ?_⟩
  · have hpow := pow_dvd_twice_denom hv i 2 (by omega)
    apply Int.modEq_iff_dvd.mpr
    rw [show -1 * ((M : ℤ)*d) - (2*z*((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) - M*d) = -z * (2 * ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ)) by ring]
    exact dvd_mul_of_dvd_right hpow (-z)
  · linear_combination ((∏ j₀ ∈ univ.erase j, |(v.get j₀ : ℤ) - v.get j|) : ℤ) * hi

theorem odd_strict (hn : 0 < N) (hm : 3 ≤ M) (ho : Odd M) (hf : Feasible N M) :
    2*M < N := by
  apply lt_of_le_of_ne (twice_le hn hm hf)
  intro h
  subst N
  obtain ⟨v,hv,hb⟩ := hf
  have hh := sqClass_prod (range M) (fun r => ∏ i ∈ (univ.filter fun i : Fin v.length => v.get i % M = r), ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ)) (-1)
    (fun r hr => pair_sqClass hv (by omega) hb ho (mem_range.mp hr)
      (fiber_card_two hv hb hm (mem_range.mp hr)))
  have hp : (∏ r ∈ range M, ∏ i ∈ (univ.filter fun i : Fin v.length => v.get i % M = r), ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ)) = ∏ i, ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) :=
    prod_fiberwise_of_maps_to (g := fun i => v.get i % M)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ hb.1)) _
  obtain ⟨x,hx⟩ := denom_product_square v
  rw [hp, hx, card_range, ho.neg_one_pow] at hh
  exact not_sqClass_neg x hh

/- This witness was found in the trureturing refutation of Kay’s conjecture.
Source: https://www.trureturing.org/research/kay-2010-transfer-rate-refutation/ -/
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem eight_certificate : Valid 8 [0,31,46,65,88,107,122,153] ∧ OMA.S_mo_13128.Balanced [0,31,46,65,88,107,122,153] 4 := by
  constructor
  · unfold Valid StrictMono
    decide +kernel
  · unfold OMA.S_mo_13128.Balanced
    decide +kernel

theorem eight_feasible : Feasible 8 4 := ⟨[0,31,46,65,88,107,122,153],eight_certificate⟩

theorem eight_optimal (m : ℕ) (h : Feasible 8 m) : m ≤ 4 := by
  by_cases hm : 3 ≤ m
  · have := twice_le (by decide : 0 < 8) hm h
    omega
  · omega

section Dyadic

variable {ι : Type*} [DecidableEq ι]

lemma par_zero : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ 0 * (d₀ : ℚ) = ((0 : ℕ) : ℚ) + 2 * (z₀ : ℚ)) := ⟨1,0,odd_one,by simp⟩

lemma par_one : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ 1 * (d₀ : ℚ) = ((1 : ℕ) : ℚ) + 2 * (z₀ : ℚ)) := ⟨1,0,odd_one,by simp⟩

lemma par_rec {q u v' : ℚ} {a b : ℕ} {t : ℤ} (ht : Odd t)
    (hu : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ u * (d₀ : ℚ) = ((a : ℕ) : ℚ) + 2 * (z₀ : ℚ))) (hv : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ v' * (d₀ : ℚ) = ((b : ℕ) : ℚ) + 2 * (z₀ : ℚ))) (he : (t : ℚ) * q = u - v') :
    (∃ d₀ z₀ : ℤ, Odd d₀ ∧ q * (d₀ : ℚ) = (((a+b) : ℕ) : ℚ) + 2 * (z₀ : ℚ)) := by
  obtain ⟨d,z,hd,hz⟩ := hu
  obtain ⟨e,w,hee,hw⟩ := hv
  have ho := ht.mul (hd.mul hee)
  obtain ⟨j,hj⟩ := hd
  obtain ⟨l,hl⟩ := hee
  refine ⟨t*(d*e), z*e-w*d+a*l-b*(j+1), ho, ?_⟩
  have heq : q * (t * (d * (e : ℚ))) = (u*d)*e - (v'*e)*d := by
    rw [mul_left_comm, ← mul_assoc (t : ℚ), he]
    ring
  push_cast
  rw [heq,hz,hw,hj,hl]
  push_cast
  ring

lemma par_scale {q : ℚ} {c k : ℕ} (h : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ q * (d₀ : ℚ) = ((c : ℕ) : ℚ) + 2 * (z₀ : ℚ))) (hk : 0 < k) : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ (2^k*q) * (d₀ : ℚ) = ((0 : ℕ) : ℚ) + 2 * (z₀ : ℚ)) := by
  obtain ⟨d,z,hd,hz⟩ := h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨d, 2^l * ((c : ℤ) + 2*z), hd, ?_⟩
  push_cast
  rw [mul_assoc, hz, pow_succ]
  ring

lemma par_even {q : ℚ} {c : ℕ} (h : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ q * (d₀ : ℚ) = ((c : ℕ) : ℚ) + 2 * (z₀ : ℚ))) (h0 : (∃ d₀ z₀ : ℤ, Odd d₀ ∧ q * (d₀ : ℚ) = ((0 : ℕ) : ℚ) + 2 * (z₀ : ℚ))) : 2 ∣ c := by
  obtain ⟨d,z,_,hz⟩ := h
  obtain ⟨e,w,he,hw⟩ := h0
  have hq : (c : ℚ) * e = 2 * (w * (d : ℚ) - z * (e : ℚ)) := by
    push_cast at hw
    linear_combination (d : ℚ) * hw - (e : ℚ) * hz
  have hi : (c : ℤ) * e = 2 * (w*d - z*e) := by exact_mod_cast hq
  have hd : (2 : ℤ) ∣ c := (Int.isCoprime_two_left.mpr he).dvd_of_dvd_mul_right ⟨_, hi⟩
  exact_mod_cast hd

lemma splitNum_rec {n a : ℕ} (ha : 0 < a) (hn : a < n) :
    (if a = 0 then 0 else (n-2).choose (a-1)) = (if (a-1) = 0 then 0 else ((n-1)-2).choose ((a-1)-1)) + (if a = 0 then 0 else ((n-1)-2).choose (a-1)) := by
  by_cases h : a = 1
  · simp [h]
  · have hn' : 3 ≤ n := by omega
    simp only [if_neg (by omega : a ≠ 0), if_neg (by omega : a-1 ≠ 0)]
    rw [show n-2 = (n-1-2).succ by omega, show a-1 = (a-1-1).succ by omega,
      Nat.choose_succ_succ]
    simp

lemma block_mono {α : Type*} (x : α → ℕ) (s : Finset α) (r : ℕ) {k l : ℕ} (h : k ≤ l) :
    (s.filter fun i => x i % 2^l = r % 2^l) ⊆ (s.filter fun i => x i % 2^k = r % 2^k) := by
  intro i hi
  obtain ⟨his,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨his,Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 h) he⟩

lemma dyHeight_erase {x : ι → ℕ} {s : Finset ι} {r k : ℕ} {i : ι}
    (hi : i ∈ (s.filter fun i => x i % 2^k = r % 2^k)) (hn : 2 ≤ ((s.filter fun i => x i % 2^k = r % 2^k)).card) :
    (∑ j₀ ∈ range k, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) = (∑ j₀ ∈ range k, ((((s.erase i).filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) + k := by
  have he : k = ∑ _ ∈ range k, (1 : ℕ) := by simp
  conv_rhs => rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hs := block_mono x s r (show j+1 ≤ k by simpa using mem_range.mp hj)
  have hh := card_le_card hs
  have heb : ((s.erase i).filter fun i => x i % 2^(j+1) = r % 2^(j+1)) = ((s.filter fun i => x i % 2^(j+1) = r % 2^(j+1))).erase i := filter_erase _ _ _
  rw [heb, card_erase_of_mem (hs hi)]
  omega

lemma cross_diff {a b r k : ℕ} (ha : a % 2^(k+1) = r % 2^(k+1))
    (hb : b % 2^k = r % 2^k) (hb' : b % 2^(k+1) ≠ r % 2^(k+1)) :
    ∃ t : ℤ, Odd t ∧ (a : ℚ) - b = 2^k * (t : ℚ) := by
  have hmod : b ≡ a [MOD 2^k] :=
    (show b ≡ r [MOD 2^k] from hb).trans
      (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : k ≤ k+1)) ha).symm
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp hmod
  refine ⟨t, Int.not_even_iff_odd.mp ?_, by exact_mod_cast ht⟩
  intro h
  apply hb'
  refine Eq.trans (show b % 2^(k+1) = a % 2^(k+1) from Nat.modEq_iff_dvd.mpr ?_) ha
  rw [ht, pow_succ, Nat.cast_mul]
  exact mul_dvd_mul_left _ (by exact_mod_cast even_iff_two_dvd.mp h)

/-- The first binary digit of a rescaled divided difference of a residue
indicator depends only on the sizes of the two sides of the split. -/
theorem residue_parity {x : ι → ℕ} (hx : Function.Injective x) (r k : ℕ) (s : Finset ι) :
    (∃ d₀ z₀ : ℤ, Odd d₀ ∧ (2^(∑ j₀ ∈ range k, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) *
      (∑ i ∈ s, (if x i % 2^(k+1) = r % 2^(k+1) then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) * (d₀ : ℚ) = ((((if ((s.filter fun i => x i % 2^(k+1) = r % 2^(k+1))).card = 0 then 0 else (((s.filter fun i => x i % 2^k = r % 2^k)).card-2).choose (((s.filter fun i => x i % 2^(k+1) = r % 2^(k+1))).card-1))) : ℕ) : ℚ) + 2 * (z₀ : ℚ)) := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k lower =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let f (i : ι) : ℚ := if x i % 2^(k+1) = r % 2^(k+1) then 1 else 0
      have hsub := block_mono x s r (show k ≤ k+1 by omega)
      by_cases h0 : ((s.filter fun i => x i % 2^(k+1) = r % 2^(k+1))).card = 0
      · have hf : ∀ i ∈ s, f i = 0 := fun i hi =>
          if_neg (card_filter_eq_zero_iff.mp h0 i hi)
        rw [dd_const hx f 0 s hf, ite_self, mul_zero, h0]
        exact par_zero
      by_cases he : ((s.filter fun i => x i % 2^(k+1) = r % 2^(k+1))).card = ((s.filter fun i => x i % 2^k = r % 2^k)).card
      · have hsets := eq_of_subset_of_card_le hsub he.ge
        have hf (i : ι) (hi : i ∈ s) :
            f i = if x i % 2^k = r % 2^k then 1 else 0 := by
          have hm := show i ∈ (s.filter fun i => x i % 2^(k+1) = r % 2^(k+1)) ↔ i ∈ (s.filter fun i => x i % 2^k = r % 2^k) by rw [hsets]
          simp only [mem_filter, hi, true_and] at hm
          exact if_congr hm rfl rfl
        have hpos : 0 < ((s.filter fun i => x i % 2^k = r % 2^k)).card := by omega
        rw [he]
        cases k with
        | zero =>
          have hU : (s.filter fun i => x i % 2^0 = r % 2^0) = s := by simp [Nat.mod_one]
          have hconst (i : ι) (hi : i ∈ s) : f i = 1 := by simpa [Nat.mod_one] using hf i hi
          rw [dd_const hx f 1 s hconst, hU, show (∑ j₀ ∈ range 0, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) = 0 by simp,
            pow_zero, one_mul]
          rw [hU] at hpos
          by_cases hc : s.card = 1
          · rw [hc]
            exact par_one
          · rw [if_neg hc, if_neg hpos.ne', Nat.choose_eq_zero_of_lt (by omega)]
            exact par_zero
        | succ l =>
          have hp := lower l (Nat.lt_succ_self l) s
          have heq : (∑ i ∈ s, f i / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) =
              (∑ i ∈ s, (if x i % 2^(l+1) = r % 2^(l+1) then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) := by
            refine sum_congr rfl fun i hi => ?_
            rw [hf i hi]
          have hheight : (∑ j₀ ∈ range (l+1), (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) =
              (∑ j₀ ∈ range l, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) + (((s.filter fun i => x i % 2^(l+1) = r % 2^(l+1))).card - 1) := sum_range_succ _ _
          rw [heq, hheight, pow_add, mul_comm ((2 : ℚ)^(∑ j₀ ∈ range l, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1))), mul_assoc]
          by_cases hc : ((s.filter fun i => x i % 2^(l+1) = r % 2^(l+1))).card = 1
          · simpa only [hc, one_ne_zero, if_false, Nat.sub_self, Nat.choose_zero_right,
              pow_zero, one_mul] using hp
          · rw [if_neg hpos.ne', Nat.choose_eq_zero_of_lt (by omega)]
            exact par_scale hp (by omega)
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have hlt := lt_of_le_of_ne (card_le_card hsub) he
      obtain ⟨j,hj,hjn⟩ := exists_mem_notMem_of_card_lt_card hlt
      have his := (mem_filter.mp hi).1
      have hjs := (mem_filter.mp hj).1
      have hi' := hsub hi
      have hn : 2 ≤ ((s.filter fun i => x i % 2^k = r % 2^k)).card := by omega
      obtain ⟨t,ht,heq⟩ := cross_diff (mem_filter.mp hi).2 (mem_filter.mp hj).2
        (fun h => hjn (mem_filter.mpr ⟨hjs,h⟩))
      have hai := ih _ (erase_ssubset his)
      have haj := ih _ (erase_ssubset hjs)
      have eraseBlock (a : ι) (l : ℕ) :
          ((s.erase a).filter fun i => x i % 2^l = r % 2^l) = ((s.filter fun i => x i % 2^l = r % 2^l)).erase a := filter_erase _ _ _
      rw [eraseBlock, eraseBlock, card_erase_of_mem hi', card_erase_of_mem hi] at hai
      rw [eraseBlock, eraseBlock, card_erase_of_mem hj, erase_eq_of_notMem hjn] at haj
      rw [splitNum_rec (Nat.pos_of_ne_zero h0) hlt]
      refine par_rec ht hai haj ?_
      have heh : (∑ j₀ ∈ range k, ((((s.erase i).filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) = (∑ j₀ ∈ range k, ((((s.erase j).filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) :=
        Nat.add_right_cancel ((dyHeight_erase hi' hn).symm.trans (dyHeight_erase hj hn))
      rw [dyHeight_erase hi' hn, heh, pow_add, ← mul_sub, ← dd_rec hx _ his hjs, heq]
      ring

end Dyadic
lemma mass_refine (v : List ℕ) {d l r : ℕ} (hd : 0 < d) (hl : 0 < l) (hr : r < d) :
    mass v d r = ∑ j ∈ range l, mass v (d*l) (r+d*j) := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let y := v.get i % (d*l)
  have hy : y < d*l := Nat.mod_lt _ (by positivity)
  have hmod : y % d = v.get i % d := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have hj : y/d < l := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hy)
  have eq (j : ℕ) (he : y = r + d*j) : v.get i % d = r ∧ j = y/d := by
    rw [← hmod, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    exact ⟨rfl, (Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
      (by rw [Nat.add_mul, one_mul, mul_comm j]; omega)).symm⟩
  rw [sum_eq_single_of_mem (y/d) (mem_range.mpr hj)]
  · have iff : y = r + d*(y/d) ↔ v.get i % d = r :=
      ⟨fun h => (eq _ h).1, fun h => by rw [← h, ← hmod, Nat.mod_add_div]⟩
    exact if_congr iff.symm rfl rfl
  · intro j _ hne
    exact if_neg fun h => hne (eq _ h).2

lemma balanced_of_dvd (hb : OMA.S_mo_13128.Balanced v M) {d : ℕ} (hd : d ∣ M) :
    OMA.S_mo_13128.Balanced v d := by
  obtain ⟨l,rfl⟩ := hd
  have hp := hb.1
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hp; omega)
  have hl : 0 < l := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hp; omega)
  refine ⟨hd, ?_⟩
  intro a b
  rw [mass_refine v hd hl a.isLt, mass_refine v hd hl b.isLt]
  refine sum_congr rfl fun j hj => ?_
  have hle := Nat.mul_le_mul_left d (show j+1 ≤ l from mem_range.mp hj)
  rw [Nat.mul_add, Nat.mul_one] at hle
  exact hb.2 ⟨a.val+d*j,by omega⟩ ⟨b.val+d*j,by omega⟩

lemma dd_dyadic_eq (hv : Valid N v) (k r : ℕ) :
    (∑ i ∈ (univ : Finset (Fin v.length)), (if v.get i % 2^(k+1) = r % 2^(k+1) then 1 else 0 : ℚ) / ∏ j ∈ (univ : Finset (Fin v.length)).erase i, ((v.get j : ℚ) - v.get i)) =
      (-1 : ℚ)^r * mass v (2^(k+1)) (r % 2^(k+1)) := by
  rw [mass, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : v.get i % 2^(k+1) = r % 2^(k+1)
  · have hp : v.get i % 2 = r % 2 := Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero k)) h
    rw [if_pos h, if_pos h, signed_weight hv i, hp, neg_one_pow_eq_pow_mod_two r]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;> rw [hr] <;> norm_num
  · rw [if_neg h, if_neg h, zero_div, mul_zero]

lemma mass_dyadic_eq (hv : Valid N v) (hn : 2 ≤ N) (hb : OMA.S_mo_13128.Balanced v M)
    {k : ℕ} (hd : 2^(k+1) ∣ M) (r : ℕ) :
    (2 : ℚ)^k * mass v (2^(k+1)) (r % 2^(k+1)) = mass v 2 0 := by
  have h := total_mass (balanced_of_dvd hb hd) (Nat.mod_lt r (by positivity))
  rw [total_parity hv hn, Nat.cast_pow, Nat.cast_ofNat, pow_succ', mul_assoc] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h

lemma height_gt {ι : Type*} (x : ι → ℕ) (s : Finset ι) (r k : ℕ) (hk : 0 < k)
    (hn : 3 ≤ ((s.filter fun i => x i % 2^k = r % 2^k)).card) : k < (∑ j₀ ∈ range k, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) := by
  have hle : ∑ _ ∈ range k, (2 : ℕ) ≤ (∑ j₀ ∈ range k, (((s.filter fun i => x i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) := by
    refine sum_le_sum fun j hj => ?_
    have := card_le_card (block_mono x s r (show j+1 ≤ k from mem_range.mp hj))
    omega
  simp only [sum_const, card_range, smul_eq_mul] at hle
  omega

theorem dyadic_binomial (hv : Valid N v) (hn : 2 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) {k : ℕ} (hk : 0 < k)
    (hd : 2^(k+1) ∣ M) (r : ℕ) (hc : 3 ≤ ((univ.filter fun i => v.get i % 2^k = r % 2^k)).card) :
    2 ∣ Nat.choose (((univ.filter fun i => v.get i % 2^k = r % 2^k)).card - 2)
      (((univ.filter fun i => v.get i % 2^(k+1) = r % 2^(k+1))).card - 1) := by
  have h := residue_parity hv.2.2.1.injective r k univ
  have hb' := balanced_of_dvd hb hd
  have hpos : 0 < ((univ.filter fun i => v.get i % 2^(k+1) = r % 2^(k+1))).card :=
    fiber_pos hv (by omega) hb' (Nat.mod_lt _ hb'.1)
  rw [if_neg hpos.ne', dd_dyadic_eq hv] at h
  refine par_even h ?_
  have hgt := height_gt _ _ _ _ hk hc
  obtain ⟨l,hL⟩ := Nat.exists_eq_add_of_lt hgt
  obtain ⟨d,z,hd',hz⟩ := parity_oddDen hv
  have hpow : (∑ j₀ ∈ range k, (((univ.filter fun i => v.get i % 2^(j₀+1) = r % 2^(j₀+1))).card - 1)) = l + 1 + k := by omega
  rw [hpow, pow_add, pow_succ]
  refine ⟨d,2^l * (-1)^r * z, hd', ?_⟩
  have ha := mass_dyadic_eq hv hn hb hd r
  push_cast
  rw [← hz, ← ha]
  ring

lemma choose_pred_power_odd (l t : ℕ) (ht : t < 2^l) :
    Odd ((2^l-1).choose t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hdiv := Nat.prime_two.dvd_choose_pow (n := l) (Nat.succ_ne_zero t) ht.ne
    have he := Nat.choose_succ_succ (2^l-1) t
    rw [show Nat.succ (2^l-1) = 2^l by omega] at he
    rw [he] at hdiv
    simp only [Nat.succ_eq_add_one] at hdiv ⊢
    have hi := Nat.odd_iff.mp (ih (by omega))
    apply Nat.odd_iff.mpr
    omega

lemma block_strict (hv : Valid N v) (hn : 0 < N) (hb : OMA.S_mo_13128.Balanced v M)
    {k r : ℕ} (hd : 2^(k+1) ∣ M) (hr : r < 2^k) :
    ((univ.filter fun i => v.get i % 2^(k+1) = r % 2^(k+1))).card < ((univ.filter fun i => v.get i % 2^k = r % 2^k)).card := by
  have hs : r + 2^k < 2^(k+1) := by rw [pow_succ]; omega
  have hf := fiber_pos hv hn (balanced_of_dvd hb hd) hs
  obtain ⟨i,hi⟩ := card_pos.mp hf
  have he := (mem_filter.mp hi).2
  apply card_lt_card
  apply (ssubset_iff_of_subset (block_mono v.get univ r (show k ≤ k+1 by omega))).mpr
  refine ⟨i, mem_filter.mpr ⟨mem_univ _,?_⟩, ?_⟩
  · rw [← Nat.mod_mod_of_dvd (v.get i) (Nat.pow_dvd_pow 2 (show k ≤ k+1 by omega)), he,
      Nat.add_mod_right]
  · intro hx
    have hy := (mem_filter.mp hx).2
    rw [Nat.mod_eq_of_lt (by omega : r < 2^(k+1))] at hy
    omega

/-- An internal dyadic residue class can never have size one more
than a positive power of two. -/
theorem block_ne_pow_succ (hv : Valid N v) (hn : 2 ≤ N)
    (hb : OMA.S_mo_13128.Balanced v M) {k : ℕ} (hk : 0 < k)
    (hd : 2^(k+1) ∣ M) {r : ℕ} (hr : r < 2^k) {l : ℕ} (hl : 0 < l) :
    ((univ.filter fun i => v.get i % 2^k = r % 2^k)).card ≠ 2^l + 1 := by
  intro hc
  have hp : 1 < 2^l := one_lt_pow₀ (by decide) hl.ne'
  have he := dyadic_binomial hv hn hb hk hd r (by omega)
  have hlt := block_strict hv (by omega) hb hd hr
  rw [hc, show 2^l+1-2 = 2^l-1 by omega] at he
  have ho := choose_pred_power_odd l (((univ.filter fun i => v.get i % 2^(k+1) = r % 2^(k+1))).card-1) (by omega)
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr he)

lemma parity_count (hv : Valid N v) (r : ℕ) (hr : r < 2) :
    ((univ.filter fun i => v.get i % 2^1 = r % 2^1)).card = (N+1-r)/2 := by
  have hlen := hv.1
  have iff (i : Fin v.length) : i ∈ (univ.filter fun i => v.get i % 2^1 = r % 2^1) ↔ i.val % 2 = r := by
    simp only [mem_filter, pow_one, mem_univ, true_and, hv.2.2.2, Nat.mod_eq_of_lt hr]
  rw [← card_range ((N+1-r)/2)]
  refine card_bij (fun i _ => i.val/2) ?_ ?_ ?_
  · intro i hi
    rw [mem_range]
    have := (iff i).mp hi
    omega
  · intro i hi j hj he
    have := (iff i).mp hi
    have := (iff j).mp hj
    exact Fin.ext (by omega)
  · intro j hj
    have hj' := mem_range.mp hj
    let i : Fin v.length := ⟨2*j+r, by omega⟩
    refine ⟨i, (iff i).mpr ?_, ?_⟩ <;> dsimp only [i] <;> omega

/-- Three consecutive lengths after each power of two at least four
cannot support a modulus divisible by four. -/
theorem no_four_near_pow (hf : Feasible N M) {l : ℕ} (hl : 0 < l)
    (hlo : 2^(l+1) < N) (hhi : N ≤ 2^(l+1)+3) : ¬ 4 ∣ M := by
  rintro hd
  obtain ⟨v,hv,hb⟩ := hf
  rw [pow_succ] at hlo hhi
  have hp : 1 < 2^l := one_lt_pow₀ (by decide) hl.ne'
  obtain ⟨r,hr,he⟩ : ∃ r < 2, (N+1-r)/2 = 2^l+1 := by
    by_cases h : N = 2^l*2+3
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨0, by decide, by omega⟩
  exact block_ne_pow_succ hv (by omega) hb (k := 1) (by decide) hd hr hl
    ((parity_count hv r hr).trans he)

/-- The optimum through length six. -/
theorem small_optimal {m : ℕ} (hn : 0 < N) (hn' : N ≤ 6) (hf : Feasible N m) :
    m ≤ min N 2 := by
  have hle : m ≤ N := by
    obtain ⟨v,hv,hb⟩ := hf
    exact modulus_le hv hn hb
  by_cases h : 3 ≤ m
  · have ht := twice_le hn h hf
    have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have := odd_strict hn h ho hf
    omega
  · omega

theorem nine_ten_upper {m : ℕ} (hn : N = 9 ∨ N = 10) (hf : Feasible N m) : m ≤ 3 := by
  by_contra! hm
  have ht := twice_le (by omega) (by omega) hf
  have h4 := no_four_near_pow hf (l := 2) (by decide) (by omega) (by omega)
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have := odd_strict (by omega) (by omega) ho hf
  omega

section PrimeBounds

open Polynomial

variable {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]

lemma dd_shift {x : ι → ℕ} (hx : Function.Injective x) (f : ι → ℚ)
    {s : Finset ι} {a : ι} (ha : a ∈ s) (r : ℚ) :
    (∑ i ∈ s, (((x i : ℚ) - r) * f i) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) =
      ((x a : ℚ) - r) * (∑ i ∈ s, f i / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) - (∑ i ∈ (s.erase a), f i / ∏ j ∈ (s.erase a).erase i, ((x j : ℚ) - x i)) := by
  rw [dd_erase hx f ha, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul, ← mul_div_assoc]
  ring

lemma dd_monomial {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι)
    (t : ℕ) (ht : t < s.card) :
    (∑ i ∈ s, ((x i : ℚ)^t) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = if t+1 = s.card then (-1)^t else 0 := by
  induction t generalizing s with
  | zero =>
    rw [dd_const hx _ 1 s (fun _ _ => pow_zero _),pow_zero]
    simp [eq_comm]
  | succ t ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have h := dd_shift hx (fun i => (x i : ℚ)^t) ha 0
    simp only [sub_zero, ← pow_succ'] at h
    rw [h, ih s (by omega), if_neg (by omega : t+1 ≠ s.card),
      ih (s.erase a) (by rw [card_erase_of_mem ha]; omega), card_erase_of_mem ha,
      pow_succ, mul_zero, zero_sub]
    split_ifs <;> first | omega | ring

lemma dd_polynomial {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι)
    (g : ℚ[X]) (hdeg : g.natDegree+1 = s.card) :
    (∑ i ∈ s, (g.eval (x i : ℚ)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = g.leadingCoeff * (-1)^g.natDegree := by
  calc
    _ = ∑ t ∈ range (g.natDegree+1), g.coeff t * (∑ i ∈ s, ((x i : ℚ)^t) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_eq_sum_range' (Nat.lt_succ_self g.natDegree) _, sum_div]
      exact sum_congr rfl fun j _ => mul_div_assoc _ _ _
    _ = _ := by
      rw [sum_eq_single_of_mem g.natDegree (mem_range.mpr (Nat.lt_succ_self _))]
      · rw [dd_monomial hx _ _ (by omega), if_pos hdeg, coeff_natDegree]
      · intro j hj hne
        have := mem_range.mp hj
        rw [dd_monomial hx _ _ (by omega), if_neg (by omega), mul_zero]

/-- Separation c between distinct discs bounds divided differences of a locally
constant function without introducing factors for the small internal gaps. -/
lemma norm_dd_residue_sep {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι) (r : ℕ)
    {u : ℕ} {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b)) :
    c^s.card * padicNorm p ((∑ i ∈ s, (if x i % u = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ha : ∃ a ∈ s, x a % u = r
    · obtain ⟨a,has,ha⟩ := ha
      by_cases hb : ∃ b ∈ s, x b % u ≠ r
      · obtain ⟨b,hbs,hb⟩ := hb
        have hu := hsep a b (by rw [ha]; exact Ne.symm hb)
        have hia := ih _ (erase_ssubset has)
        have hib := ih _ (erase_ssubset hbs)
        rw [card_erase_of_mem has] at hia
        rw [card_erase_of_mem hbs] at hib
        have hs := card_pos.mpr ⟨a,has⟩
        rw [show c^s.card = c^(s.card-1) * c from by
          rw [← pow_succ, Nat.sub_add_cancel hs], mul_assoc]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (padicNorm.nonneg _))
          (by positivity)).trans ?_
        rw [← padicNorm.mul, dd_rec hx _ has hbs]
        refine (mul_le_mul_of_nonneg_left padicNorm.sub (by positivity : 0 ≤ c^(s.card-1))).trans ?_
        rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ c^(s.card-1))]
        exact max_le hia hib
      · push Not at hb
        rw [dd_const hx _ 1 s (fun i hi => if_pos (hb i hi))]
        split
        · simpa using pow_le_one₀ hc.le h1 (n := s.card)
        · simp
    · push Not at ha
      rw [dd_const hx _ 0 s (fun i hi => if_neg (ha i hi)), ite_self]
      simp

lemma norm_dd_moment_sep {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι)
    {u : ℕ} {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b))
    {r : ℕ} (hr : r < u) (t : ℕ) :
    c^s.card * padicNorm p
      ((∑ i ∈ s, (((x i : ℚ) - r)^t * (if x i % u = r then 1 else 0)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) ≤
      padicNorm p u ^ (t+1 - (s.filter fun i => x i % u = r).card) := by
  by_cases hem : (s.filter fun i => x i % u = r).card = 0
  · have he' := card_filter_eq_zero_iff.mp hem
    have hzero : ∀ i ∈ s, ((x i : ℚ) - r)^t * (if x i % u = r then 1 else 0) = 0 :=
      fun i hi => by rw [if_neg (he' i hi), mul_zero]
    rw [dd_const hx _ 0 s hzero, ite_self,padicNorm.zero,mul_zero]
    exact pow_nonneg (padicNorm.nonneg _) _
  have hpos := Nat.pos_of_ne_zero hem
  clear hem
  induction t generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.sub_eq_zero_of_le hpos]
    exact norm_dd_residue_sep hx s r hc h1 hsep
  | succ t ih =>
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    obtain ⟨has, har⟩ := mem_filter.mp ha
    have hd : (u : ℤ) ∣ (x a : ℤ) - r :=
      Nat.modEq_iff_dvd.mp (show r % u = x a % u by rw [har, Nat.mod_eq_of_lt hr])
    have hu : padicNorm p ((x a : ℚ) - r) ≤ padicNorm p u := by
      obtain ⟨m,hm⟩ := hd
      have hq : (x a : ℚ) - r = u * (m : ℚ) := by exact_mod_cast hm
      rw [hq, padicNorm.mul]
      exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
    let F (i : ι) := ((x i : ℚ) - r)^t * (if x i % u = r then 1 else 0)
    have hs := dd_shift hx F has r
    simp only [F, ← mul_assoc, ← pow_succ'] at hs
    rw [hs]
    refine (mul_le_mul_of_nonneg_left padicNorm.sub (by positivity : 0 ≤ c^s.card)).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ c^s.card)]
    refine max_le ?_ ?_
    · rw [padicNorm.mul, mul_left_comm]
      refine (mul_le_mul hu (ih s hpos) (mul_nonneg (by positivity) (padicNorm.nonneg _))
        (padicNorm.nonneg _)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm.of_nat _) (by omega)
    · by_cases he : ((s.erase a).filter fun i => x i % u = r).card = 0
      · have he' := card_filter_eq_zero_iff.mp he
        have hzero : ∀ i ∈ s.erase a, F i = 0 := fun i hi => by
          unfold F
          rw [if_neg (he' i hi), mul_zero]
        rw [dd_const hx F 0 (s.erase a) hzero, ite_self,padicNorm.zero,mul_zero]
        exact pow_nonneg (padicNorm.nonneg _) _
      · have h := ih (s.erase a) (Nat.pos_of_ne_zero he)
        rw [filter_erase,card_erase_of_mem ha, card_erase_of_mem has] at h
        rw [show t+1-((s.filter fun i => x i % u = r).card-1) =
          t+1+1-(s.filter fun i => x i % u = r).card by omega] at h
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hc.le h1 (Nat.sub_le s.card 1)) (padicNorm.nonneg _)).trans h

lemma exists_primitive (f : ℚ[X]) : ∃ g : ℚ[X], derivative g = f := by
  let g := ∑ j ∈ range (f.natDegree+1), C (f.coeff j / ((j+1 : ℕ) : ℚ)) * X^(j+1)
  refine ⟨g, ?_⟩
  unfold g
  rw [derivative_sum]
  refine Eq.trans ?_ f.as_sum_range_C_mul_X_pow.symm
  refine sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul,
    div_mul_cancel₀ _ (by positivity)]

lemma primitive_taylor {g : ℚ[X]} {f : ℤ[X]} (h : derivative g = f.map (Int.castRingHom ℚ))
    (r j : ℕ) :
    (taylor (r : ℚ) g).coeff (j+1) =
      (((taylor (r : ℤ) f).coeff j : ℤ) : ℚ) / ((j+1 : ℕ) : ℚ) := by
  have he : derivative (taylor (r : ℚ) g) = (taylor (r : ℤ) f).map (Int.castRingHom ℚ) := by
    rw [map_taylor, taylor_apply, derivative_comp, derivative_X_add_C, one_mul, h, taylor_apply]
    simp
  have hc := congrArg (fun F : ℚ[X] => F.coeff j) he
  rw [coeff_derivative, coeff_map] at hc
  apply (eq_div_iff (by positivity : ((j+1 : ℕ) : ℚ) ≠ 0)).mpr
  simpa using hc

lemma taylor_vanishing {f : ℤ[X]} {m r : ℕ} (h : (X - C (r : ℤ))^m ∣ f)
    (j : ℕ) (hj : j < m) : (taylor (r : ℤ) f).coeff j = 0 := by
  obtain ⟨F,hF⟩ := h
  rw [hF,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) j hj

lemma norm_p_pow_lt {t u : ℕ} (hu : ¬ p^u ∣ t) :
    padicNorm p p ^ u < padicNorm p t := by
  have hnon : ¬ ((p^u : ℕ) : ℤ) ∣ (t : ℤ) := by exact_mod_cast hu
  have h := lt_of_not_ge (mt (padicNorm.dvd_iff_norm_le (p := p) (n := u) (z := (t : ℤ))).mpr hnon)
  simpa only [padicNorm.padicNorm_p_of_prime, Int.cast_natCast, zpow_neg, zpow_natCast, inv_pow] using h

lemma class_norm_primitive_sep {x : ι → ℕ} (hx : Function.Injective x) (s : Finset ι)
    {g : ℚ[X]} {f : ℤ[X]} (h : derivative g = f.map (Int.castRingHom ℚ))
    {u : ℕ} {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b))
    {r : ℕ} (hr : r < u) {m : ℕ} (hm : (X - C (r : ℤ))^m ∣ f)
    (hbound : ∀ t : ℕ, m < t → t ≤ g.natDegree →
      padicNorm p u ^ (t+1 - (s.filter fun i => x i % u = r).card) <
        c^s.card * padicNorm p t)
    (hz : (∑ i ∈ s, (if x i % u = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = 0) :
    padicNorm p ((∑ i ∈ s, (g.eval (x i : ℚ) * (if x i % u = r then 1 else 0)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) < 1 := by
  let H (t : ℕ) := (∑ i ∈ s, (((x i : ℚ)-r)^t * (if x i % u = r then 1 else 0)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
  have he : (∑ i ∈ s, (g.eval (x i : ℚ) * (if x i % u = r then 1 else 0)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) =
      ∑ t ∈ range (g.natDegree+1), (taylor (r : ℚ) g).coeff t * H t := by
    simp only [H,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← taylor_eval_sub (r : ℚ) g (x i),
      eval_eq_sum_range' (n := g.natDegree+1) (by rw [natDegree_taylor]; omega), sum_mul, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc,mul_div_assoc]
  rw [he]
  apply padicNorm.sum_lt' _ zero_lt_one
  intro t ht
  rcases t with _ | j
  · have hzero : H 0 = 0 := by simpa only [H,pow_zero,one_mul] using hz
    rw [hzero, mul_zero, padicNorm.zero]
    exact zero_lt_one
  · have hj := mem_range.mp ht
    rw [primitive_taylor h]
    by_cases hs : j < m
    · rw [taylor_vanishing hm _ hs, Int.cast_zero, zero_div, zero_mul, padicNorm.zero]
      exact zero_lt_one
    · have hlt := hbound (j+1) (by omega) (by omega)
      have hH : padicNorm p (H (j+1)) < padicNorm p ((j+1 : ℕ) : ℚ) :=
        lt_of_mul_lt_mul_left ((norm_dd_moment_sep hx s hc h1 hsep hr (j+1)).trans_lt hlt)
          (by positivity : 0 ≤ c^s.card)
      have htpos := lt_of_le_of_lt (padicNorm.nonneg _) hH
      rw [padicNorm.mul,padicNorm.div,div_mul_eq_mul_div,div_lt_one htpos]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans_lt hH

/-- Incompatible multiplicities for a primitive whose derivative has
the specified orders at each integer residue. -/
theorem incompatible_orders_sep {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) {u : ℕ} (hu : 0 < u)
    {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b))
    (m : ℕ → ℕ)
    (hm : (∑ r ∈ range u, m r) + 2 = s.card)
    (hb : ∀ r < u, ∀ t : ℕ, m r < t → t < s.card →
      padicNorm p u ^ (t+1 - (s.filter fun i => x i % u = r).card) <
        c^s.card * padicNorm p t)
    (hz : ∀ r < u, (∑ i ∈ s, (if x i % u = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = 0) : False := by
  let f : ℤ[X] := ∏ r ∈ range u, (X - C (r : ℤ))^(m r)
  have hf : f.Monic := monic_prod_of_monic _ _ fun r _ => (monic_X_sub_C _).pow _
  have hdeg : f.natDegree + 2 = s.card := by
    unfold f
    rw [natDegree_prod_of_monic _ _ (fun r _ => (monic_X_sub_C _).pow _)]
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hm
  obtain ⟨g,hg⟩ := exists_primitive (f.map (Int.castRingHom ℚ))
  have hd : g.natDegree + 1 = s.card := by
    have h := congrArg natDegree hg
    rw [natDegree_derivative, natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))] at h
    omega
  have hl : g.leadingCoeff * (g.natDegree : ℚ) = 1 := by
    have hg' : (derivative g).Monic := hg.symm ▸ hf.map _
    have hc := hg'.coeff_natDegree
    rw [natDegree_derivative, coeff_derivative, ← Nat.cast_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ g.natDegree), coeff_natDegree] at hc
    exact hc
  have hlt : padicNorm p ((∑ i ∈ s, (g.eval (x i : ℚ)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i))) < 1 := by
    have he : (∑ i ∈ s, (g.eval (x i : ℚ)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = ∑ r ∈ range u,
        (∑ i ∈ s, (g.eval (x i : ℚ) * (if x i % u = r then 1 else 0)) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_div, ← mul_sum, sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.mod_lt (x i) hu)), mul_one]
    rw [he]
    refine padicNorm.sum_lt' ?_ zero_lt_one
    intro r hr
    exact class_norm_primitive_sep hx s hg hc h1 hsep (mem_range.mp hr) (dvd_prod_of_mem _ hr)
      (fun t ht ht' => hb r (mem_range.mp hr) t ht (by omega)) (hz r (mem_range.mp hr))
  have hunit : padicNorm p ((-1:ℚ)^g.natDegree) = 1 := by
    rcases Nat.even_or_odd g.natDegree with h | h <;> rw [h.neg_one_pow] <;> simp
  rw [dd_polynomial hx s g hd, padicNorm.mul, hunit, mul_one] at hlt
  have h1 := congrArg (padicNorm p) hl
  rw [padicNorm.mul, padicNorm.one] at h1
  exact ((mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt hlt).ne h1

lemma incompatible_orders {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) (m : ℕ → ℕ)
    (hm : (∑ r ∈ range p, m r) + 2 = s.card)
    (hb : ∀ r < p, ∀ t : ℕ, m r < t → t < s.card →
      ¬ p^(t+1 - (s.filter fun i => x i % p = r).card) ∣ t)
    (hz : ∀ r < p, (∑ i ∈ s, (if x i % p = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = 0) : False := by
  have hsep (a b : ι) (hne : x a % p ≠ x b % p) :
      1 ≤ padicNorm p ((x a : ℚ) - x b) := by
    have hnd : ¬ (p : ℤ) ∣ (x a : ℤ) - x b :=
      fun h => hne (Nat.modEq_iff_dvd.mpr h).symm
    simpa only [Int.cast_sub, Int.cast_natCast] using
      ((padicNorm.int_eq_one_iff (p:=p) _).mpr hnd).ge
  apply incompatible_orders_sep hx s hs (Fact.out : Nat.Prime p).pos zero_lt_one le_rfl
    hsep m hm _ hz
  intro r hr t ht ht'
  simpa using norm_p_pow_lt (hb r hr t ht ht')

lemma norm_at_least {z : ℤ} {d : ℕ} (hz : ¬ (p : ℤ)^(d+1) ∣ z) :
    padicNorm p p ^ d ≤ padicNorm p (z : ℚ) := by
  rw [padicValInt_dvd_iff, not_or] at hz
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hz.1 : (z : ℚ) ≠ 0),
    padicValRat.of_int, zpow_neg, zpow_natCast, ← inv_pow, ← padicNorm.padicNorm_p_of_prime]
  exact pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm.of_nat _) (by omega)

lemma norm_pow_nat (p : ℕ) [Fact p.Prime] (d : ℕ) :
    padicNorm p ((p^d : ℕ) : ℚ) = padicNorm p p ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, Nat.cast_mul, padicNorm.mul, ih, pow_succ]

lemma norm_of_prod (t : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ t, padicNorm p (f i) ≤ 1) :
    padicNorm p (∏ i ∈ t, f i) ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hf _ (mem_insert_self _ _))).trans
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma norm_diff_nat (a b : ℕ) : padicNorm p ((a : ℚ) - b) ≤ 1 := by
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (padicNorm.of_int (p:=p) ((a : ℤ) - b))

lemma no_separated_discs {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) {u : ℕ} (hu : 0 < u)
    {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b))
    (hdeg : ∀ t : ℕ, 0 < t → t < s.card → padicNorm p u < c^s.card * padicNorm p t)
    (hz : ∀ r < u, (∑ i ∈ s, (if x i % u = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) = 0)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : x a % u ≠ x b % u) : False := by
  let n (r : ℕ) := (s.filter fun i => x i % u = r).card
  let m (r : ℕ) := n r - (if x a % u = r then 1 else 0) - (if x b % u = r then 1 else 0)
  have hn : ∑ r ∈ range u, n r = s.card := by
    have h : Set.MapsTo (fun i => x i % u) s (range u) :=
      fun i _ => mem_range.mpr (Nat.mod_lt _ hu)
    exact (card_eq_sum_card_fiberwise h).symm
  have hma : 0 < n (x a % u) := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hmb : 0 < n (x b % u) := card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  have he (r : ℕ) : m r + (if x a % u = r then 1 else 0) +
      (if x b % u = r then 1 else 0) = n r := by
    unfold m
    split_ifs <;> first | omega | subst r; omega
  have hh : (∑ r ∈ range u, m r) + 2 = s.card := by
    have ht := sum_congr (s₁ := range u) rfl (fun r _ => he r)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.mod_lt _ hu)),
      sum_ite_eq_of_mem _ _ _ (mem_range.mpr (Nat.mod_lt _ hu)), hn] at ht
    omega
  apply incompatible_orders_sep hx s hs hu hc h1 hsep m hh _ hz
  intro r _ t ht ht'
  have hnt : n r ≤ t := by unfold m at ht; split_ifs at ht <;> omega
  refine lt_of_le_of_lt ?_ (hdeg t (by omega) ht')
  change padicNorm p u ^ (t+1-n r) ≤ _
  simpa only [pow_one] using pow_le_pow_of_le_one (padicNorm.nonneg (p:=p) (u:ℚ))
    (padicNorm.of_nat _) (show 1 ≤ t+1-n r by omega)

lemma integral_disc_sum {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) {w : ι → ℤ} {K : ℚ}
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    (r u : ℕ) :
    ((∑ i ∈ s.filter (fun i => x i % u = r), w i : ℤ) : ℚ) =
      K * (∑ i ∈ s, (if x i % u = r then 1 else 0 : ℚ) / ∏ j ∈ s.erase i, ((x j : ℚ) - x i)) := by
  rw [Int.cast_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hne : (∏ j ∈ s.erase i, ((x j : ℚ)-x i)) ≠ 0 := by
    exact prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
      (by exact_mod_cast hx.ne (ne_of_mem_erase hj)))
  split
  · rw [hw i hi, mul_assoc, mul_one_div, div_self hne, mul_one]
  · rw [zero_div, mul_zero]

lemma collision_bound {x : ι → ℕ} (s : Finset ι) {w : ι → ℤ} {K : ℚ}
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    {u : ℕ} {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (he : x a % u = x b % u) : padicNorm p K ≤ padicNorm p u := by
  have h := Nat.modEq_iff_dvd.mp (show x a ≡ x b [MOD u] from he)
  obtain ⟨z,hz⟩ := h
  have heq : (x b : ℚ) - x a = ↑u * (z : ℚ) := by exact_mod_cast hz
  rw [hw a ha, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hab.symm,hb⟩), heq,
    padicNorm.mul, padicNorm.mul, padicNorm.mul]
  refine (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (padicNorm.nonneg _)
    (padicNorm.nonneg _)) (padicNorm.nonneg _)) (padicNorm.of_int _)).trans ?_
  refine (mul_le_of_le_one_right (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
    (norm_of_prod _ _ (fun j _ => norm_diff_nat _ _))).trans ?_
  exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)

/-- If a close pair survives, two separated discs force either a small
p-adic subset sum of integer residues, or a small p-adic degree. -/
theorem separated_injective {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) {u : ℕ} (hu : 0 < u)
    {c : ℚ} (hc : 0 < c) (h1 : c ≤ 1)
    (hsep : ∀ a b, x a % u ≠ x b % u → c ≤ padicNorm p ((x a : ℚ)-x b))
    (hdeg : ∀ t : ℕ, 0 < t → t < s.card → padicNorm p u < c^s.card * padicNorm p t)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : x a % u ≠ x b % u)
    {w : ι → ℤ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    (hsum : ∀ t : Finset ι, ∑ i ∈ t, w i ≠ 0 →
      padicNorm p u < c^s.card * padicNorm p ((∑ i ∈ t, w i : ℤ) : ℚ)) :
    Set.InjOn (fun i => x i % u) s := by
  intro i hi j hj hij
  by_contra hne
  have hKU := collision_bound (p:=p) s hw hi hj hne hij
  apply no_separated_discs hx s hs hu hc h1 hsep hdeg _ ha hb hab
  intro r _
  apply (mul_right_inj' hK).mp
  rw [← integral_disc_sum hx s hw r u, mul_zero, Int.cast_eq_zero]
  by_contra h
  have hlt := hsum _ h
  rw [integral_disc_sum hx s hw r u, padicNorm.mul, mul_left_comm] at hlt
  exact (lt_of_lt_of_le hlt (mul_le_of_le_one_right (padicNorm.nonneg _)
    (norm_dd_residue_sep hx s r hc h1 hsep))).not_ge hKU

lemma norm_step_lt {d D e n : ℕ} (hD : d*n+e < D) {z : ℤ} (hz : ¬(p : ℤ)^(e+1) ∣ z) :
    padicNorm p ((p^D : ℕ) : ℚ) < (padicNorm p p ^ d)^n * padicNorm p z := by
  rw [norm_pow_nat, ← pow_mul]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (norm_at_least hz)
    (pow_nonneg (padicNorm.nonneg _) _))
  rw [← pow_add]
  have hp : 0 < padicNorm p p :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero
      (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero : (p : ℚ) ≠ 0)))
  exact pow_lt_pow_right_of_lt_one₀ hp padicNorm.padicNorm_p_lt_one_of_prime hD

lemma image_shrinks {α : Type*} {x : α → ℕ} {s : Finset α} {u v : ℕ} (h : u ∣ v)
    (hle : (s.image (fun i => x i % v)).card ≤ (s.image (fun i => x i % u)).card)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : x i % u = x j % u) :
    x i % v = x j % v := by
  let t := s.image (fun i => x i % v)
  have he : t.image (fun y => y % u) = s.image (fun i => x i % u) := by
    simp only [t, image_image, Function.comp_def, Nat.mod_mod_of_dvd _ h]
  have ht : Set.InjOn (fun y => y % u) t := card_image_iff.mp
    (le_antisymm card_image_le (by rw [he]; exact hle))
  apply ht (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
  simpa only [Nat.mod_mod_of_dvd _ h] using hij

theorem growth_step {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) {a b : ι} (ha : a ∈ s) (hb : b ∈ s)
    (hab : x a % p ≠ x b % p) {w : ι → ℤ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    {e : ℕ} (hdeg : ∀ t : ℕ, 0 < t → t < s.card → ¬ (p : ℤ)^(e+1) ∣ (t : ℤ))
    (hsum : ∀ t : Finset ι, ∑ i ∈ t, w i ≠ 0 → ¬ (p : ℤ)^(e+1) ∣ ∑ i ∈ t, w i)
    {d D : ℕ} (hD : d*s.card+e < D)
    (hle : (s.image (fun i => x i % p^D)).card ≤ (s.image (fun i => x i % p^(d+1))).card)
    (hsu : ∀ i, i ∈ s) :
    (s.image (fun i => x i % p^D)).card = s.card := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hdp : d < D := by have := Nat.le_mul_of_pos_right d (show 0 < s.card by omega); omega
  have hmod (l : ℕ) (hl : 0 < l) : p ∣ p^l := dvd_pow_self _ hl.ne'
  have hx' : x a % p^D ≠ x b % p^D := by
    intro he
    have hh := congrArg (fun y => y % p) he
    exact hab (by simpa only [Nat.mod_mod_of_dvd _ (hmod D (by omega))] using hh)
  have hsep (i j : ι) (hne : x i % p^D ≠ x j % p^D) :
      padicNorm p p ^ d ≤ padicNorm p ((x i : ℚ)-x j) := by
    have hnd : ¬ (p : ℤ)^(d+1) ∣ (x i : ℤ) - x j := by
      intro h
      have h0 : ((p^(d+1) : ℕ) : ℤ) ∣ (x i : ℤ) - x j := by simpa using h
      exact hne (image_shrinks (pow_dvd_pow p hdp) hle (hsu i) (hsu j)
        (Nat.modEq_iff_dvd.mpr h0).symm)
    simpa only [Int.cast_sub, Int.cast_natCast] using norm_at_least hnd
  have hc : 0 < padicNorm p p := lt_of_le_of_ne (padicNorm.nonneg _)
    (Ne.symm (padicNorm.nonzero (by positivity : (p : ℚ) ≠ 0)))
  apply card_image_of_injOn
  refine separated_injective hx s hs (by positivity) (pow_pos hc d)
    (pow_le_one₀ hc.le (padicNorm.of_nat _)) hsep ?_ ha hb hx' hK hw ?_
  · intro t ht ht'
    simpa only [Int.cast_natCast] using norm_step_lt hD (hdeg t ht ht')
  · exact fun t ht => norm_step_lt hD (hsum t ht)

/-- The number of occupied discs must keep increasing until every disc
contains a single node. In particular, p larger than any nonzero absolute
subset sum cannot divide any primitive difference. -/
theorem distinct_mod_power {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) (hsu : ∀ i, i ∈ s)
    {a b : ι} (hab : x a % p ≠ x b % p) {w : ι → ℤ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    {e : ℕ} (hdeg : ∀ t : ℕ, 0 < t → t < s.card → ¬ (p : ℤ)^(e+1) ∣ (t : ℤ))
    (hsum : ∀ t : Finset ι, ∑ i ∈ t, w i ≠ 0 → ¬ (p : ℤ)^(e+1) ∣ ∑ i ∈ t, w i) :
    Function.Injective (fun i => x i % p^(e*(s.card+1)^s.card+1)) := by
  let D (l : ℕ) := e*(s.card+1)^l+1
  let T (l : ℕ) := s.image (fun i => x i % p^(D l))
  have hl (l : ℕ) : min s.card l ≤ (T l).card := by
    induction l with
    | zero => simp
    | succ l ih =>
      by_cases h : (T (l+1)).card ≤ (T l).card
      · have hD : e*(s.card+1)^l*s.card + e < D (l+1) := by
          have he : e ≤ e*(s.card+1)^l := Nat.le_mul_of_pos_right _ (by positivity)
          unfold D
          rw [pow_succ, ← mul_assoc, Nat.mul_add, mul_one]
          omega
        have heq : (T (l+1)).card = s.card :=
          growth_step hx s hs (hsu a) (hsu b) hab hK hw hdeg hsum hD h hsu
        omega
      · omega
  have hle := hl s.card
  rw [min_self] at hle
  have hi := card_image_iff.mp (le_antisymm card_image_le hle)
  exact fun i j hij => hi (hsu i) (hsu j) hij

theorem gap_dvd {x : ι → ℕ} (hx : Function.Injective x)
    (s : Finset ι) (hs : 3 ≤ s.card) (hsu : ∀ i, i ∈ s)
    (hprim : ∀ q : ℕ, q.Prime → ∃ a b, x a % q ≠ x b % q)
    {w : ι → ℤ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i ∈ s, K = (w i : ℚ) * ∏ j ∈ s.erase i, ((x j : ℚ) - x i))
    {A : ℕ} (hA : 0 < A) (hdeg : ∀ t : ℕ, 0 < t → t < s.card → t ∣ A)
    (hsum : ∀ t : Finset ι, ∑ i ∈ t, w i ≠ 0 → (∑ i ∈ t, w i).natAbs ∣ A)
    {i j : ι} (hij : i ≠ j) :
    ((x i : ℤ) - x j).natAbs ∣ A^((s.card+1)^s.card) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q l hq hl
  let : Fact q.Prime := ⟨hq⟩
  let e := padicValNat q A
  have hno (z : ℤ) (hd : z.natAbs ∣ A) : ¬ (q : ℤ)^(e+1) ∣ z := by
    intro h
    rw [← Nat.cast_pow, Int.natCast_dvd] at h
    exact pow_succ_padicValNat_not_dvd (p:=q) hA.ne' (h.trans hd)
  obtain ⟨a,b,hab⟩ := hprim q hq
  have hi := distinct_mod_power hx s hs hsu hab hK hw (e:=e)
    (fun t ht ht' => hno t (by simpa using hdeg t ht ht'))
    (fun t ht => hno _ (hsum t ht))
  have hle : l ≤ e * (s.card+1)^s.card := by
    by_contra! hlt
    have hd := dvd_trans (pow_dvd_pow q hlt) hl
    have hint : ((q^(e*(s.card+1)^s.card+1) : ℕ) : ℤ) ∣ (x i : ℤ) - x j :=
      Int.natCast_dvd.mpr hd
    exact hij (hi (Nat.modEq_iff_dvd.mpr hint).symm)
  apply dvd_trans (pow_dvd_pow q hle)
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (pow_padicValNat_dvd (p:=q) (n:=A)) _

end PrimeBounds
lemma mod_double_iff {p r : ℕ} (hr : r < p) (x : ℕ) :
    x % p = r ↔ x % (2*p) = r ∨ x % (2*p) = r+p := by
  have hp : 0 < p := by omega
  let y := x % (2*p)
  have hy : y < 2*p := Nat.mod_lt _ (by positivity)
  have he : y % p = x % p := Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
  have hj : y / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr hy
  change x % p = r ↔ y = r ∨ y = r+p
  rw [← he]
  constructor
  · intro h
    have ht := Nat.mod_add_div y p
    rcases (show ∀ t : ℕ, t < 2 → t = 0 ∨ t = 1 by omega) _ hj with e | e
    · rw [e,mul_zero] at ht
      omega
    · rw [e,mul_one] at ht
      omega
  · rintro (e | e)
    · rw [e,Nat.mod_eq_of_lt hr]
    · rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt hr]

lemma signed_class_zero (hv : Valid N v) {p : ℕ} (ho : Odd p)
    (hb : OMA.S_mo_13128.Balanced v (2*p)) {r : ℕ} (hr : r < p) :
    (∑ i ∈ (univ : Finset (Fin v.length)), (if v.get i % p = r then 1 else 0 : ℚ) / ∏ j ∈ (univ : Finset (Fin v.length)).erase i, ((v.get j : ℚ) - v.get i)) = 0 := by
  have he : mass v (2*p) r = mass v (2*p) (r+p) :=
    hb.2 ⟨r,by omega⟩ ⟨r+p,by omega⟩
  calc
    _ = (-1 : ℚ)^r * (mass v (2*p) r - mass v (2*p) (r+p)) := by
      rw [mass, mass, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hmod : v.get i % (2*p) % 2 = v.get i % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
      have hp := Nat.odd_iff.mp ho
      rw [neg_one_pow_eq_pow_mod_two]
      by_cases hi : v.get i % p = r
      · rw [if_pos hi, signed_weight hv i]
        rcases (mod_double_iff hr (v.get i)).mp hi with h | h
        · rw [if_pos h, if_neg (by omega : v.get i % (2*p) ≠ r+p), sub_zero]
          rw [h] at hmod
          rw [← hmod]
          rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> norm_num
        · rw [if_neg (by omega : v.get i % (2*p) ≠ r), if_pos h, zero_sub]
          rw [h] at hmod
          rcases Nat.mod_two_eq_zero_or_one r with e | e
          · rw [e, if_neg (by omega)]; norm_num
          · rw [e, if_pos (by omega)]; norm_num
      · obtain ⟨h0,h1⟩ := not_or.mp (mt (mod_double_iff hr (v.get i)).mpr hi)
        rw [if_neg hi, if_neg h0, if_neg h1, zero_div, sub_zero, mul_zero]
    _ = 0 := by rw [he,sub_self,mul_zero]

lemma four_per_prime (hv : Valid N v) (hn : 0 < N) {p : ℕ} (hp : 3 ≤ p)
    (hb : OMA.S_mo_13128.Balanced v (2*p)) {r : ℕ} (hr : r < p) :
    4 ≤ ((univ.filter fun i : Fin v.length => v.get i % p = r)).card := by
  have h0 := two_per_class hv hn hb (by omega) r (by omega)
  have h1 := two_per_class hv hn hb (by omega) (r+p) (by omega)
  have he : (univ.filter fun i : Fin v.length => v.get i % p = r) = (univ.filter fun i : Fin v.length => v.get i % (2*p) = r) ∪ (univ.filter fun i : Fin v.length => v.get i % (2*p) = (r+p)) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, mod_double_iff hr]
  have hd : Disjoint ((univ.filter fun i : Fin v.length => v.get i % (2*p) = r)) ((univ.filter fun i : Fin v.length => v.get i % (2*p) = (r+p))) := by
    rw [disjoint_left]
    intro i hi hj
    have h := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
    omega
  rw [he,card_union_of_disjoint hd]
  omega

lemma grow_exponent {p t n : ℕ} (hp : 2 ≤ p) (hl : n+1 < p^2) (ht : n+1 ≤ t) :
    t < p^(t+1-n) := by
  induction t, ht using Nat.le_induction with
  | base => rwa [show n+1+1-n = 2 by omega]
  | succ t ht ih =>
    rw [show t.succ+1-n = (t+1-n)+1 by omega, pow_succ]
    have := Nat.mul_le_mul_left (p^(t+1-n)) hp
    omega

lemma no_two_light_classes (hv : Valid N v) (hn : 3 ≤ N)
    {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hb : OMA.S_mo_13128.Balanced v (2*p))
    (hs : ∀ r < p, ((univ.filter fun i : Fin v.length => v.get i % p = r)).card + 1 < p^2)
    {a b : ℕ} (ha : a < p) (hb' : b < p) (hab : a ≠ b)
    (hua : ¬ p ∣ ((univ.filter fun i : Fin v.length => v.get i % p = a)).card) (hub : ¬ p ∣ ((univ.filter fun i : Fin v.length => v.get i % p = b)).card) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m (r : ℕ) := ((univ.filter fun i : Fin v.length => v.get i % p = r)).card - (if r = a then 1 else 0) - (if r = b then 1 else 0)
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have he (r : ℕ) (hr : r < p) : m r + (if r = a then 1 else 0) + (if r = b then 1 else 0) =
      ((univ.filter fun i : Fin v.length => v.get i % p = r)).card := by
    have := four_per_prime hv (by omega) hp3 hb hr
    unfold m
    split_ifs <;> omega
  have hh : (∑ r ∈ range p, m r) + 2 = (univ : Finset (Fin v.length)).card := by
    have ht := sum_congr (s₁ := range p) rfl (fun r hr => he r (mem_range.mp hr))
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq_of_mem' _ _ _ (mem_range.mpr ha),
      sum_ite_eq_of_mem' _ _ _ (mem_range.mpr hb'), total_card v hp.pos] at ht
    rw [card_univ, Fintype.card_fin]
    omega
  apply incompatible_orders hv.2.2.1.injective univ (by simpa [hv.1] using hn) m hh _
    (fun r hr => signed_class_zero hv ho hb hr)
  intro r hr t ht _
  have hle : ((univ.filter fun i : Fin v.length => v.get i % p = r)).card ≤ t := by
    unfold m at ht
    split_ifs at ht <;> omega
  rcases hle.eq_or_lt with e | e
  · subst t
    rw [show ((univ.filter fun i : Fin v.length => v.get i % p = r)).card + 1 - ((univ.filter fun i : Fin v.length => v.get i % p = r)).card = 1 by omega, pow_one]
    unfold m at ht
    split_ifs at ht <;> first | subst r; assumption | omega
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (grow_exponent hp.two_le (hs r hr) e)

lemma group_bound {p a c : ℕ} (ha : a < p) (hv : Valid N v)
    (hl : ∀ r < p, r ≠ a → c ≤ ((univ.filter fun i : Fin v.length => v.get i % p = r)).card) :
    (p-1)*c + ((univ.filter fun i : Fin v.length => v.get i % p = a)).card ≤ N := by
  have hle : (∑ _ ∈ (range p).erase a, c) ≤ ∑ r ∈ (range p).erase a, ((univ.filter fun i : Fin v.length => v.get i % p = r)).card :=
    sum_le_sum (fun r hr => hl r (mem_range.mp (mem_of_mem_erase hr)) (ne_of_mem_erase hr))
  rw [sum_const, card_erase_of_mem (mem_range.mpr ha), card_range, smul_eq_mul] at hle
  have hh := total_card v (show 0 < p by omega)
  rw [← sum_erase_add _ _ (mem_range.mpr ha)] at hh
  have := hv.1
  omega

/-- Large odd prime divisors of an even feasible modulus require quadratically
many levels. In particular a multiple of six needs at least sixteen levels. -/
theorem even_prime_lower (hn : 0 < N) (hf : Feasible N M)
    {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) (hd : 2*p ∣ M) :
    (p-1) * (if p = 3 then 6 else p) + 4 ≤ N := by
  obtain ⟨v,hv,h⟩ := hf
  have hb := balanced_of_dvd h hd
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have hN : 3 ≤ N := by have := modulus_le hv hn hb; omega
  let c := if p = 3 then 6 else p
  have h4 : 4 ≤ c := by have := Nat.odd_iff.mp ho; unfold c; split <;> omega
  have hc (r : ℕ) (hr : r < p) : 4 ≤ ((univ.filter fun i : Fin v.length => v.get i % p = r)).card := four_per_prime hv hn hp3 hb hr
  by_contra! hlt
  have hu (r : ℕ) (hr : r < p) (hl : ((univ.filter fun i : Fin v.length => v.get i % p = r)).card < c) : ¬p ∣ ((univ.filter fun i : Fin v.length => v.get i % p = r)).card := by
    have hh := hc r hr
    by_cases he : p = 3
    · subst p
      simp only [c, if_true] at hl
      omega
    · have : ((univ.filter fun i : Fin v.length => v.get i % p = r)).card < p := by simpa [c,he] using hl
      exact Nat.not_dvd_of_pos_of_lt (by omega) this
  have hs (r : ℕ) (hr : r < p) : ((univ.filter fun i : Fin v.length => v.get i % p = r)).card + 1 < p^2 := by
    have hle := group_bound (c := 4) hr hv (fun i hi _ => hc i hi)
    by_cases he : p = 3
    · subst p
      norm_num at hle hlt ⊢
      omega
    · rw [if_neg he] at hlt
      have hpred : p = (p-1)+1 := by omega
      nlinarith
  have hex : ∃ a < p, ((univ.filter fun i : Fin v.length => v.get i % p = a)).card < c := by
    by_contra! hge
    have h0 := group_bound (a := 0) hp.pos hv (fun i hi _ => hge i hi)
    have := hc 0 hp.pos
    change N < (p-1)*c+4 at hlt
    omega
  obtain ⟨a,ha,hla⟩ := hex
  have hlarge (r : ℕ) (hr : r < p) (hne : r ≠ a) : c ≤ ((univ.filter fun i : Fin v.length => v.get i % p = r)).card := by
    by_contra! hsmall
    exact no_two_light_classes hv hN hp ho hb hs hr ha hne (hu r hr hsmall) (hu a ha hla)
  have := group_bound ha hv hlarge
  have := hc a ha
  change N < (p-1)*c+4 at hlt
  omega

theorem no_six {N M : ℕ} (hn : 0 < N) (hs : N < 16) (hf : Feasible N M) : ¬ 6 ∣ M := by
  intro h
  have he := even_prime_lower hn hf Nat.prime_three (by decide) h
  norm_num at he
  omega


/-- A factorial suffices to clear all possible nonzero subset sums. -/
theorem gaps_dvd_factorial {ι : Type*} [DecidableEq ι] [Fintype ι]
    {x : ι → ℕ} (hx : Function.Injective x) (hn : 3 ≤ Fintype.card ι)
    (hprim : ∀ q : ℕ, q.Prime → ∃ a b, x a % q ≠ x b % q)
    {w : ι → ℤ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i, K = (w i : ℚ) * ∏ j ∈ univ.erase i, ((x j : ℚ) - x i))
    {B : ℕ} (hB : Fintype.card ι ≤ B) (hb : ∑ i, (w i).natAbs ≤ B)
    {i j : ι} (hij : i ≠ j) :
    ((x i : ℤ)-x j).natAbs ∣ (Nat.factorial B)^((Fintype.card ι+1)^Fintype.card ι) := by
  rw [← card_univ]
  refine gap_dvd hx univ (by simpa using hn) (fun _ => mem_univ _) hprim hK
    (fun i _ => hw i) (Nat.factorial_pos B) ?_ ?_ hij
  · intro t ht ht'
    rw [card_univ] at ht'
    exact Nat.dvd_factorial ht (ht'.le.trans hB)
  · intro t ht
    apply Nat.dvd_factorial (Int.natAbs_pos.mpr ht)
    calc
      _ ≤ ∑ i ∈ t, (w i).natAbs := by
        clear ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ i, (w i).natAbs := sum_le_sum_of_subset (subset_univ _)
      _ ≤ B := hb

/-- An explicit height bound for primitive spectra, expressed in terms of
integer multiples of their barycentric weights. -/
theorem height_bound (hv : Valid N v) (hn : 3 ≤ N)
    (hprim : ∀ q : ℕ, q.Prime → ∃ a, ¬ q ∣ v.get a)
    {c : Fin v.length → ℕ} {K : ℚ} (hK : K ≠ 0)
    (hw : ∀ i, (c i : ℚ) = K * weight v i)
    {B : ℕ} (hB : N ≤ B) (hb : ∑ i, c i ≤ B) (i : Fin v.length) :
    v.get i ≤ (Nat.factorial B)^((N+1)^N) := by
  let w (a : Fin v.length) : ℤ :=
    if v.get a % 2 = 0 then (c a : ℤ) else -(c a : ℤ)
  let z : Fin v.length := ⟨0,by rw [hv.1]; omega⟩
  have hz : v.get z = 0 := by
    have hhead := hv.2.1
    rw [List.head?_eq_getElem?] at hhead
    exact (List.getElem?_eq_some_iff.mp hhead).choose_spec
  have hdiff (q : ℕ) (hq : q.Prime) : ∃ a b, v.get a % q ≠ v.get b % q := by
    obtain ⟨a,ha⟩ := hprim q hq
    refine ⟨a,z,?_⟩
    simpa only [hz,Nat.zero_mod] using (mt Nat.dvd_of_mod_eq_zero ha)
  have hwe (a : Fin v.length) :
      K = (w a : ℚ) * ∏ j ∈ univ.erase a, ((v.get j : ℚ) - v.get a) := by
    have hd : (∏ j ∈ univ.erase a, ((v.get j : ℚ) - v.get a)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (by
        exact_mod_cast hv.2.2.1.injective.ne (ne_of_mem_erase hj)))
    apply (div_eq_iff hd).mp
    rw [← mul_one_div, signed_weight hv a]
    unfold w
    split <;> simp [hw]
  by_cases hi : i = z
  · rw [hi, hz]; exact Nat.zero_le _
  have hsize : Fintype.card (Fin v.length) = N := by simp [hv.1]
  have hs : ∑ i, (w i).natAbs ≤ B := by simpa [w, apply_ite Int.natAbs] using hb
  have hd := gaps_dvd_factorial hv.2.2.1.injective (by rw [hsize]; exact hn) hdiff
    hK hwe (by rw [hsize]; exact hB) hs hi
  rw [hsize,hz,Nat.cast_zero,sub_zero,Int.natAbs_natCast] at hd
  exact Nat.le_of_dvd (by positivity) hd


lemma scale_weight {u : List ℕ} {d : ℕ} (hd : 0 < d)
    (e : Fin u.length ≃ Fin v.length) (he : ∀ i, v.get (e i) = d * u.get i)
    (i : Fin u.length) :
    weight u i = (d : ℚ)^(u.length-1) * weight v (e i) := by
  have hprod : (∏ j ∈ univ.erase (e i), |(v.get (e i) : ℚ) - v.get j|) =
      (d : ℚ)^(u.length-1) * ∏ j ∈ univ.erase i, |(u.get i : ℚ) - u.get j| := by
    calc
      _ = ∏ j ∈ univ.erase i, ((d : ℚ) * |(u.get i : ℚ) - u.get j|) := by
        symm
        refine prod_equiv e (fun j => by simp) (fun j _ => ?_)
        rw [he i, he j, Nat.cast_mul, Nat.cast_mul, ← mul_sub, abs_mul, Nat.abs_cast]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin]
  rw [weight, weight, hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma scale_mass {u : List ℕ} {d : ℕ} (hd : 0 < d) (hcop : M.Coprime d)
    (e : Fin u.length ≃ Fin v.length) (he : ∀ i, v.get (e i) = d * u.get i)
    (r : Fin M) :
    mass u M r = (d : ℚ)^(u.length-1) * mass v M ((d*r.val)%M) := by
  unfold mass
  rw [← Equiv.sum_comp e, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hr : u.get i % M = r.val ↔ v.get (e i) % M = (d*r.val)%M := by
    rw [he i]
    constructor
    · intro h
      exact Nat.ModEq.mul_left d (show u.get i ≡ r.val [MOD M] by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using h)
    · intro h
      have h' : u.get i ≡ r.val [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop h
      simpa [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using h'
  simp only [← hr, scale_weight hd e he, mul_ite, mul_zero]

/-- Dividing by the common divisor of all levels preserves feasibility,
including the ordering, parity, and the permutation of residue classes. -/
theorem primitive_witness (hn : 2 ≤ N) (hm : 2 ≤ M) (hf : Feasible N M) :
    ∃ u : List ℕ, Valid N u ∧ OMA.S_mo_13128.Balanced u M ∧
      ∀ q : ℕ, q.Prime → ∃ i, ¬ q ∣ u.get i := by
  obtain ⟨v,hv,hb⟩ := hf
  let d := univ.gcd v.get
  have hdvd (a : Fin v.length) : d ∣ v.get a := gcd_dvd (mem_univ a)
  let a : Fin v.length := ⟨1,by rw [hv.1]; omega⟩
  have hodd : v.get a % 2 = 1 := hv.2.2.2 a
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (hdvd a) (by omega)
  have hd2 : d%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have h0 := (Nat.dvd_of_mod_eq_zero h).trans (hdvd a)
      omega
    · exact h
  have hcop : M.Coprime d := by
    obtain ⟨j,hj⟩ := card_pos.mp (fiber_pos hv (by omega) hb (r:=1) hm)
    have hj' := (mem_filter.mp hj).2
    obtain ⟨k,hk⟩ := hdvd j
    apply Nat.Coprime.symm
    apply Nat.coprime_of_mul_modEq_one k
    rw [Nat.ModEq, ← hk, Nat.mod_eq_of_lt hm]
    exact hj'
  let u := v.map (fun y => y / d)
  have hu : u.length = v.length := List.length_map _
  let e := finCongr hu
  have he (i : Fin u.length) : v.get (e i) = d * u.get i := by
    have h : u.get i = v.get (e i) / d := by simp [u,e, List.get_eq_getElem]
    rw [h, Nat.mul_div_cancel' (hdvd (e i))]
  refine ⟨u,⟨hu.trans hv.1, ?_, ?_, ?_⟩, ⟨hb.1,?_⟩, ?_⟩
  · simp [u, hv.2.1]
  · intro i j hij
    have hlt := hv.2.2.1 (show e i < e j from hij)
    rw [he i, he j] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro i
    have h := hv.2.2.2 (e i)
    rw [he, Nat.mul_mod, hd2, one_mul, Nat.mod_mod] at h
    exact h
  · intro r t
    rw [scale_mass hd hcop e he r, scale_mass hd hcop e he t]
    exact congrArg ((d : ℚ)^(u.length-1) * ·)
      (hb.2 ⟨_, Nat.mod_lt _ hb.1⟩ ⟨_, Nat.mod_lt _ hb.1⟩)
  · intro q hq
    by_contra! h
    have hdiv : d*q ∣ d := by
      apply Finset.dvd_gcd
      intro i _
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [he]
      exact Nat.mul_dvd_mul_left d (h j)
    have hle := Nat.le_of_dvd hd hdiv
    exact (lt_irrefl d) (lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hd) hle)

section Moments

open Polynomial

/-- A measure annihilating monomials through degree n-2 has its residues
determined up to a common factor. Test against the polynomial vanishing
at every node other than the two to be compared. -/
lemma moment_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℕ) (w : ι → ℚ)
    (hm : ∀ t : ℕ, t+1 < Fintype.card ι → ∑ i, w i * (x i : ℚ)^t = 0)
    (i k : ι) :
    w i * (∏ j ∈ univ.erase i, ((x j : ℚ)-x i)) =
      w k * (∏ j ∈ univ.erase k, ((x j : ℚ)-x k)) := by
  by_cases hik : i = k
  · rw [hik]
  let s := (univ.erase i).erase k
  let g : ℚ[X] := ∏ j ∈ s, (C (x j : ℚ)-X)
  have hdeg : g.natDegree + 1 < Fintype.card ι := by
    have h2 : 1 < (univ : Finset ι).card := one_lt_card.mpr
      ⟨i,mem_univ _,k,mem_univ _,hik⟩
    have hle : g.natDegree ≤ s.card := by
      calc
        _ ≤ ∑ j ∈ s, (C (x j : ℚ) - X).natDegree := natDegree_prod_le _ _
        _ = ∑ _j ∈ s, (1 : ℕ) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
        _ = s.card := by simp
    unfold s at hle
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hik,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ] at hle
    rw [card_univ] at h2
    omega
  have hsum : ∑ a, w a * g.eval (x a : ℚ) = 0 := by
    simp only [eval_eq_sum_range' (Nat.lt_succ_self g.natDegree) _, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t ht => ?_
    have hlt := mem_range.mp ht
    simp_rw [mul_left_comm (w _) (g.coeff t)]
    rw [← mul_sum, hm t (by omega), mul_zero]
  have he (a : ι) : g.eval (x a : ℚ) = ∏ j ∈ s, ((x j : ℚ)-x a) := by
    simp [g,eval_prod]
  have h0 : ∑ a ∈ s, w a * g.eval (x a : ℚ) = 0 := by
    refine sum_eq_zero fun a ha => ?_
    rw [he, prod_eq_zero ha (by rw [sub_self]), mul_zero]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hik,mem_univ _⟩), h0, add_zero] at hsum
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hik,mem_univ _⟩),
    ← mul_prod_erase (univ.erase k) _ (mem_erase.mpr ⟨hik,mem_univ _⟩),
    erase_right_comm (a:=k) (b:=i), ← he k]
  change w i * (((x k : ℚ)-x i) * ∏ j ∈ s, ((x j : ℚ)-x i)) = _
  rw [← he i]
  linear_combination ((x k : ℚ)-x i) * hsum

theorem moments_iff (hv : Valid N v) (hn : 0 < N)
    (c : Fin v.length → ℕ) (hpos : ∀ i, 0 < c i) :
    (∀ t : ℕ, t+1 < N →
      ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (v.get i : ℤ)^t = 0) ↔
    ∃ K : ℚ, 0 < K ∧ ∀ i, (c i : ℚ) = K * weight v i := by
  let w (i : Fin v.length) := (-1 : ℚ)^i.val * c i
  have he (i : Fin v.length) :
      w i * (∏ j ∈ univ.erase i, ((v.get j : ℚ)-v.get i)) =
        (c i : ℚ) * (weight v i)⁻¹ := by
    rw [signed_product hv i, weight, inv_inv]
    unfold w
    rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  constructor
  · intro hm
    have hm' (t : ℕ) (ht : t + 1 < Fintype.card (Fin v.length)) :
        ∑ i, w i * (v.get i : ℚ)^t = 0 := by
      rw [Fintype.card_fin,hv.1] at ht
      unfold w
      exact_mod_cast hm t ht
    let z : Fin v.length := ⟨0,by rwa [hv.1]⟩
    refine ⟨(c z : ℚ) * (weight v z)⁻¹,
      mul_pos (Nat.cast_pos.mpr (hpos z)) (inv_pos.mpr (weight_pos hv z)), ?_⟩
    intro i
    have hh := moment_product v.get w hm' i z
    rw [he, he] at hh
    rw [← hh,mul_assoc, inv_mul_cancel₀ (weight_pos hv i).ne',mul_one]
  · rintro ⟨K,_,hK⟩ t ht
    have hc : (univ : Finset (Fin v.length)).card = N := by simp [hv.1]
    have hd := dd_monomial hv.2.2.1.injective univ t (by omega)
    rw [if_neg (by omega)] at hd
    have hw (i : Fin v.length) :
        w i = K / ∏ j ∈ univ.erase i, ((v.get j : ℚ)-v.get i) := by
      have hne : (∏ j ∈ univ.erase i, ((v.get j : ℚ)-v.get i)) ≠ 0 :=
        prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (by
          exact_mod_cast hv.2.2.1.injective.ne (ne_of_mem_erase hj)))
      rw [eq_div_iff hne, he, hK i, mul_assoc, mul_inv_cancel₀ (weight_pos hv i).ne', mul_one]
    have hh : ∑ i, w i * (v.get i : ℚ)^t = 0 := by
      rw [← mul_zero K, ← hd, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hw]; ring
    unfold w at hh
    exact_mod_cast hh

end Moments

lemma clear_weight_denominators (hv : Valid N v) :
    ∃ c : Fin v.length → ℕ, (∀ i, 0 < c i) ∧
      ∃ K : ℚ, 0 < K ∧ ∀ i, (c i : ℚ) = K * weight v i := by
  let d (i : Fin v.length) := (((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ)).natAbs
  have hd (i : Fin v.length) : 0 < d i := Int.natAbs_pos.mpr (denom_pos hv i).ne'
  have he (i : Fin v.length) : (d i : ℚ) * weight v i = 1 := by
    have he' : (d i : ℤ) = ((∏ j₀ ∈ univ.erase i, |(v.get j₀ : ℤ) - v.get i|) : ℤ) := Int.natAbs_of_nonneg (denom_pos hv i).le
    rw [← Int.cast_natCast, he', denom_mul_weight hv i]
  refine ⟨fun i => ∏ j ∈ univ.erase i, d j, fun i => prod_pos fun j _ => hd j,
    ∏ i, (d i : ℚ), prod_pos (fun i _ => Nat.cast_pos.mpr (hd i)), ?_⟩
  intro i
  rw [Nat.cast_prod, ← prod_erase_mul univ _ (mem_univ i), mul_assoc, he, mul_one]

lemma clear_class_mass {c : Fin v.length → ℕ} {K : ℚ}
    (hc : ∀ i, (c i : ℚ) = K * weight v i) (M r : ℕ) :
    ((∑ i, if v.get i % M = r then c i else 0 : ℕ) : ℚ) = K * mass v M r := by
  simp only [Nat.cast_sum, Nat.cast_ite, hc, Nat.cast_zero, mass, mul_sum, mul_ite, mul_zero]

theorem integer_masses (hv : Valid N v) (hn : 0 < N) (hm : 3 ≤ M)
    (hb : OMA.S_mo_13128.Balanced v M) :
    ∃ (c : Fin v.length → ℕ) (q : ℕ),
      (∀ i, 0 < c i ∧ c i < q) ∧
      (∀ t : ℕ, t+1 < N →
        ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (v.get i : ℤ)^t = 0) ∧
      (∀ r < M, ∑ i, (if v.get i % M = r then c i else 0) = q) := by
  obtain ⟨c,hc,K,hK,he⟩ := clear_weight_denominators hv
  let q := ∑ i, if v.get i % M = 0 then c i else 0
  have hq (r : ℕ) (hr : r < M) : ∑ i, (if v.get i % M = r then c i else 0) = q := by
    apply Nat.cast_inj (R:=ℚ) |>.mp
    unfold q
    rw [clear_class_mass he, clear_class_mass he]
    exact congrArg (K * ·) (hb.2 ⟨r,hr⟩ ⟨0,hb.1⟩)
  refine ⟨c,q,?_,(moments_iff hv hn c hc).mpr ⟨K,hK,he⟩, hq⟩
  intro i
  refine ⟨hc i,?_⟩
  let r := v.get i % M
  have hr := Nat.mod_lt (v.get i) hb.1
  have hi : i ∈ (univ.filter fun i : Fin v.length => v.get i % M = r) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hl := two_per_class hv hn hb hm r hr
  have hp : 0 < (((univ.filter fun i : Fin v.length => v.get i % M = r)).erase i).card := by rw [card_erase_of_mem hi]; omega
  have hsum : 0 < ∑ j ∈ ((univ.filter fun i : Fin v.length => v.get i % M = r)).erase i, c j :=
    sum_pos (fun j _ => hc j) (card_pos.mp hp)
  have hqr := hq r hr
  rw [← sum_filter] at hqr
  change (∑ j ∈ (univ.filter fun i : Fin v.length => v.get i % M = r), c j) = q at hqr
  rw [← add_sum_erase _ _ hi] at hqr
  omega

theorem of_integer_masses (hv : Valid N v) (hn : 0 < N) (hm : 0 < M)
    {c : Fin v.length → ℕ} {q : ℕ} (hc : ∀ i, 0 < c i)
    (hmo : ∀ t : ℕ, t+1 < N →
      ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (v.get i : ℤ)^t = 0)
    (hq : ∀ r < M, ∑ i, (if v.get i % M = r then c i else 0) = q) :
    OMA.S_mo_13128.Balanced v M := by
  obtain ⟨K,hK,he⟩ := (moments_iff hv hn c hc).mp hmo
  refine ⟨hm,fun r s => mul_left_cancel₀ hK.ne' ?_⟩
  rw [← clear_class_mass he, ← clear_class_mass he,hq _ r.isLt, hq _ s.isLt]

/-- If every proportion c i / q can be cleared by some d ≤ A, then a
common choice A! works simultaneously, independently of the size of q. -/
lemma clear_small_ratios (hv : Valid N v) (hn : 0 < N)
    {c : Fin v.length → ℕ} {q A : ℕ} (hc : ∀ i, 0 < c i ∧ c i < q)
    {K : ℚ} (hK : 0 < K) (hw : ∀ i, (c i : ℚ) = K * weight v i)
    (hsmall : ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ A ∧ q ∣ d * c i) :
    ∃ (a : Fin v.length → ℕ) (L : ℚ), 0 < L ∧ (∀ i, (a i : ℚ) = L * weight v i) ∧
      ∑ i, a i ≤ N * Nat.factorial A := by
  let z : Fin v.length := ⟨0,by rwa [hv.1]⟩
  have hq : 0 < q := lt_trans (hc z).1 (hc z).2
  have hd (i : Fin v.length) : q ∣ Nat.factorial A * c i := by
    obtain ⟨d,hd,hle,hw'⟩ := hsmall i
    exact hw'.trans (Nat.mul_dvd_mul_right (Nat.dvd_factorial hd hle) _)
  let a (i : Fin v.length) := Nat.factorial A * c i / q
  have ha (i : Fin v.length) : a i * q = Nat.factorial A * c i := Nat.div_mul_cancel (hd i)
  have hfa := Nat.factorial_pos A
  refine ⟨a,(Nat.factorial A : ℚ) * K / q, by positivity, ?_, ?_⟩
  · intro i
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (q : ℚ) ≠ 0), mul_assoc, ← hw]
    exact_mod_cast ha i
  · calc
      _ ≤ ∑ _i : Fin v.length, Nat.factorial A := by
        refine sum_le_sum fun i _ => Nat.le_of_mul_le_mul_right ?_ hq
        rw [ha]
        exact Nat.mul_le_mul_left _ (hc i).2.le
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,hv.1,smul_eq_mul]

theorem bound_from_ratios (hv : Valid N v) (hn : 3 ≤ N)
    (hprim : ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ v.get i)
    {c : Fin v.length → ℕ} {q A : ℕ} (hc : ∀ i, 0 < c i ∧ c i < q)
    (hmo : ∀ t : ℕ, t+1 < N →
      ∑ i, (-1 : ℤ)^i.val * (c i : ℤ) * (v.get i : ℤ)^t = 0)
    (hsmall : ∀ i, ∃ d : ℕ, 0 < d ∧ d ≤ A ∧ q ∣ d * c i) :
    ∀ x ∈ v, x ≤ (Nat.factorial (N*Nat.factorial A))^((N+1)^N) := by
  obtain ⟨K,hK,hw⟩ := (moments_iff hv (by omega) c (fun i => (hc i).1)).mp hmo
  obtain ⟨a,L,hL,ha,hs⟩ := clear_small_ratios hv (by omega) hc hK hw hsmall
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact height_bound hv hn hprim hL.ne' ha (Nat.le_mul_of_pos_right _ (Nat.factorial_pos A)) hs i


section Computation

-- This arithmetic encoding adapts the denominator clearing and bounded
-- universal quantification from proofs/mo-13128.R1.H3.lean.
lemma prim_prod {α : Type*} [Primcodable α] {g : α → ℕ → ℕ} (hg : Primrec₂ g) :
    Primrec₂ (fun a n => ∏ j ∈ range n, g a j) := by
  have h : Primrec₂ (fun a n => Nat.rec (motive := fun _ => ℕ) 1 (fun k t => t * g a k) n) :=
    Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  apply h.of_eq
  intro a n
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih]

lemma prim_sum {α : Type*} [Primcodable α] {g : α → ℕ → ℕ} (hg : Primrec₂ g) :
    Primrec₂ (fun a n => ∑ j ∈ range n, g a j) := by
  have h : Primrec₂ (fun a n => Nat.rec (motive := fun _ => ℕ) 0 (fun k t => t + g a k) n) :=
    Primrec.nat_rec (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  apply h.of_eq
  intro a n
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih]

lemma prim_pow : Primrec₂ (fun n k : ℕ => n^k) :=
  (prim_prod (g:=fun (n : ℕ) (_ : ℕ) => n) Primrec.fst).of_eq (by simp)

lemma prim_factorial : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec 1 (fun k t => (k+1)*t) : ℕ → ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  apply h.of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.rec_add_one, ih, Nat.factorial_succ]

lemma forall_range_prim {β : Type*} [Primcodable β] {f : β → ℕ}
    {R : ℕ → β → Prop} (hf : Primrec f) (hR : PrimrecRel R) :
    PrimrecPred (fun b : β => ∀ x ∈ List.range (f b), R x b) :=
  (((PrimrecRel.forall_mem_list hR).comp
    (Primrec.list_range.comp Primrec.fst) Primrec.snd).primrecRel).comp hf Primrec.id

lemma getD_fin (v : List ℕ) (i : Fin v.length) :
    v.getD i.val 0 = v.get i := by simp [List.getD_eq_getElem?_getD]

lemma prim_valid : PrimrecRel (fun n v => Valid n v) := by
  have h1 : PrimrecRel (fun (j : ℕ) (iv : ℕ × List ℕ) => iv.2.getD j 0 < iv.2.getD iv.1 0) :=
    Primrec.nat_lt.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  have h2 : PrimrecRel (fun (i : ℕ) (v : List ℕ) =>
      ∀ j ∈ List.range i, v.getD j 0 < v.getD i 0) :=
    (forall_range_prim Primrec.fst h1).primrecRel
  have hm : PrimrecPred (fun v : List ℕ =>
      ∀ i ∈ List.range v.length, ∀ j ∈ List.range i, v.getD j 0 < v.getD i 0) :=
    forall_range_prim Primrec.list_length h2
  have h3 : PrimrecRel (fun (i : ℕ) (v : List ℕ) => v.getD i 0 % 2 = i % 2) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp Primrec.snd Primrec.fst) (Primrec.const 2))
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
  have hp : PrimrecPred (fun v : List ℕ =>
      ∀ i ∈ List.range v.length, v.getD i 0 % 2 = i % 2) :=
    forall_range_prim Primrec.list_length h3
  have h : PrimrecRel (fun (n : ℕ) (v : List ℕ) => v.length = n ∧ v.head? = some 0 ∧
      (∀ i ∈ List.range v.length, ∀ j ∈ List.range i, v.getD j 0 < v.getD i 0) ∧
      ∀ i ∈ List.range v.length, v.getD i 0 % 2 = i % 2) :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (PrimrecPred.and (Primrec.eq.comp (Primrec.list_head?.comp Primrec.snd)
        (Primrec.const (some 0))) ((hm.and hp).comp Primrec.snd))
  apply h.of_eq
  intro n v
  constructor
  · rintro ⟨hlen,hhead,hm',hp'⟩
    refine ⟨hlen,hhead,?_,?_⟩
    · intro i j hij
      have hh := hm' j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr hij)
      rwa [getD_fin v i, getD_fin v j] at hh
    · intro i
      have hh := hp' i.val (List.mem_range.mpr i.isLt)
      rwa [getD_fin v i] at hh
  · rintro ⟨hlen,hhead,hm',hp'⟩
    refine ⟨hlen,hhead,?_,?_⟩
    · intro i hi j hj
      have hi' := List.mem_range.mp hi
      have hj' := lt_trans (List.mem_range.mp hj) hi'
      rw [getD_fin v ⟨j,hj'⟩,getD_fin v ⟨i,hi'⟩]
      exact hm' (List.mem_range.mp hj)
    · intro i hi
      have hi' := List.mem_range.mp hi
      rw [getD_fin v ⟨i,hi'⟩]
      exact hp' ⟨i,hi'⟩

lemma natdiff_cast (a b : ℕ) : (((a - b)+(b - a) : ℕ) : ℚ) = |(a : ℚ) - b| := by
  rcases le_total a b with h | h
  · have h' : (a : ℚ) ≤ b := Nat.cast_le.mpr h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

lemma prim_weight_den :
    ∃ d : List ℕ → ℕ → ℕ, Primrec₂ d ∧ ∀ (v : List ℕ) (i : Fin v.length),
      (d v i.val : ℚ) = ∏ j ∈ univ.erase i, |(v.get i : ℚ) - v.get j| := by
  let D (a b : ℕ) := (a-b)+(b-a)
  let G (a : List ℕ × ℕ) (j : ℕ) :=
    if j = a.2 then 1 else D (a.1.getD a.2 0) (a.1.getD j 0)
  have hD : Primrec₂ D :=
    Primrec.nat_add.comp Primrec.nat_sub (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const 1)
      (hD.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst))
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  refine ⟨fun v i => ∏ j ∈ range v.length, G (v,i) j,
    (prim_prod hG).comp Primrec.id (Primrec.list_length.comp Primrec.fst), ?_⟩
  intro v i
  rw [Nat.cast_prod, prod_range, ← mul_prod_erase univ _ (mem_univ i)]
  have hi : G (v,i.val) i.val = 1 := if_pos rfl
  rw [hi, Nat.cast_one, one_mul]
  refine prod_congr rfl fun j hj => ?_
  unfold G D
  dsimp only
  rw [if_neg (show j.val ≠ i.val from fun h => ne_of_mem_erase hj (Fin.ext h)),
    getD_fin v i, getD_fin v j, natdiff_cast]

lemma prim_num_weight :
    ∃ W : List ℕ → ℕ → ℕ, Primrec₂ W ∧
      ∀ {n : ℕ} {v : List ℕ}, Valid n v → ∃ K : ℚ, 0 < K ∧
        ∀ i : Fin v.length, (W v i.val : ℚ) = K * weight v i := by
  obtain ⟨d,hd,he⟩ := prim_weight_den
  let G (a : List ℕ × ℕ) (j : ℕ) := if j = a.2 then 1 else d a.1 j
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const 1) (hd.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  refine ⟨fun v i => ∏ j ∈ range v.length, G (v,i) j,
    (prim_prod hG).comp Primrec.id (Primrec.list_length.comp Primrec.fst), ?_⟩
  intro n v hv
  have hp (i : Fin v.length) : 0 < (d v i.val : ℚ) := by
    rw [he]
    exact inv_pos.mp (weight_pos hv i)
  refine ⟨∏ i : Fin v.length, (d v i.val : ℚ), prod_pos (fun i _ => hp i), ?_⟩
  intro i
  have hmul : (d v i.val : ℚ) * weight v i = 1 := by
    rw [he]
    exact mul_inv_cancel₀ (inv_pos.mp (weight_pos hv i)).ne'
  rw [Nat.cast_prod, prod_range, ← prod_erase_mul univ _ (mem_univ i),
    ← prod_erase_mul univ (fun j : Fin v.length => (d v j.val : ℚ)) (mem_univ i),
    mul_assoc, hmul, mul_one]
  have hi : G (v,i.val) i.val = 1 := if_pos rfl
  rw [hi, Nat.cast_one, mul_one]
  exact prod_congr rfl fun j hj => by
    simp only [G, if_neg (show j.val ≠ i.val from fun h => ne_of_mem_erase hj (Fin.ext h))]

lemma prim_num_mass :
    ∃ A : List ℕ × ℕ → ℕ → ℕ, Primrec₂ A ∧
      ∀ {n : ℕ} {v : List ℕ}, Valid n v → ∃ K : ℚ, 0 < K ∧
        ∀ M r : ℕ, (A (v,M) r : ℚ) = K * mass v M r := by
  obtain ⟨W,hW,he⟩ := prim_num_weight
  let G (a : (List ℕ × ℕ) × ℕ) (i : ℕ) :=
    if a.1.1.getD i 0 % a.1.2 = a.2 then W a.1.1 i else 0
  have hG : Primrec₂ G :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.snd.comp Primrec.fst))
      (hW.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 0)
  refine ⟨fun vm r => ∑ i ∈ range vm.1.length, G (vm,r) i,
    (prim_sum hG).comp Primrec.id (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)), ?_⟩
  intro n v hv
  obtain ⟨K,hK,hw⟩ := he hv
  refine ⟨K,hK,?_⟩
  intro M r
  rw [Nat.cast_sum, sum_range, mass, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [G, getD_fin v i, Nat.cast_ite, Nat.cast_zero, hw, mul_ite, mul_zero]

theorem prim_good : PrimrecRel (fun (v : List ℕ) (p : ℕ × ℕ) =>
    Valid p.1 v ∧ OMA.S_mo_13128.Balanced v p.2) := by
  obtain ⟨A,hA,he⟩ := prim_num_mass
  have hrel : PrimrecRel (fun (r : ℕ) (vm : List ℕ × ℕ) => A vm r = A vm 0) :=
    Primrec.eq.comp (hA.comp Primrec.snd Primrec.fst)
      (hA.comp Primrec.snd (Primrec.const 0))
  have hsum : PrimrecPred (fun vm : List ℕ × ℕ =>
      ∀ r ∈ List.range vm.2, A vm r = A vm 0) := forall_range_prim Primrec.snd hrel
  have h : PrimrecRel (fun v : List ℕ => fun p : ℕ × ℕ =>
      Valid p.1 v ∧ 0 < p.2 ∧ ∀ r ∈ List.range p.2, A (v,p.2) r = A (v,p.2) 0) :=
    PrimrecPred.and (prim_valid.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
        (hsum.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))
  refine h.of_eq fun v p => ?_
  constructor
  · rintro ⟨hv,hm,hs⟩
    obtain ⟨K,hK,hA'⟩ := he hv
    refine ⟨hv,hm,fun r s => mul_left_cancel₀ hK.ne' ?_⟩
    rw [← hA', ← hA',hs _ (List.mem_range.mpr r.isLt),hs _ (List.mem_range.mpr s.isLt)]
  · rintro ⟨hv,hm,hs⟩
    obtain ⟨K,hK,hA'⟩ := he hv
    refine ⟨hv,hm,?_⟩
    intro r hr
    apply Nat.cast_inj (R:=ℚ) |>.mp
    rw [hA', hA']
    exact congrArg (K * ·) (hs ⟨r,List.mem_range.mp hr⟩ ⟨0,hm⟩)

lemma bounded_lists :
    ∃ L : ℕ → ℕ → List (List ℕ), Primrec₂ L ∧
      ∀ b n : ℕ, ∀ v, v ∈ L b n ↔ v.length = n ∧ ∀ a ∈ v, a ≤ b := by
  let step (b : ℕ) (p : ℕ × List (List ℕ)) :=
    (List.range (b+1)).flatMap fun a => p.2.map (List.cons a)
  let L (b : ℕ) (n : ℕ) : List (List ℕ) := Nat.rec [[]] (fun k l => step b (k,l)) n
  have hstep : Primrec₂ step := by
    have hmap : Primrec₂ (fun (p : ℕ × ℕ × List (List ℕ)) (a : ℕ) =>
        p.2.2.map (List.cons a)) :=
      Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) hmap
  refine ⟨L, Primrec.nat_rec (Primrec.const [[]]) hstep, ?_⟩
  intro b n v
  induction n generalizing v with
  | zero => cases v <;> simp [L]
  | succ n ih =>
    change v ∈ (List.range (b+1)).flatMap (fun a => (L b n).map (List.cons a)) ↔ _
    cases v with
    | nil => simp
    | cons a v =>
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons, Nat.lt_succ_iff]
      constructor
      · rintro ⟨x,hx,y,hy,rfl,rfl⟩
        obtain ⟨hy',hy''⟩ := (ih y).mp hy
        exact ⟨hy',hx,hy''⟩
      · rintro ⟨hv,ha,h⟩
        exact ⟨a,ha,v,(ih v).mpr ⟨hv,h⟩,rfl,rfl⟩

theorem prim_bounded :
    PrimrecRel (fun (p : ℕ × ℕ) (m : ℕ) => ∃ v : List ℕ, Valid p.1 v ∧
      OMA.S_mo_13128.Balanced v m ∧ ∀ a ∈ v, a ≤ p.2) := by
  obtain ⟨L,hL,he⟩ := bounded_lists
  have h : PrimrecRel (fun (p : ℕ × ℕ) (m : ℕ) => ∃ v ∈ L p.2 p.1, Valid p.1 v ∧
      OMA.S_mo_13128.Balanced v m) :=
    (PrimrecRel.exists_mem_list prim_good).comp
      (hL.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  refine h.of_eq fun p m => ?_
  constructor
  · rintro ⟨v,hv,hv',hb⟩
    exact ⟨v,hv',hb,((he _ _ _).mp hv).2⟩
  · rintro ⟨v,hv,hb,h⟩
    exact ⟨v,(he _ _ _).mpr ⟨hv.1,h⟩,hv,hb⟩

/-- Bounded exhaustive maximization, including the case of an empty set. -/
lemma prim_maximize {α : Type*} [Primcodable α] {R : α → ℕ → Prop} (hR : PrimrecRel R) :
    ∃ F : α → ℕ → ℕ, Primrec₂ F ∧ ∀ a n, (F a n = 0 ∨ R a (F a n)) ∧
      ∀ m : ℕ, m ≤ n → R a m → m ≤ F a n := by
  classical
  let G (a : α) (p : ℕ × ℕ) := if R a (p.1+1) then p.1+1 else p.2
  let F (a : α) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => G a (k,y)) n
  have hG : Primrec₂ G :=
    Primrec.ite (hR.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine ⟨F, Primrec.nat_rec (Primrec.const 0) hG, ?_⟩
  intro a n
  induction n with
  | zero => exact ⟨Or.inl rfl,fun _ hm _ => hm⟩
  | succ n ih =>
    have h : F a (n+1) = if R a (n+1) then n+1 else F a n := rfl
    rw [h]
    split_ifs with hr
    · exact ⟨Or.inr hr,fun _ hm _ => hm⟩
    · refine ⟨ih.1,?_⟩
      intro m hm hma
      apply ih.2 _ _ hma
      have : m ≠ n+1 := by rintro rfl; contradiction
      omega

/-- It suffices to bound the height of some spectrum for each feasible
positive modulus or any larger modulus. -/
theorem optimal_of_bound {B : ℕ → ℕ} (hB : Computable B)
    (h : ∀ n m : ℕ, 0 < n → 0 < m → m ≤ n → Feasible n m →
      ∃ k, m ≤ k ∧ k ≤ n ∧ ∃ v : List ℕ, Valid n v ∧
        OMA.S_mo_13128.Balanced v k ∧ ∀ a ∈ v, a ≤ B n) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, 0 < n →
      Feasible n (f n) ∧ ∀ m : ℕ, 0 < m → m ≤ n → Feasible n m → m ≤ f n := by
  obtain ⟨F,hF,hmax⟩ := prim_maximize prim_bounded
  refine ⟨fun n => F (n,B n) n,
    hF.to_comp.comp (Computable.id.pair hB) Computable.id, ?_⟩
  intro n hn
  have ha := hmax (n,B n) n
  have hopt (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hf : Feasible n m) :
      m ≤ F (n,B n) n := by
    obtain ⟨k,hk,hkn,hv⟩ := h n m hn hm hmn hf
    exact hk.trans (ha.2 _ hkn hv)
  refine ⟨?_, hopt⟩
  rcases ha.1 with he|⟨v,hv,hb,_⟩
  · have := hopt _ (by omega) (min_le_left n 2) (baseline hn)
    omega
  · exact ⟨v,hv,hb⟩
end Computation
end JacobiSpectrum

open JacobiSpectrum

theorem main : H1 → H2 → H3 → OMA.R_mo_13128_R1.H2 := by
  rintro ⟨So,hSo,ho⟩ ⟨Se,hSe,he⟩ ⟨L,hL,hl⟩
  let A (n : ℕ) := L (So n + Se n)
  have hA : Computable A := hL.comp (Primrec.nat_add.to_comp.comp hSo hSe)
  let B (n : ℕ) := n + 153 + (Nat.factorial (n*Nat.factorial (A n)))^((n+1)^n)
  have hB : Computable B :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 153))
      (prim_pow.to_comp.comp
        (prim_factorial.to_comp.comp
          (Primrec.nat_mul.to_comp.comp Computable.id (prim_factorial.to_comp.comp hA)))
        (prim_pow.to_comp.comp (Primrec.succ.to_comp) Computable.id))
  apply optimal_of_bound hB
  intro n m hn hm hmn hf
  by_cases h2 : m ≤ 2
  · obtain ⟨hv,hb⟩ := range_baseline hn
    refine ⟨min n 2, le_min hmn h2, min_le_left _ _, List.range n,hv,hb,?_⟩
    intro a ha
    have := List.mem_range.mp ha
    unfold B
    omega
  have h3 : 3 ≤ m := by omega
  have hle := twice_le hn h3 hf
  by_cases h8 : n = 8
  · subst n
    obtain ⟨hv,hb⟩ := eight_certificate
    refine ⟨4,eight_optimal m hf,by decide,[0,31,46,65,88,107,122,153],hv,hb,?_⟩
    intro a ha
    have ha' : a ≤ 153 := (show ∀ i ∈ [0,31,46,65,88,107,122,153], i ≤ 153 by decide) a ha
    unfold B
    omega
  obtain ⟨x,hx,hbx,hpx⟩ := primitive_witness (by omega) (by omega) hf
  obtain ⟨c,q,hc,hmo,hq⟩ := integer_masses hx hn h3 hbx
  let P := fun (v : List ℕ) (a : Fin v.length → ℕ) (Q : ℕ) =>
    Valid n v ∧ (∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ v.get i) ∧
    (∀ i, 0 < a i ∧ a i < Q) ∧
    (∀ t : ℕ, t + 1 < n → ∑ i, (-1 : ℤ)^i.val * (a i : ℤ) * (v.get i : ℤ)^t = 0) ∧
    (∀ r < m, ∑ i, (if v.get i % m = r then a i else 0) = Q)
  have hex : ∃ v a Q, P v a Q := ⟨x,c,q,hx,hpx,hc,hmo,hq⟩
  have hsm : ∃ v a Q, P v a Q ∧
      ∀ i, ∀ p : ℕ, p.Prime → p ∣ a i * (Q-a i) * Q → p ≤ So n + Se n := by
    rcases Nat.even_or_odd m with h | h
    · have hm4 : 4 ≤ m := by have := Nat.even_iff.mp h; omega
      obtain ⟨v,a,Q,hP,hb⟩ := he n m hm4 h hle h8
        (fun _ hpos hlo hhi => no_four_near_pow hf hpos hlo hhi)
        (fun _ hp hp' hd => even_prime_lower hn hf hp hp' hd) hex
      exact ⟨v,a,Q,hP,fun i p hp hd => le_trans (hb i p hp hd) (Nat.le_add_left _ _)⟩
    · obtain ⟨v,a,Q,hP,hb⟩ := ho n m h3 h (odd_strict hn h3 h hf) h8 hex
      exact ⟨v,a,Q,hP,fun i p hp hd => le_trans (hb i p hp hd) (Nat.le_add_right _ _)⟩
  obtain ⟨v,a,Q,⟨hv,hp,ha,hmom,hu⟩,hs⟩ := hsm
  have hb := of_integer_masses hv hn hm (fun i => (ha i).1) hmom hu
  refine ⟨m,le_rfl,hmn,v,hv,hb,?_⟩
  intro y hy
  have hy' := bound_from_ratios hv (by omega) hp ha hmom (A:=A n)
    (fun i => hl _ _ _ (ha i).1 (ha i).2 (hs i)) y hy
  exact hy'.trans (Nat.le_add_left _ _)

end OMA.R_mo_13128_R1_H2_R2
