import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1
import Mathlib

/-!
# The small-index tail in Artin's primitive root conjecture

Credit: @nixhound

For a prime index q, let K be the splitting field of X^q − a. A prime counted
by the order obstruction gives q distinct roots modulo p. Over the rationals,
the irreducible binomial and the cyclotomic polynomial supply coprime divisors
q and q−1 of the field degree. Thus a splitting density of 1/[K:ℚ] contributes
at most 1/(q(q−1)), whose tail past N is at most 1/N.

H1 bounds the logarithm of the root discriminant of these fields. H2 asks for
a uniform effective upper bound for complete splitting, of the type used in
Hooley's conditional proof (On Artin's conjecture, J. reine angew. Math. 225,
1967, 209–220). The count estimate is a hypothesis here. The given cutoff
allows the sum of its errors to be bounded by a constant times x/log³(x).
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1

open Polynomial Finset Filter Real Topology
open scoped Classical

/-- The logarithmic root discriminant grows at most logarithmically in the prime index. -/
def H1 : Prop := ∀ a : ℤ, 2 ≤ a.natAbs → ∃ A : ℝ, 0 < A ∧
    ∀ᶠ q : ℕ in atTop, q.Prime →
      let K := (X^q - C (a : ℚ)).SplittingField
      letI : NumberField K := NumberField.of_module_finite ℚ K
      Real.log ((NumberField.discr K).natAbs : ℝ) / (Module.finrank ℚ K : ℝ) ≤ A * Real.log (q : ℝ)

/-- Effective upper estimate for complete splitting, uniform in the index. -/
def H2 : Prop := ∀ a : ℤ, 2 ≤ a.natAbs → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, q.Prime → q ≤ x →
      let K := (X^q - C (a : ℚ)).SplittingField
      letI : NumberField K := NumberField.of_module_finite ℚ K
      let R := Real.log ((NumberField.discr K).natAbs : ℝ) / (Module.finrank ℚ K : ℝ)
      ((x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q)).card : ℝ) ≤
        x.primeCounting / (Module.finrank ℚ K : ℝ) + B * Real.sqrt x * Real.log x * (Real.log x + R)

lemma simplified_split_bound (h1 : H1) (h2 : H2) {a : ℤ} (ha : 2 ≤ a.natAbs)
    (hdeg : ∀ᶠ q : ℕ in atTop, q.Prime → q*(q-1) ≤ Module.finrank ℚ (X^q - C (a : ℚ)).SplittingField) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, N ≤ q → q.Prime → q ≤ x →
      ((x.primesLE.filter (fun p ↦ Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q)).card : ℝ) ≤
        (x.primeCounting : ℝ)*(1/((q:ℝ)*((q:ℝ)-1))) + C*Real.sqrt (x:ℝ)*(Real.log (x:ℝ))^2 := by
  obtain ⟨A,hA,hdisc⟩ := h1 a ha
  obtain ⟨B,hB,hcount⟩ := h2 a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hdisc.and hdeg)
  refine ⟨B*(1+A), by positivity, N, ?_⟩
  filter_upwards [hcount] with x hx
  intro q hqN hq hqx
  let K := (X^q - C (a : ℚ)).SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let R := Real.log ((NumberField.discr K).natAbs : ℝ) / (Module.finrank ℚ K : ℝ)
  have hR : R ≤ A*Real.log q := (hN q hqN).1 hq
  have hd : (q:ℝ)*((q:ℝ)-1) ≤ (Module.finrank ℚ K : ℝ) := by
    have H := (hN q hqN).2 hq
    have hp := hq.one_le
    exact_mod_cast (show q*(q-1) ≤ Module.finrank ℚ K from H)
  have hq1 : (1:ℝ)<q := by exact_mod_cast hq.one_lt
  have hlo : (0:ℝ)<(q:ℝ)*((q:ℝ)-1) := by positivity
  have hmain := div_le_div_of_nonneg_left (Nat.cast_nonneg x.primeCounting : (0:ℝ) ≤ x.primeCounting) hlo hd
  have hlog : Real.log (q : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hqx)
  have hlx : 0 ≤ Real.log (x : ℝ) := (Real.log_nonneg hq1.le).trans hlog
  have hfac : 0 ≤ B * Real.sqrt x * Real.log x := by positivity
  have herr := mul_le_mul_of_nonneg_left (add_le_add_right (hR.trans (mul_le_mul_of_nonneg_left hlog hA.le)) (Real.log x)) hfac
  apply (hx q hq hqx).trans
  rw [mul_one_div]
  apply add_le_add hmain
  calc B * Real.sqrt x * Real.log x * (Real.log x + R)
      ≤ B * Real.sqrt x * Real.log x * (Real.log x + A*Real.log x) := by simpa [add_comm] using herr
    _ = B*(1+A)*Real.sqrt x * (Real.log (x:ℝ))^2 := by ring


lemma root_count {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hqdiv : q ∣ p-1)
    (a : ZMod p) (hpow : a ^ ((p-1)/q) = 1) :
    Nat.card {z : ZMod p // z^q = a} = q := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^q-C a
  let G : (ZMod p)[X] := X^p-X
  have hd : F ∣ X^(p-1)-1 := by
    have h := sub_dvd_pow_sub_pow (X ^ q : (ZMod p)[X]) (C a) ((p-1)/q)
    rwa [← pow_mul, Nat.mul_div_cancel' hqdiv, ← map_pow, hpow, map_one] at h
  have hdg : F ∣ G := by
    have h := dvd_mul_of_dvd_left hd (X : (ZMod p)[X])
    simpa [G, sub_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le] using h
  have hg : G ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
  have hsplit : F.Splits := (GaloisField.splits_zmod_X_pow_sub_X p).of_dvd hg hdg
  have hroots : G.roots = Finset.univ.val := by
    simpa [G, ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hn : F.roots.Nodup := by
    have hle := roots.le_of_dvd hg hdg
    rw [hroots] at hle
    exact Multiset.nodup_of_le hle Finset.univ.nodup
  have hc : F.roots.card = q := by
    rw [← hsplit.natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C
  have he : F.roots.toFinset = Finset.univ.filter (fun z : ZMod p => z^q=a) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset, F]
    exact Polynomial.mem_nthRoots hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← he, Multiset.toFinset_card_of_nodup hn, hc]

lemma kummer_degree_dvd {q : ℕ} (hq : q.Prime) {a : ℚ} (ha : a ≠ 0)
    (hirr : Irreducible (X^q - C a)) :
    q*(q-1) ∣ Module.finrank ℚ (X^q - C a).SplittingField := by
  let E := (X^q - C a).SplittingField
  have hs : ((X^q - C a).map (algebraMap ℚ E)).Splits := SplittingField.splits _
  have hd : q ∣ Module.finrank ℚ E := by
    simpa only [natDegree_X_pow_sub_C] using hirr.natDegree_dvd_finrank hs
  have hunit := splits_X_pow_sub_one_of_X_pow_sub_C _ q ha hs
  have hne : (X^q-1 : ℚ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hq.pos (1 : ℚ)
  have hc : ((cyclotomic q ℚ).map (algebraMap ℚ E)).Splits :=
    hunit.of_dvd (Polynomial.map_ne_zero hne) (Polynomial.map_dvd _ (cyclotomic.dvd_X_pow_sub_one q ℚ))
  have he : q-1 ∣ Module.finrank ℚ E := by
    simpa only [natDegree_cyclotomic, Nat.totient_prime hq] using
      (cyclotomic.irreducible_rat hq.pos).natDegree_dvd_finrank hc
  exact ((Nat.coprime_self_sub_right (show 1 ≤ q from hq.pos)).mpr (Nat.coprime_one_right q)).mul_dvd_of_dvd_of_dvd hd he

theorem kummer_degree_lower {q : ℕ} (hq : q.Prime) {a : ℚ} (ha : a ≠ 0)
    (hirr : Irreducible (X^q - C a)) :
    q*(q-1) ≤ Module.finrank ℚ (X^q - C a).SplittingField :=
  Nat.le_of_dvd Module.finrank_pos (kummer_degree_dvd hq ha hirr)

theorem artin_kummer_degree_lower {a : ℤ} (ha : 2 ≤ a.natAbs)
    (hnp : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n^m) {q : ℕ} (hq : q.Prime) :
    q*(q-1) ≤ Module.finrank ℚ (X^q - C (a : ℚ)).SplittingField := by
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  apply kummer_degree_lower hq (by exact_mod_cast hne)
  apply X_pow_sub_C_irreducible_of_prime hq
  intro b hb
  exact hnp b.num q hq.ne_one (by simpa only [Rat.num_pow, Rat.num_intCast] using congrArg Rat.num hb.symm)

lemma reciprocal_tail_nat (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hS : ∀ q ∈ S, N < q) :
    ∑ q ∈ S, 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / (N : ℝ) := by
  induction S using Finset.induction_on_min generalizing N with
  | empty => simp [Nat.cast_nonneg]
  | insert q S hmin ih =>
    have hq : N < q := hS q (by simp)
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hle : (N : ℝ) + 1 ≤ q := by exact_mod_cast hq
    have hprev : 0 < (q : ℝ) - 1 := by linarith
    have hqpos : (0 : ℝ) < q := by linarith
    have hnmem : q ∉ S := fun h => (hmin q h).false
    rw [Finset.sum_insert hnmem]
    calc
      _ ≤ 1 / ((q : ℝ) * (q - 1)) + 1 / (q : ℝ) :=
        add_le_add_right (ih (hN.trans hq) hmin) _
      _ = 1 / ((q : ℝ) - 1) := by field_simp; ring
      _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hpos (by linarith)

lemma accumulated_error (C ε : ℝ) (hε : 0 < ε)
    (hlower : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) * (Real.log 2 / 2) ≤ (x.primeCounting : ℝ) * Real.log x) :
    ∀ᶠ x : ℕ in atTop,
      Real.sqrt (x : ℝ) / Real.log (x : ℝ) ^ 5 *
        (C * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ^ 2) < ε * (x.primeCounting : ℝ) := by
  let c := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => C / Real.log (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog)
  filter_upwards [hlower, eventually_gt_atTop 1,
    hlim.eventually_lt_const (mul_pos hε hc)] with x hπ hx ht
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hb : C < ε * c * Real.log (x : ℝ) ^ 2 := (div_lt_iff₀ (pow_pos hl 2)).mp ht
  calc
    _ = C * x / Real.log (x : ℝ) ^ 3 := by
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg x)]; ring
    _ < ε * (x.primeCounting : ℝ) := by
      apply (div_lt_iff₀ (pow_pos hl 3)).2
      calc
        _ < (ε * c * Real.log (x : ℝ) ^ 2) * x := mul_lt_mul_of_pos_right hb (by positivity)
        _ = ε * ((x : ℝ) * c) * Real.log x ^ 2 := by ring
        _ ≤ ε * ((x.primeCounting : ℝ) * Real.log x) * Real.log x ^ 2 := by gcongr
        _ = _ := by ring

lemma card_le_cutoff (S : Finset ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hS : ∀ q ∈ S, 0 < q ∧ (q : ℝ) ≤ y) : (S.card : ℝ) ≤ y := by
  have hs : S ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro q hq
    have h := hS q hq
    exact Finset.mem_Icc.mpr ⟨h.1, Nat.le_floor h.2⟩
  calc
    (S.card : ℝ) ≤ ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ = (⌊y⌋₊ : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

lemma sum_chebotarev (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    {B E y : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hy : 0 ≤ y)
    (hS : ∀ q ∈ S, N < q ∧ (q : ℝ) ≤ y)
    (A : ℕ → ℝ) (hA : ∀ q ∈ S, A q ≤ B / ((q : ℝ) * ((q : ℝ) - 1)) + E) :
    ∑ q ∈ S, A q ≤ B / (N : ℝ) + y * E := by
  have hs := reciprocal_tail_nat S hN (fun q hq => (hS q hq).1)
  have hc := card_le_cutoff S hy (fun q hq => ⟨hN.trans (hS q hq).1, (hS q hq).2⟩)
  calc
    _ ≤ ∑ q ∈ S, (B / ((q : ℝ) * ((q : ℝ) - 1)) + E) := Finset.sum_le_sum hA
    _ = B * (∑ q ∈ S, 1 / ((q : ℝ) * ((q : ℝ) - 1))) + S.card * E := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ B * (1 / (N : ℝ)) + y * E := by gcongr
    _ = _ := by ring

lemma tail_from_counts (a : ℤ) (M : ℕ) {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, q.Prime → M < q → q ≤ x →
      (((x.primesLE.filter (fun p => Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q)).card : ℕ) : ℝ) ≤
        x.primeCounting / ((q : ℝ) * (q-1)) + C * Real.sqrt x * (Real.log x)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ x : ℕ in atTop,
      (((x.primesLE.filter (fun p : ℕ =>
        Real.sqrt (x : ℝ) < (p : ℝ) ∧ (a : ZMod p) ≠ 0 ∧
          ∃ q : Nat.Primes, q ∉ P ∧
            (q.val : ℝ) ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ∧
            q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)).card : ℕ) : ℝ) /
      (x.primeCounting : ℝ) < ε := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  let N := max (M+1) K
  have hN : 0 < N := by dsimp [N]; omega
  have hsmall : 1 / (N : ℝ) ≤ ε / 2 := by
    have hl : (K : ℝ) ≤ N := by exact_mod_cast (le_max_right (M+1) K)
    have hb := (div_lt_iff₀ hε).mp (hK.trans_le hl)
    apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
    linarith
  refine eventually_atTop.2 ⟨(Finset.Iic N).subtype Nat.Prime, fun P hP => ?_⟩
  filter_upwards [hc, eventually_gt_atTop 1,
    accumulated_error C (ε/2) (by positivity)
      OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1.prime_counting_lower]
    with x hcounts hx herror
  let y := Real.sqrt (x : ℝ) / (Real.log (x : ℝ))^5
  let E := C * Real.sqrt x * (Real.log x)^2
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  change y * E < (ε / 2) * (x.primeCounting : ℝ) at herror
  have hpi : 0 < (x.primeCounting : ℝ) := by
    by_contra! hh
    exact (mul_nonneg hy hE).not_gt (herror.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
  let S := (⌊y⌋₊.primesLE).filter (fun q => N < q ∧ q ≤ x)
  let A (q : ℕ) := x.primesLE.filter (fun p => Nat.card {z : ZMod p // z^q = (a : ZMod p)} = q)
  rw [div_lt_iff₀ hpi]
  calc
    _ ≤ ((S.biUnion A).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpx, _, _, q, hqP, hqy, hd, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxp, hprime⟩ := Nat.mem_primesLE.mp hpx
      have hn : N < q.val := by
        by_contra! hn
        exact hqP (hP (Finset.mem_subtype.mpr (Finset.mem_Iic.mpr hn)))
      have hqx : q.val ≤ x := (Nat.le_of_dvd (by have := hprime.two_le; omega) hd).trans (by omega)
      apply Finset.mem_biUnion.mpr
      refine ⟨q.val, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hqy, q.property⟩, hn, hqx⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hpx, root_count hprime q.property.pos hd _ he⟩
    _ ≤ (∑ q ∈ S, ((A q).card : ℝ)) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := A))
    _ ≤ x.primeCounting / (N : ℝ) + y * E := by
      apply sum_chebotarev S hN (Nat.cast_nonneg _) hE hy
      · intro q hq
        obtain ⟨hm, hn, _⟩ := Finset.mem_filter.mp hq
        exact ⟨hn, (Nat.cast_le.mpr (Nat.mem_primesLE.mp hm).1).trans (Nat.floor_le hy)⟩
      · intro q hq
        obtain ⟨hm, hn, hqx⟩ := Finset.mem_filter.mp hq
        exact hcounts q (Nat.mem_primesLE.mp hm).2 (by dsimp [N] at hn; omega) hqx
    _ < ε * (x.primeCounting : ℝ) := by
      have hmain := mul_le_mul_of_nonneg_left hsmall hpi.le
      rw [mul_one_div] at hmain
      linarith

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1.H3 := by
  intro hdisc hcount a a₀ b _ habs hnp _ _ ε hε
  obtain ⟨C, hC, M, hc⟩ := simplified_split_bound hdisc hcount habs
    (Eventually.of_forall fun _ hq => artin_kummer_degree_lower habs hnp hq)
  apply tail_from_counts a M hC _ ε hε
  filter_upwards [hc] with x hx
  intro q hq hM hqx
  simpa only [mul_one_div] using hx q hM.le hq hqx

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1_H3_R1
