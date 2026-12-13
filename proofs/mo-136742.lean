import OMAStatements.S_mo_136742

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

open Finset

namespace OMA.S_mo_136742

-- adapted from `Covered` in proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.lean
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- adapted from `cover_mono` in proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.lean
private theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

private def coprimeUpTo (M A : ℕ) : Finset ℕ :=
  (Icc 1 A).filter (Nat.Coprime M)

/-- Four independently chosen terms cover the multiples of a common difference,
and a disjoint initial segment supplies all residue classes. -/
private theorem arithmetic_progression_seed (M : ℕ) (hM : 2 ≤ M) :
    ∃ A L U : ℕ, M < A ∧ 0 < L ∧ 2 * L ≤ U ∧ L + 2 * A ≤ U ∧
      Covered (coprimeUpTo M A) L U := by
  let D := 4 * M
  let reserve (i : ℕ) := 1 + D * i
  let R := ∑ i ∈ range D, reserve i
  let H := 1 + D * D
  let C := 4 * H + 6 * M
  let A₀ := H + 3 * M
  let B := C + R + A₀ + 1
  let A := A₀ + D * B
  let L := C + R
  let U := C + 4 * (D * B)
  have hD : 0 < D := by dsimp [D]; omega
  have hB : B ≤ D * B := by simpa using Nat.mul_le_mul_right B (show 1 ≤ D by omega)
  have hH : 0 < H := by dsimp [H]; omega
  have hA₀ : D * D < A₀ := by dsimp [A₀, H]; omega
  refine ⟨A, L, U, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [A, A₀]; omega
  · dsimp [L, C]; omega
  · dsimp [L, U] at *
    omega
  · dsimp [L, U, A] at *
    omega
  · intro x hxL hxU
    let r := (x - C) % D
    let S := ∑ i ∈ range r, reserve i
    have hr : r < D := Nat.mod_lt _ hD
    have hSR : S ≤ R :=
      sum_le_sum_of_subset (range_mono hr.le)
    have hSmod : S % D = r := by
      have hs : S = r + D * ∑ i ∈ range r, i := by
        simp [S, reserve, sum_add_distrib, mul_sum]
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hSC : S ≤ x - C := by dsimp [L] at hxL; omega
    have heq : (x - C) ≡ S [MOD D] := by
      change r = S % D
      exact hSmod.symm
    have hzero : (x - C - S) % D = 0 := by
      simpa [Nat.ModEq] using heq.sub hSC (le_refl S) (Nat.ModEq.refl S)
    let q := (x - C - S) / D
    have hqval : D * q = x - C - S := by
      simpa only [q, hzero, zero_add] using Nat.mod_add_div (x - C - S) D
    have hq : q ≤ 4 * B := by
      apply Nat.div_le_of_le_mul
      rw [show D * (4 * B) = 4 * (D * B) by ring]
      dsimp [U] at hxU
      omega
    let f (j : ℕ) := min (q - j * B) B
    have hf : ∑ j ∈ range 4, f j = q := by
      norm_num [sum_range_succ, f]
      omega
    let term (j : ℕ) := H + M * j + D * f j
    have hterm (j : ℕ) : term j = H + M * (j + 4 * f j) := by
      dsimp [term, D]
      ring
    let T := (range 4).image term
    let V := (range r).image reserve
    have hVsmall {v : ℕ} (hv : v ∈ V) : v < H := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hilt := (mem_range.mp hi).trans hr
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hilt hD) 1
    have hdisj : Disjoint V T := by
      rw [Finset.disjoint_left]
      intro v hv ht
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      have hh := hVsmall hv
      dsimp [term] at hh
      omega
    have hcop (k : ℕ) : M.Coprime (1 + M * k) := by simp
    refine ⟨V ∪ T, ?_, ?_⟩
    · intro v hv
      apply mem_filter.mpr
      rcases mem_union.mp hv with hv | ht
      · refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          dsimp [reserve]
          omega
        · have hh := hVsmall hv
          dsimp [A, A₀]
          omega
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          rw [show reserve i = 1 + M * (4 * i) by dsimp [reserve, D]; ring]
          exact hcop _
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
        have hj' : j ≤ 3 := by have := mem_range.mp hj; omega
        refine ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp [term]
          omega
        · have hmj := Nat.mul_le_mul_left M hj'
          have hDf : D * f j ≤ D * B :=
            Nat.mul_le_mul_left D (min_le_right _ _)
          dsimp [term, A, A₀]
          omega
        · rw [hterm, show H + M * (j + 4 * f j) =
              1 + M * (4 * D + j + 4 * f j) by dsimp [H, D]; ring]
          exact hcop _
    · have hVsum : ∑ d ∈ V, d = S := by
        apply sum_image
        intro i _ j _ hij
        change 1 + D * i = 1 + D * j at hij
        exact Nat.mul_left_cancel hD (by omega)
      have hTsum : ∑ d ∈ T, d = C + D * q := by
        rw [sum_image]
        · simp only [term, sum_add_distrib, ← mul_sum, hf, sum_const, card_range, nsmul_eq_mul]
          norm_num [sum_range_succ, C]
          ring
        · intro i hi j hj hij
          change term i = term j at hij
          rw [hterm, hterm] at hij
          have harg : i + 4 * f i = j + 4 * f j :=
            Nat.mul_left_cancel (by omega : 0 < M) (by omega)
          have hi' := mem_range.mp hi
          have hj' := mem_range.mp hj
          omega
      rw [sum_union hdisj, hVsum, hTsum, hqval]
      omega

/-- A product of the progression terms has the same interval among its proper divisors. -/
private theorem divisor_seed (M : ℕ) (hM : 2 ≤ M) :
    ∃ n A L U : ℕ, M < A ∧ U < n ∧ Nat.Coprime M n ∧
      (∀ p : ℕ, p.Prime → p ∣ n → p ≤ A) ∧
      0 < L ∧ 2 * L ≤ U ∧ L + 2 * A ≤ U ∧ Covered n.properDivisors L U := by
  obtain ⟨A, L, U, hMA, hL, hLU, hwidth, hcover⟩ := arithmetic_progression_seed M hM
  let S := coprimeUpTo M A
  let P := ∏ d ∈ S, d
  let n := P ^ (U + 1)
  have hmem {d : ℕ} (hd : d ∈ S) : (1 ≤ d ∧ d ≤ A) ∧ M.Coprime d := by
    simpa only [S, coprimeUpTo, mem_filter, mem_Icc] using hd
  have hsmall : M + 1 ∈ S := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  have hP : 2 ≤ P := by
    have := Finset.single_le_prod' (f := id) (fun d hd => (hmem hd).1.1) hsmall
    change M + 1 ≤ P at this
    omega
  have hn : U < n := by
    exact (Nat.lt_succ_self U).trans
      ((Nat.lt_pow_self (n := U + 1) (a := 2) (by decide)).trans_le (Nat.pow_le_pow_left hP _))
  refine ⟨n, A, L, U, hMA, hn, ?_, ?_, hL, hLU, hwidth, ?_⟩
  · exact (Nat.coprime_prod_right_iff.mpr (fun d hd => (hmem hd).2)).pow_right _
  · intro q hq hqd
    have hqP := hq.dvd_of_dvd_pow hqd
    obtain ⟨d, hd, hqd⟩ := ((Nat.prime_iff.mp hq).dvd_finsetProd_iff id).mp hqP
    have hdpos : 0 < d := (hmem hd).1.1
    exact (Nat.le_of_dvd hdpos hqd).trans (hmem hd).1.2
  · apply cover_mono (D := S) _ hcover
    intro d hd
    exact Nat.mem_properDivisors.mpr
      ⟨(Finset.dvd_prod_of_mem id hd).trans (dvd_pow_self P (by omega)),
        lt_of_le_of_lt (hmem hd).1.2 (by omega)⟩

/-- A fresh prime extends the interval by allowing an independent scaled sum. -/
private theorem cover_mul_prime {n p L U : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (hw : L + p ≤ U + 1) (hLU : L ≤ U)
    (h : Covered n.properDivisors L U) :
    Covered (p * n).properDivisors ((p + 1) * L) ((p + 1) * U) := by
  intro x hlx hxu
  let w := U - L
  let v := x - (p + 1) * L
  have hUw : L + w = U := by dsimp [w]; omega
  have hv : v ≤ (p + 1) * w := by
    have he : (p + 1) * U = (p + 1) * L + (p + 1) * w := by
      rw [← hUw, mul_add]
    dsimp [v]
    omega
  let a := min w (v / p)
  let b := v - p * a
  have ha : a ≤ w := min_le_left _ _
  have hva : p * a ≤ v := by
    exact (Nat.mul_le_mul_left p (min_le_right w (v / p))).trans (Nat.mul_div_le v p)
  have hb : b ≤ w := by
    by_cases hq : v / p ≤ w
    · have hr := Nat.mod_lt v hp.pos
      have he := Nat.mod_add_div v p
      simp only [b, a, min_eq_right hq]
      dsimp [w] at *
      omega
    · simp only [b, a, min_eq_left (le_of_not_ge hq)]
      rw [add_mul, one_mul] at hv
      omega
  obtain ⟨s, hs, hss⟩ := h (L + b) (Nat.le_add_right _ _)
    (hUw ▸ Nat.add_le_add_left hb L)
  obtain ⟨t, ht, htt⟩ := h (L + a) (Nat.le_add_right _ _)
    (hUw ▸ Nat.add_le_add_left ha L)
  have hinj : Function.Injective (fun d : ℕ => p * d) :=
    mul_right_injective₀ hp.ne_zero
  have hdisj : Disjoint s (t.image (fun d => p * d)) := by
    rw [Finset.disjoint_left]
    intro d hds hdt
    obtain ⟨e, _, rfl⟩ := mem_image.mp hdt
    exact hpn ((dvd_mul_right p e).trans (Nat.mem_properDivisors.mp (hs hds)).1)
  refine ⟨s ∪ t.image (fun d => p * d), ?_, ?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (hs hd)
      exact Nat.mem_properDivisors.mpr
        ⟨hdiv.trans (dvd_mul_left n p), hlt.trans_le (by
          simpa using Nat.mul_le_mul_right n hp.one_lt.le)⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht he)
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left p hdiv, Nat.mul_lt_mul_of_pos_left hlt hp.pos⟩
  · rw [sum_union hdisj, sum_image hinj.injOn, ← mul_sum, hss, htt]
    have hsplit : b + p * a = v := by dsimp [b]; omega
    have hx : (p + 1) * L + v = x := by dsimp [v]; omega
    calc
      L + b + p * (L + a) = (p + 1) * L + (b + p * a) := by ring
      _ = x := by rw [hsplit, hx]

private def tailPrimes (A t : ℕ) : Finset ℕ :=
  (range t).filter (fun p => A < p ∧ p.Prime)

private theorem prime_products_unbounded (A n U : ℕ) (hU : 0 < U) :
    ∃ t, n * (∏ p ∈ tailPrimes A t, p) ≤ U * (∏ p ∈ tailPrimes A t, (p + 1)) := by
  classical
  by_contra! hbound
  let f (p : ℕ) : ℝ := 1 / (p : ℝ)
  have hf (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hprod (s : Finset ℕ) : 1 + ∑ p ∈ s, f p ≤ ∏ p ∈ s, (1 + f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [sum_insert hp, prod_insert hp]
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + f p by linarith [hf p])
      nlinarith [mul_nonneg (hf p) (Finset.sum_nonneg fun q (_ : q ∈ s) => hf q)]
  have htail (t : ℕ) : ∑ p ∈ tailPrimes A t, f p ≤ (n : ℝ) / U := by
    let s := tailPrimes A t
    let P : ℝ := ∏ p ∈ s, (p : ℝ)
    let Q : ℝ := ∏ p ∈ s, ((p : ℝ) + 1)
    have hp {p : ℕ} (hm : p ∈ s) : (0 : ℝ) < p := by
      exact_mod_cast (mem_filter.mp hm).2.2.pos
    have hP : 0 < P := Finset.prod_pos fun _ hm => hp hm
    have hcast : (U : ℝ) * Q < (n : ℝ) * P := by
      have hh : ((U * ∏ p ∈ s, (p + 1) : ℕ) : ℝ) < (↑(n * ∏ p ∈ s, p) : ℝ) :=
        Nat.cast_lt.mpr (hbound t)
      simpa only [P, Q, Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hh
    have hU' : (0 : ℝ) < U := by exact_mod_cast hU
    have hQP : Q / P ≤ (n : ℝ) / U := by
      apply (div_le_div_iff₀ hP hU').mpr
      simpa [mul_comm] using hcast.le
    have he : ∏ p ∈ s, (1 + f p) = Q / P := by
      dsimp [P, Q]
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hm
      dsimp [f]
      field_simp [(hp hm).ne']
    have hh := (hprod s).trans (he.le.trans hQP)
    change ∑ p ∈ s, f p ≤ (n : ℝ) / U
    linarith
  let g := Set.indicator {p : ℕ | p.Prime} f
  apply not_summable_one_div_on_primes
  change Summable g
  apply summable_of_sum_range_le (c := (∑ p ∈ range (A + 1), g p) + (n : ℝ) / U)
  · exact fun p => Set.indicator_nonneg (fun p _ => hf p) p
  · intro t
    rw [← sum_filter_add_sum_filter_not (range t) (p := fun p => p ≤ A) g]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg
        (fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega))
        (fun p _ _ => Set.indicator_nonneg (fun p _ => hf p) p)
    · have he : (∑ p ∈ (range t).filter (fun p => ¬ p ≤ A), g p) =
          ∑ p ∈ tailPrimes A t, f p := by
        unfold tailPrimes
        simp only [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hpa : p ≤ A <;> by_cases hprime : p.Prime <;>
          simp [g, hpa, hprime, show A < p ↔ ¬ p ≤ A by omega]
      rw [he]
      exact htail t

private theorem exists_coprime_pseudoperfect (M : ℕ) (hM : 2 ≤ M) :
    ∃ n, Nat.Coprime M n ∧ n.Pseudoperfect := by
  obtain ⟨n, A, L, U, hMA, hn, hMn, hnp, hL, hLU, hwidth, hc⟩ := divisor_seed M hM
  let P (t : ℕ) := ∏ p ∈ tailPrimes A t, p
  let Q (t : ℕ) := ∏ p ∈ tailPrimes A t, (p + 1)
  by_contra! hnone
  have hmem {p t : ℕ} (hp : p ∈ tailPrimes A t) : p < t ∧ A < p ∧ p.Prime := by
    simpa only [tailPrimes, mem_filter, mem_range] using hp
  have hcop (t : ℕ) : M.Coprime (n * P t) := by
    apply hMn.mul_right (Nat.coprime_prod_right_iff.mpr _)
    intro p hp
    have hpp := (hmem hp).2.2
    exact (hpp.coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (hMA.trans (hmem hp).2.1)) (Nat.le_of_dvd (by omega) h))).symm
  have hQ (t : ℕ) : 1 ≤ Q t := Finset.one_le_prod' (fun p _ => Nat.succ_pos p)
  have hgap (t : ℕ) : t ≤ 2 * A * Q t := by
    by_cases ht : t ≤ 2 * A
    · exact ht.trans (by simpa using Nat.mul_le_mul_left (2 * A) (hQ t))
    · obtain ⟨p, hp, hlow, hhigh⟩ := Nat.bertrand ((t - 1) / 2) (by omega)
      have hpt : p ∈ tailPrimes A t :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hp⟩
      have hpQ : p + 1 ≤ Q t :=
        Finset.single_le_prod' (fun p _ => Nat.succ_pos p) hpt
      calc
        t ≤ 2 * (p + 1) := by omega
        _ ≤ 2 * A * Q t := by
          exact Nat.mul_le_mul (by omega) hpQ
  have hrec (t : ℕ) :
      Covered (n * P t).properDivisors (L * Q t) (U * Q t) ∧ U * Q t < n * P t := by
    induction t with
    | zero => simpa [P, Q, tailPrimes] using And.intro hc hn
    | succ t ih =>
      have hstep : tailPrimes A (t + 1) =
          if A < t ∧ t.Prime then insert t (tailPrimes A t) else tailPrimes A t := by
        unfold tailPrimes
        rw [range_add_one, filter_insert]
      by_cases ht : A < t ∧ t.Prime
      · rw [if_pos ht] at hstep
        obtain ⟨hAt, hp⟩ := ht
        have hnot : t ∉ tailPrimes A t := fun hm => (Nat.lt_irrefl _) (hmem hm).1
        have hPs : n * P (t + 1) = t * (n * P t) := by
          unfold P
          rw [hstep, prod_insert hnot]
          ac_rfl
        have hQs : Q (t + 1) = (t + 1) * Q t := by
          unfold Q
          rw [hstep, prod_insert hnot]
        have hfresh : ¬ t ∣ n * P t := by
          intro hd
          rcases hp.dvd_mul.mp hd with hd | hd
          · exact (not_le_of_gt hAt) (hnp t hp hd)
          · obtain ⟨p, hpt, hpd⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
            exact hnot ((Nat.prime_dvd_prime_iff_eq hp (hmem hpt).2.2).mp hpd ▸ hpt)
        have hW := Nat.mul_le_mul_right (Q t) hwidth
        rw [add_mul] at hW
        have hnew := cover_mul_prime hp hfresh
          (L := L * Q t) (U := U * Q t) (by have := hgap t; omega)
          (Nat.mul_le_mul_right (Q t) (by omega)) ih.1
        have hcov : Covered (n * P (t + 1)).properDivisors (L * Q (t + 1)) (U * Q (t + 1)) := by
          rw [hPs, hQs, mul_left_comm L, mul_left_comm U]
          exact hnew
        refine ⟨hcov, ?_⟩
        by_contra! hh
        apply hnone _ (hcop _)
        have hpos : 0 < U * Q t := Nat.mul_pos (by omega) (by have := hQ t; omega)
        refine ⟨by rw [hPs]; exact Nat.mul_pos hp.pos (hpos.trans ih.2), hcov _ ?_ hh⟩
        have hdouble : 2 * (L * Q t) ≤ U * Q t := by
          simpa [mul_assoc] using Nat.mul_le_mul_right (Q t) hLU
        rw [hPs, hQs, mul_left_comm L]
        calc
          (t + 1) * (L * Q t) ≤ (2 * t) * (L * Q t) :=
            Nat.mul_le_mul_right _ (by have := hp.pos; omega)
          _ = t * (2 * (L * Q t)) := by ring
          _ ≤ t * (n * P t) := Nat.mul_le_mul_left _ (hdouble.trans ih.2.le)
      · rw [if_neg ht] at hstep
        have hPs : P (t + 1) = P t := by unfold P; rw [hstep]
        have hQs : Q (t + 1) = Q t := by unfold Q; rw [hstep]
        simpa only [hPs, hQs] using ih
  obtain ⟨t, ht⟩ := prime_products_unbounded A n U (by omega)
  exact (not_le_of_gt (hrec t).2) ht

private theorem exists_primitive_dvd {n : ℕ} (h : n.Pseudoperfect) :
    ∃ d, d ∣ n ∧ IsPrimitivePseudoperfect d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hproper : ∃ d ∈ n.properDivisors, d.Pseudoperfect
    · obtain ⟨d, hd, hdp⟩ := hproper
      have hd' := Nat.mem_properDivisors.mp hd
      obtain ⟨e, hed, hep⟩ := ih d hd'.2 hdp
      exact ⟨e, hed.trans hd'.1, hep⟩
    · exact ⟨n, dvd_rfl, h, fun d hd hdp => hproper ⟨d, hd, hdp⟩⟩

private theorem primitive_unbounded (N : ℕ) :
    ∃ n, N < n ∧ Odd n ∧ IsPrimitivePseudoperfect n := by
  let M := (N + 2).factorial
  have hM : 2 ≤ M := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by omega))
  obtain ⟨n, hnM, hn⟩ := exists_coprime_pseudoperfect M hM
  obtain ⟨d, hdn, hd⟩ := exists_primitive_dvd hn
  have hdM : M.Coprime d := hnM.coprime_dvd_right hdn
  have hno {p : ℕ} (hp : p.Prime) (hpN : p ≤ N + 2) : ¬ p ∣ d := by
    exact hp.coprime_iff_not_dvd.mp
      (hdM.coprime_dvd_left (Nat.dvd_factorial hp.pos hpN))
  refine ⟨d, ?_, ?_, hd⟩
  · by_contra! hdN
    have hd1 : d ≠ 1 := by
      intro he
      have h := hd.1
      rw [he] at h
      exact (by decide : ¬ Nat.Pseudoperfect 1) h
    have hp := Nat.minFac_prime hd1
    exact hno hp ((Nat.minFac_le hd.1.1).trans (by omega)) (Nat.minFac_dvd _)
  · exact Nat.not_even_iff_odd.mp (fun he => hno Nat.prime_two (by omega) (even_iff_two_dvd.mp he))

end OMA.S_mo_136742

theorem OMA.solution : type_of% @OMA.S_mo_136742.main := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, ho, hp⟩ := OMA.S_mo_136742.primitive_unbounded N
  exact ⟨n, ⟨ho, hp⟩, hn⟩
