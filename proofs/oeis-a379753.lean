import OMAStatements.S_oeis_a379753
/-
# Reduction of OEIS A379753

The target says every record index belongs to one set and **not** to another:

  `∀ k, IsRecord k → InA126706 k ∧ ¬ InA286708 k`

Membership is positive information (a witness exhibits it), non-membership is negative information (it must be
excluded for every candidate). These are independent claims about the same `k`:

* `H1 := ∀ k, IsRecord k → InA126706 k` — a **positive** membership statement, proved by exhibiting the
  characterising property.
* `H2 := ∀ k, IsRecord k → ¬ InA286708 k` — an **exclusion** statement, proved by contradiction.

Neither implies the other, and `main` pairs them pointwise. Splitting is worthwhile because the exclusion
direction is typically the harder one and is now a separately attackable target.
-/

namespace OMA.R_oeis_a379753_R1

open OMA.S_oeis_a379753

/-- Every record index lies in `A126706`. -/
def H1 : Prop := ∀ k : ℕ, IsRecord k → InA126706 k

/-- No record index lies in `A286708`. -/
def H2 : Prop := ∀ k : ℕ, IsRecord k → ¬ InA286708 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379753.main := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a379753_R1
namespace Sol_0
-- Step oeis-a379753.R1.H1: hypothesis H1 of reduction oeis-a379753.R1
-- Credit: @circular-reference-101
-- H1 := ∀ k : ℕ, IsRecord k → InA126706 k

open OMA.S_oeis_a379753 in
theorem solution : OMA.R_oeis_a379753_R1.H1 := by
  intro k hk
  obtain ⟨⟨hsq, hcard⟩, -⟩ := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hcard
  refine ⟨Nat.one_le_iff_ne_zero.mpr hk0, hsq, fun hpp => ?_⟩
  obtain ⟨p, e, hp, he, rfl⟩ := hpp
  rw [Nat.primeFactors_prime_pow he.ne' hp.nat_prime] at hcard
  simp at hcard
end Sol_0
namespace Sol_1
/-
# Powerful numbers cannot set an A379752 record

We count divisor pairs by specifying the split of each prime exponent. An
admissible split has a prime exclusive to each side and a prime shared by
both sides. Inclusion-exclusion gives the count from four products.

For a powerful number, Bertrand's postulate supplies a new prime. We move
prime exponents to obtain a smaller number with at least as many admissible
pairs. The cases distinguish an exponent at least three from a square of a
squarefree number. The count rules out a strict record in every case.

Credit: @FahadSirafy
-/

open Finset
open scoped BigOperators

namespace OMA.DivisorRecords

/-- Count ordered exponent choices with a prime exclusive to each side and a shared prime. -/
private theorem exponent_count {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι → ℕ) (he : ∀ i, 0 < e i) :
    let T := Fintype.piFinset (fun i => Icc 0 (e i))
    let good := fun x : ι → ℕ => (∃ i, x i = 0) ∧ (∃ i, x i = e i) ∧
      (∃ i, 0 < x i ∧ x i < e i)
    ((T.filter good).card : ℤ) =
      (∏ i, (e i + 1 : ℤ)) - 2 * (∏ i, (e i : ℤ)) + (∏ i, ((e i : ℤ) - 1)) -
        2 ^ Fintype.card ι + 2 := by
  classical
  let T := Fintype.piFinset (fun i => Icc 0 (e i))
  let L := Fintype.piFinset (fun i => Icc 1 (e i))
  let R := Fintype.piFinset (fun i => Ico 0 (e i))
  let S := Fintype.piFinset (fun i => Ico 1 (e i))
  let Z := Fintype.piFinset (fun i => {0, e i})
  let good := fun x : ι → ℕ => (∃ i, x i = 0) ∧ (∃ i, x i = e i) ∧
    (∃ i, 0 < x i ∧ x i < e i)
  change ((T.filter good).card : ℤ) = _
  have hLT : L ⊆ T := by
    intro x hx
    simpa [L, T, Fintype.mem_piFinset, mem_Icc] using
      (show ∀ i, x i ≤ e i from fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2)
  have hRT : R ⊆ T := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ⟨Nat.zero_le _,
      (mem_Ico.mp (Fintype.mem_piFinset.mp hx i)).2.le⟩
  have hZT : Z ⊆ T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Fintype.mem_piFinset.mp hx i
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> simp [hi]
  have hS : L ∩ R = S := by
    ext x
    simp only [L, R, S, mem_inter, Fintype.mem_piFinset, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hl, hr⟩ i
      exact ⟨(hl i).1, (hr i).2⟩
    · intro h
      exact ⟨fun i => ⟨(h i).1, (h i).2.le⟩, fun i => ⟨Nat.zero_le _, (h i).2⟩⟩
  have hLZ : L ∩ Z = {e} := by
    ext x
    constructor
    · intro hx
      rw [mem_singleton]
      funext i
      obtain ⟨hl, hz⟩ := mem_inter.mp hx
      have h1 := (mem_Icc.mp (Fintype.mem_piFinset.mp hl i)).1
      have h2 := Fintype.mem_piFinset.mp hz i
      simp only [mem_insert, mem_singleton] at h2
      omega
    · rintro hx
      rw [mem_singleton] at hx
      subst x
      exact mem_inter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ⟨he i, le_rfl⟩),
        Fintype.mem_piFinset.mpr (by intro i; simp)⟩
  have hRZ : R ∩ Z = {fun _ => 0} := by
    ext x
    constructor
    · intro hx
      rw [mem_singleton]
      funext i
      obtain ⟨hr, hz⟩ := mem_inter.mp hx
      have h1 := (mem_Ico.mp (Fintype.mem_piFinset.mp hr i)).2
      have h2 := Fintype.mem_piFinset.mp hz i
      simp only [mem_insert, mem_singleton] at h2
      omega
    · rintro hx
      rw [mem_singleton] at hx
      subst x
      exact mem_inter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_Ico.mpr ⟨le_rfl, he i⟩),
        Fintype.mem_piFinset.mpr (by intro i; simp)⟩
  have hdis : Disjoint (L ∩ Z) (R ∩ Z) := by
    rw [hLZ, hRZ, disjoint_singleton]
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    intro h
    exact (Nat.ne_of_gt (he i)) (congrFun h i)
  have hGood : T.filter good = T \ (L ∪ R ∪ Z) := by
    ext x
    by_cases hx : x ∈ T
    · have hb (i) := (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2
      have hxL : x ∈ L ↔ ∀ i, x i ≠ 0 := by
        simp [L, Fintype.mem_piFinset, mem_Icc, Nat.one_le_iff_ne_zero, hb]
      have hxR : x ∈ R ↔ ∀ i, x i ≠ e i := by
        simp [R, Fintype.mem_piFinset, Nat.lt_iff_le_and_ne, hb]
      have hxZ : x ∈ Z ↔ ∀ i, x i = 0 ∨ x i = e i := by
        simp [Z, Fintype.mem_piFinset]
      simp only [mem_filter, mem_sdiff, hx, true_and, mem_union, hxL, hxR, hxZ, good,
        not_or, not_forall, Classical.not_not]
      constructor
      · rintro ⟨hi, hj, k, hk, hk'⟩
        exact ⟨⟨hi, hj⟩, k, Nat.ne_of_gt hk, Nat.ne_of_lt hk'⟩
      · rintro ⟨⟨hi, hj⟩, k, hk, hk'⟩
        exact ⟨hi, hj, k, Nat.pos_of_ne_zero hk, lt_of_le_of_ne (hb k) hk'⟩
    · simp [hx]
  have hsT : L ∪ R ∪ Z ⊆ T := union_subset (union_subset hLT hRT) hZT
  have hm1 := card_union_add_card_inter L R
  have hm2 := card_union_add_card_inter (L ∪ R) Z
  have hm3 : ((L ∪ R) ∩ Z).card = 2 := by
    rw [union_inter_distrib_right, card_union_of_disjoint hdis, hLZ, hRZ]
    simp
  have ht : (T.card : ℤ) = ∏ i, (e i + 1 : ℤ) := by
    simp [T, Fintype.card_piFinset, Nat.card_Icc]
  have hl : (L.card : ℤ) = ∏ i, (e i : ℤ) := by
    simp [L, Fintype.card_piFinset, Nat.card_Icc]
  have hr : (R.card : ℤ) = ∏ i, (e i : ℤ) := by
    simp [R, Fintype.card_piFinset]
  have hs : (S.card : ℤ) = ∏ i, ((e i : ℤ) - 1) := by
    simp [S, Fintype.card_piFinset, Nat.card_Ico, Nat.cast_sub (he _)]
  have hz : (Z.card : ℤ) = 2 ^ Fintype.card ι := by
    have hcard (i : ι) : ({0, e i} : Finset ℕ).card = 2 :=
      card_pair (Ne.symm (ne_of_gt (he i)))
    simp [Z, Fintype.card_piFinset, hcard]
  rw [hGood]
  have hpart := card_sdiff_add_card_eq_card hsT
  rw [hS] at hm1
  rw [hm3] at hm2
  zify at hpart hm1 hm2
  linarith

private def admissible (n d : ℕ) : Prop :=
  1 < Nat.gcd d (n / d) ∧
  ¬ (∀ p ∈ d.primeFactors, p ∣ n / d) ∧
  ¬ (∀ p ∈ (n / d).primeFactors, p ∣ d)

private instance (n d : ℕ) : Decidable (admissible n d) := by
  unfold admissible
  infer_instance

private theorem exp_pos {n p : ℕ} : 0 < n.factorization p ↔ p ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

set_option maxHeartbeats 1000000 in
private theorem ordered_divisor_count (n : ℕ) (hn : n ≠ 0) (hcard : 0 < n.primeFactors.card) :
    (((n.divisors.filter (admissible n)).card : ℕ) : ℤ) =
      (∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℤ)) -
      2 * (∏ p ∈ n.primeFactors, (n.factorization p : ℤ)) +
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℤ) - 1)) -
      2 ^ n.primeFactors.card + 2 := by
  classical
  let ι := ↥n.primeFactors
  have : Nonempty ι := by
    obtain ⟨p, hp⟩ := card_pos.mp hcard
    exact ⟨⟨p, hp⟩⟩
  let e (p : ι) := n.factorization p.val
  let ex (d : ℕ) (p : ι) := d.factorization p.val
  let T := Fintype.piFinset (fun i => Icc 0 (e i))
  let good := fun x : ι → ℕ => (∃ i, x i = 0) ∧ (∃ i, x i = e i) ∧
    (∃ i, 0 < x i ∧ x i < e i)
  have he (p : ι) : 0 < e p := exp_pos.mpr p.property
  have hex {d : ℕ} (hd : d ∣ n) : ex d ∈ T := by
    have hd0 := ne_zero_of_dvd_ne_zero hn hd
    have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd
    exact Fintype.mem_piFinset.mpr fun p => mem_Icc.mpr ⟨Nat.zero_le _, hle p.val⟩
  have equivGood {d : ℕ} (hd : d ∣ n) : admissible n d ↔ good (ex d) := by
    have hd0 := ne_zero_of_dvd_ne_zero hn hd
    have hq := Nat.div_dvd_of_dvd hd
    have hq0 := ne_zero_of_dvd_ne_zero hn hq
    have hle := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd
    have hdvdD (p : ι) : p.val ∣ d ↔ 0 < ex d p :=
      (Nat.prime_of_mem_primeFactors p.property).dvd_iff_one_le_factorization hd0
    have hdvdQ (p : ι) : p.val ∣ n / d ↔ ex d p < e p := by
      rw [(Nat.prime_of_mem_primeFactors p.property).dvd_iff_one_le_factorization hq0,
        Nat.factorization_div hd, Finsupp.tsub_apply]
      dsimp only [ex, e]
      omega
    have lift {p : ℕ} (hp : p.Prime) (hpd : p ∣ d ∨ p ∣ n / d) : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd.elim (fun h => h.trans hd) (fun h => h.trans hq), hn⟩
    have hLeft : (¬ (∀ p ∈ d.primeFactors, p ∣ n / d)) ↔ ∃ p : ι, ex d p = e p := by
      push Not
      constructor
      · rintro ⟨p, hp, hnot⟩
        obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
        let t : ι := ⟨p, lift hp' (Or.inl hpd)⟩
        exact ⟨t, le_antisymm (hle p) (Nat.le_of_not_lt (mt (hdvdQ t).mpr hnot))⟩
      · rintro ⟨p, hp⟩
        have hpos : 0 < ex d p := hp ▸ he p
        exact ⟨p.val, exp_pos.mp hpos, fun h => (ne_of_lt ((hdvdQ p).mp h)) hp⟩
    have hRight : (¬ (∀ p ∈ (n / d).primeFactors, p ∣ d)) ↔ ∃ p : ι, ex d p = 0 := by
      push Not
      constructor
      · rintro ⟨p, hp, hnot⟩
        obtain ⟨hp', hpd, _⟩ := Nat.mem_primeFactors.mp hp
        let t : ι := ⟨p, lift hp' (Or.inr hpd)⟩
        exact ⟨t, Nat.eq_zero_of_not_pos (mt (hdvdD t).mpr hnot)⟩
      · rintro ⟨p, hp⟩
        have hlt : ex d p < e p := by rw [hp]; exact he p
        exact ⟨p.val, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors p.property,
          (hdvdQ p).mpr hlt, hq0⟩, fun h => (ne_of_gt ((hdvdD p).mp h)) hp⟩
    have hShared : 1 < Nat.gcd d (n / d) ↔ ∃ p : ι, 0 < ex d p ∧ ex d p < e p := by
      constructor
      · intro h
        obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d (n / d) ≠ 1)
        have hpd := hpG.trans (Nat.gcd_dvd_left d (n / d))
        have hpq := hpG.trans (Nat.gcd_dvd_right d (n / d))
        let t : ι := ⟨p, lift hp (Or.inl hpd)⟩
        exact ⟨t, (hdvdD t).mp hpd, (hdvdQ t).mp hpq⟩
      · rintro ⟨p, h1, h2⟩
        have hdiv := Nat.dvd_gcd ((hdvdD p).mpr h1) ((hdvdQ p).mpr h2)
        exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors p.property).one_lt
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)) hdiv)
    simp only [admissible, good, hLeft, hRight, hShared]
    tauto
  have hbij : (n.divisors.filter (admissible n)).card = (T.filter good).card := by
    refine card_bij (fun d _ => ex d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hm, hg⟩ := mem_filter.mp hd
      have hdiv := Nat.dvd_of_mem_divisors hm
      exact mem_filter.mpr ⟨hex hdiv, (equivGood hdiv).mp hg⟩
    · intro d hd f hf h
      have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hf' := Nat.dvd_of_mem_divisors (mem_filter.mp hf).1
      have hd0 := ne_zero_of_dvd_ne_zero hn hd'
      have hf0 := ne_zero_of_dvd_ne_zero hn hf'
      apply Nat.eq_of_factorization_eq hd0 hf0
      intro p
      by_cases hp : p ∈ n.primeFactors
      · exact congrFun h ⟨p, hp⟩
      · have hz := (not_congr exp_pos).mpr hp
        have hl := (Nat.factorization_le_iff_dvd hd0 hn).mpr hd' p
        have hr := (Nat.factorization_le_iff_dvd hf0 hn).mpr hf' p
        omega
    · intro x hx
      obtain ⟨hT, hg⟩ := mem_filter.mp hx
      let f : ℕ →₀ ℕ := Finsupp.onFinset n.primeFactors
        (fun p => if hp : p ∈ n.primeFactors then x ⟨p, hp⟩ else 0) (by
          intro p h
          by_contra hp
          simp [hp] at h)
      have hle : f ≤ n.factorization := by
        intro p
        simp only [f, Finsupp.onFinset_apply]
        split
        · rename_i hp
          exact (mem_Icc.mp (Fintype.mem_piFinset.mp hT ⟨p, hp⟩)).2
        · exact Nat.zero_le _
      let d := f.prod (· ^ ·)
      have hdf : d.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hle
      have hd0 : d ≠ 0 := by
        apply Finsupp.prod_ne_zero_iff.mpr
        intro p hp
        have hp' : p ∈ n.primeFactors := exp_pos.mp (lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) (hle p))
        exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero
      have hd' := (Nat.factorization_le_iff_dvd hd0 hn).mp (hdf.symm ▸ hle)
      have hdx : ex d = x := by
        funext p
        simp only [ex, hdf, f, Finsupp.onFinset_apply, dif_pos p.property]
        rfl
      exact ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd', hn⟩,
        (equivGood hd').mpr (hdx.symm ▸ hg)⟩, hdx⟩
  rw [hbij]
  have h := exponent_count e he
  change ((T.filter good).card : ℤ) =
    (∏ i : ↥n.primeFactors, (n.factorization i.val + 1 : ℤ)) -
      2 * (∏ i : ↥n.primeFactors, (n.factorization i.val : ℤ)) +
      (∏ i : ↥n.primeFactors, ((n.factorization i.val : ℤ) - 1)) -
      2 ^ Fintype.card ↥n.primeFactors + 2 at h
  simp only [Finset.univ_eq_attach n.primeFactors, Fintype.card_coe] at h
  rw [Finset.prod_attach n.primeFactors (fun p => (n.factorization p : ℤ) + 1),
    Finset.prod_attach n.primeFactors (fun p => (n.factorization p : ℤ)),
    Finset.prod_attach n.primeFactors (fun p => (n.factorization p : ℤ) - 1)] at h
  exact h

private theorem half (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (admissible n)).card =
      2 * (n.divisors.filter fun d => d < n / d ∧ admissible n d).card := by
  let A := n.divisors.filter fun d => d < n / d ∧ admissible n d
  let B := n.divisors.filter fun d => n / d < d ∧ admissible n d
  have hUnion : n.divisors.filter (admissible n) = A ∪ B := by
    ext d
    simp only [A, B, mem_filter, mem_union]
    constructor
    · rintro ⟨hd, ha⟩
      rcases lt_trichotomy d (n / d) with h | h | h
      · exact Or.inl ⟨hd, h, ha⟩
      · obtain ⟨_, hnotsub, _⟩ := ha
        exact (hnotsub fun p hp => h ▸ Nat.dvd_of_mem_primeFactors hp).elim
      · exact Or.inr ⟨hd, h, ha⟩
    · rintro (⟨hd, _, ha⟩ | ⟨hd, _, ha⟩) <;> exact ⟨hd, ha⟩
  have hDis : Disjoint A B := by
    apply disjoint_left.mpr
    intro d ha hb
    exact lt_asymm (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have hSwap {d : ℕ} (hd : d ∈ n.divisors) (ha : admissible n d) :
      n / d ∈ n.divisors ∧ admissible n (n / d) := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩, ?_⟩
    simpa only [admissible, Nat.div_div_self hdvd hn, Nat.gcd_comm, and_comm, and_left_comm]
      using ha
  have hEqual : A.card = B.card := by
    refine card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hm, hl, ha⟩ := mem_filter.mp hd
      obtain ⟨hm', ha'⟩ := hSwap hm ha
      exact mem_filter.mpr ⟨hm', by rwa [Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hn], ha'⟩
    · intro d hd f hf heq
      have h := congrArg (n / ·) heq
      simpa only [Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn,
        Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hf).1) hn] using h
    · intro d hd
      obtain ⟨hm, hl, ha⟩ := mem_filter.mp hd
      obtain ⟨hm', ha'⟩ := hSwap hm ha
      have ht := Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hn
      exact ⟨n / d, mem_filter.mpr ⟨hm', by rwa [ht], ha'⟩, ht⟩
  rw [hUnion, card_union_of_disjoint hDis, ← hEqual, two_mul]

private structure Profile where
  value : ℕ
  top : ℤ
  base : ℤ
  inner : ℤ
  ends : ℤ


private def profile (s : Finset ℕ) (e : ℕ → ℕ) : Profile :=
  ⟨∏ p ∈ s, p ^ (e p), ∏ p ∈ s, ((e p : ℤ) + 1), ∏ p ∈ s, (e p : ℤ),
    ∏ p ∈ s, ((e p : ℤ) - 1), 2 ^ s.card⟩

private def Profile.add (P : Profile) (p a : ℕ) : Profile :=
  ⟨p ^ a * P.value, ((a : ℤ) + 1) * P.top, a * P.base, ((a : ℤ) - 1) * P.inner, 2 * P.ends⟩

private def Profile.score (P : Profile) : ℤ := P.top - 2 * P.base + P.inner - P.ends + 2

private theorem profile_insert {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (e : ℕ → ℕ) :
    profile (insert p s) e = (profile s e).add p (e p) := by
  simp only [profile, Profile.add, prod_insert hp, card_insert_of_notMem hp, pow_succ]
  rw [mul_comm (2 ^ s.card : ℤ) 2]

private theorem profile_congr {s : Finset ℕ} {e f : ℕ → ℕ} (h : ∀ p ∈ s, e p = f p) :
    profile s e = profile s f := by
  simp only [profile, Profile.mk.injEq]
  refine ⟨prod_congr rfl (fun p hp => by rw [h p hp]), ?_, ?_, ?_, trivial⟩
  all_goals exact prod_congr rfl (fun p hp => by rw [h p hp])

private theorem profile_eval (s : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime)
    (he : ∀ p ∈ s, 0 < e p) :
    let n := (profile s e).value
    n ≠ 0 ∧ n.primeFactors = s ∧ ∀ p ∈ s, n.factorization p = e p := by
  classical
  let n := (profile s e).value
  have hn : n ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun p hps => pow_ne_zero _ (hp p hps).ne_zero
  have hex (p : ℕ) : n.factorization p = if p ∈ s then e p else 0 := by
    change (∏ q ∈ s, q ^ e q).factorization p = _
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hp q hq).ne_zero)]
    rw [Finset.sum_congr rfl (g := fun q => if q = p then e q else 0)]
    · simp [eq_comm]
    · intro q hq
      rw [(hp q hq).factorization_pow]
      simp [Finsupp.single_apply, eq_comm]
  have hset : n.primeFactors = s := by
    ext p
    rw [← exp_pos, hex]
    by_cases hs : p ∈ s
    · simp [hs, he p hs]
    · simp [hs]
  exact ⟨hn, hset, fun p hp => (hex p).trans (if_pos hp)⟩

private theorem profile_order {s : Finset ℕ} {e : ℕ → ℕ} (he : ∀ p ∈ s, 2 ≤ e p) :
    let P := profile s e
    P.base ≤ P.top ∧ P.inner ≤ P.base ∧ P.ends ≤ P.base ∧ 0 ≤ P.value := by
  dsimp [profile]
  have h (p : ℕ) (hp : p ∈ s) : (2 : ℤ) ≤ e p := by exact_mod_cast he p hp
  refine ⟨prod_le_prod (fun p hp => by positivity) (fun p hp => by omega),
    prod_le_prod (fun p hp => by have := h p hp; omega) (fun p hp => by omega), ?_, Nat.zero_le _⟩
  rw [← Finset.prod_const]
  exact prod_le_prod (fun _ _ => by norm_num) h

private noncomputable def recordCount (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => d < n / d ∧ admissible n d).card

private theorem twice_count (n : ℕ) (hn : n ≠ 0) (hcard : 0 < n.primeFactors.card) :
    2 * (recordCount n : ℤ) = (profile n.primeFactors n.factorization).score := by
  have h := ordered_divisor_count n hn hcard
  rw [half n hn, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

private def Profile.addList (P : Profile) (l : List (ℕ × ℕ)) : Profile :=
  l.foldr (fun x P => P.add x.1 x.2) P

private theorem profile_list (s : Finset ℕ) (e : ℕ → ℕ) (l : List (ℕ × ℕ))
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 0 < e p)
    (hkl : (l.map Prod.fst).Nodup) (hnew : ∀ x ∈ l, x.1 ∉ s ∧ x.1.Prime ∧ 0 < x.2) :
    ∃ f : ℕ → ℕ, let t := (l.map Prod.fst).toFinset ∪ s
      (profile s e).addList l = profile t f ∧
      t.card = s.card + l.length ∧ (∀ p ∈ t, p.Prime ∧ 0 < f p) ∧
      (∀ p ∈ s, f p = e p) ∧ (∀ x ∈ l, f x.1 = x.2) := by
  classical
  induction l with
  | nil => exact ⟨e, by simpa [Profile.addList] using fun p (hm : p ∈ s) => ⟨hp p hm, he p hm⟩⟩
  | cons x l ih =>
    obtain ⟨hxl, hll⟩ := List.nodup_cons.mp hkl
    obtain ⟨hxS, hxP, hxE⟩ := hnew x (by simp)
    obtain ⟨f, hprof, hsize, ht, hf, hfl⟩ := ih hll (fun y hy => hnew y (by simp [hy]))
    let t := (l.map Prod.fst).toFinset ∪ s
    have hxt : x.1 ∉ t := by simpa [t, hxS] using hxl
    let g := Function.update f x.1 x.2
    have hgf : ∀ p ∈ t, g p = f p := fun p hp => Function.update_of_ne (ne_of_mem_of_not_mem hp hxt) ..
    have heq : ((x :: l).map Prod.fst).toFinset ∪ s = insert x.1 t := by
      simp [t, insert_union]
    refine ⟨g, ?_⟩
    dsimp only
    have hgx : g x.1 = x.2 := by simp [g]
    rw [heq, profile_insert hxt, profile_congr hgf, hgx, card_insert_of_notMem hxt, hsize]
    refine ⟨?_, by simp [Nat.add_assoc], ?_, ?_, ?_⟩
    · simpa only [Profile.addList, List.foldr_cons] using congrArg (fun P : Profile => P.add x.1 x.2) hprof
    · intro p hp
      rcases mem_insert.mp hp with rfl | hm
      · exact ⟨hxP, by simpa [g] using hxE⟩
      · rw [hgf p hm]
        exact ht p hm
    · intro p hp
      exact (hgf p (mem_union_right _ hp)).trans (hf p hp)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp [g]
      · exact (hgf y.1 (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy', rfl⟩)))).trans (hfl y hy')

private theorem apply_list (s : Finset ℕ) (e : ℕ → ℕ) (l : List (ℕ × ℕ))
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 0 < e p)
    (hkl : (l.map Prod.fst).Nodup) (hnew : ∀ x ∈ l, x.1 ∉ s ∧ x.1.Prime ∧ 0 < x.2)
    (hcards : 3 ≤ s.card + l.length)
    (hsq : (∃ p ∈ s, 2 ≤ e p) ∨ ∃ x ∈ l, 2 ≤ x.2) :
    let P := (profile s e).addList l
    (¬ Squarefree P.value ∧ 3 ≤ P.value.primeFactors.card) ∧
      2 * (recordCount P.value : ℤ) = P.score := by
  classical
  obtain ⟨f, hprof, hsize, ht, hfs, hfl⟩ := profile_list s e l hp he hkl hnew
  dsimp only
  rw [hprof]
  let t := (l.map Prod.fst).toFinset ∪ s
  obtain ⟨hn, heq, hfactor⟩ := profile_eval t f (fun p hp => (ht p hp).1) (fun p hp => (ht p hp).2)
  have hcard : 3 ≤ t.card := hsize ▸ hcards
  have hncard : 3 ≤ (profile t f).value.primeFactors.card :=
    hcard.trans_eq (congrArg Finset.card heq).symm
  refine ⟨⟨?_, hncard⟩, ?_⟩
  · intro hs
    rcases hsq with ⟨p, hp, h2⟩ | ⟨x, hx, h2⟩
    · have h := hs.natFactorization_le_one p
      rw [hfactor p (mem_union_right _ hp), hfs p hp] at h
      omega
    · have h := hs.natFactorization_le_one x.1
      rw [hfactor x.1 (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))), hfl x hx] at h
      omega
  · rw [twice_count _ hn (by omega), heq, profile_congr hfactor]

private theorem score_split (P : Profile) (p q r a b : ℕ) (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hAB : P.base ≤ P.top) (hBC : P.inner ≤ P.base) (hBD : P.ends ≤ P.base) (hD : 0 ≤ P.ends) :
    (P.addList [(p, a), (q, b)]).score ≤ (P.addList [(r, 1), (p, a - 1), (q, b - 1)]).score := by
  have ha' : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hk : 0 ≤ (a : ℤ) * b - a - b - 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ (a : ℤ) - 3 by omega)
      (show 0 ≤ (b : ℤ) - 2 by omega), ha', hb']
  have hs := mul_nonneg hk (show 0 ≤ P.top - P.inner by omega)
  have ht := mul_nonneg (show 0 ≤ 2 * ((a : ℤ) + b - 1) - 6 by omega)
    (show 0 ≤ P.base by omega)
  norm_num [Profile.addList, Profile.add, Profile.score, Nat.cast_sub (show 1 ≤ a by omega),
    Nat.cast_sub (show 1 ≤ b by omega)]
  nlinarith only [hs, ht, hBC, hBD]

private theorem value_split (P : Profile) (p q r a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hP : 0 < P.value) (hr : r < p * q) :
    (P.addList [(r, 1), (p, a - 1), (q, b - 1)]).value < (P.addList [(p, a), (q, b)]).value := by
  simp only [Profile.addList, List.foldr_cons, List.foldr_nil, Profile.add, pow_one]
  suffices r * (p ^ (a - 1) * (q ^ (b - 1) * P.value)) <
      (p ^ (a - 1) * p) * ((q ^ (b - 1) * q) * P.value) by
    rwa [← pow_succ, ← pow_succ, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
  calc
    _ = (p ^ (a - 1) * (q ^ (b - 1) * P.value)) * r := by ac_rfl
    _ < (p ^ (a - 1) * (q ^ (b - 1) * P.value)) * (p * q) :=
      Nat.mul_lt_mul_of_pos_left hr (by positivity)
    _ = _ := by ac_rfl

private theorem value_four (P : Profile) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hP : 0 < P.value) (hr : 2 * r < p * q) :
    (P.addList [(r, 1), (p, 1), (q, 1), (2, 1)]).value < (P.addList [(p, 2), (q, 2)]).value := by
  have h := Nat.mul_lt_mul_of_pos_left hr (show 0 < p * q * P.value by positivity)
  norm_num [Profile.addList, Profile.add, pow_succ]
  nlinarith only [h]

private theorem value_with_two (P : Profile) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hP : 0 < P.value) (hr : 2 * r < p * q) :
    (P.addList [(r, 1), (p, 1), (q, 1), (2, 3)]).value < (P.addList [(p, 2), (q, 2), (2, 2)]).value := by
  have h := Nat.mul_lt_mul_of_pos_left hr (show 0 < p * q * P.value by positivity)
  norm_num [Profile.addList, Profile.add, pow_succ]
  nlinarith only [h]

private theorem improve {n : ℕ} (hn : n ≠ 0) (hc : 3 ≤ n.primeFactors.card)
    (l l' : List (ℕ × ℕ))
    (hold : ∀ x ∈ l, x.1 ∈ n.primeFactors ∧ n.factorization x.1 = x.2)
    (hk : (l.map Prod.fst).Nodup) (hk' : (l'.map Prod.fst).Nodup) (hlen : l.length ≤ l'.length)
    (hnew : ∀ x ∈ l', x.1 ∉ n.primeFactors \ (l.map Prod.fst).toFinset ∧ x.1.Prime ∧ 0 < x.2)
    (hnonsq : (∃ p ∈ n.primeFactors \ (l.map Prod.fst).toFinset, 2 ≤ n.factorization p) ∨
      ∃ x ∈ l', 2 ≤ x.2)
    (hbetter : let P := profile (n.primeFactors \ (l.map Prod.fst).toFinset) n.factorization
      (P.addList l').value < (P.addList l).value ∧ (P.addList l).score ≤ (P.addList l').score) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  let s := n.primeFactors \ (l.map Prod.fst).toFinset
  let e := n.factorization
  have hp (p) (hm : p ∈ s) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hm).1
  have he (p) (hm : p ∈ s) := exp_pos.mpr (mem_sdiff.mp hm).1
  have hsub : (l.map Prod.fst).toFinset ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hold x hx).1
  have hlocal (x) (hx : x ∈ l) : x.1 ∉ s ∧ x.1.Prime ∧ 0 < x.2 := by
    obtain ⟨hm, hxE⟩ := hold x hx
    refine ⟨fun hf => (mem_sdiff.mp hf).2 (List.mem_toFinset.mpr (List.mem_map_of_mem hx)),
      Nat.prime_of_mem_primeFactors hm, hxE ▸ exp_pos.mpr hm⟩
  obtain ⟨f, hprof, hsize, _, hfs, hfl⟩ := profile_list s e l hp he hk hlocal
  have hs : (l.map Prod.fst).toFinset ∪ s = n.primeFactors := by
    exact Finset.union_sdiff_of_subset hsub
  have hfe : ∀ p ∈ n.primeFactors, f p = e p := by
    intro p hm
    by_cases hh : p ∈ (l.map Prod.fst).toFinset
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
      exact (hfl x hx).trans (hold x hx).2.symm
    · exact hfs p (mem_sdiff.mpr ⟨hm, hh⟩)
  rw [hs] at hprof hsize
  rw [profile_congr hfe] at hprof
  have hnval : ((profile s e).addList l).value = n := by
    rw [hprof]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hnScore := twice_count n hn (by omega)
  rw [← hprof] at hnScore
  obtain ⟨hm, hmScore⟩ := apply_list s e l' hp he hk' hnew (by omega) hnonsq
  refine ⟨((profile s e).addList l').value, hbetter.1.trans_eq hnval, hm, ?_⟩
  have hscore : ((profile s e).addList l).score ≤ ((profile s e).addList l').score := hbetter.2
  rw [← hnScore, ← hmScore] at hscore
  omega

private theorem tail_data {s : Finset ℕ} {e : ℕ → ℕ}
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 2 ≤ e p) :
    let P := profile s e
    0 < P.value ∧ P.base ≤ P.top ∧ P.inner ≤ P.base ∧ P.ends ≤ P.base ∧ 0 ≤ P.ends := by
  have ⟨hab, hbc, hbd, _⟩ := profile_order he
  refine ⟨prod_pos (fun p hm => pow_pos (hp p hm).pos _), hab, hbc, hbd, ?_⟩
  change 0 ≤ (2 : ℤ) ^ s.card
  positivity

private theorem score_four (P : Profile) (p q r : ℕ)
    (hAB : P.base ≤ P.top) (hBC : P.inner ≤ P.base) (hBD : P.ends ≤ P.base) :
    (P.addList [(p, 2), (q, 2)]).score ≤ (P.addList [(r, 1), (p, 1), (q, 1), (2, 1)]).score := by
  norm_num [Profile.addList, Profile.add, Profile.score]
  omega

private theorem score_with_two (P : Profile) (p q r : ℕ)
    (hAB : P.base ≤ P.top) (hBC : P.inner ≤ P.base) (hBD : P.ends ≤ P.base) (hD : 0 ≤ P.ends) :
    (P.addList [(p, 2), (q, 2), (2, 2)]).score ≤ (P.addList [(r, 1), (p, 1), (q, 1), (2, 3)]).score := by
  norm_num [Profile.addList, Profile.add, Profile.score]
  omega

private theorem split_large {n p q r : ℕ} (hn : n ≠ 0) (hc : 3 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hr : r ∉ n.primeFactors) (hrp : r.Prime) (hlt : r < p * q)
    (ha : 3 ≤ n.factorization p) (he : ∀ x ∈ n.primeFactors, 2 ≤ n.factorization x) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  let a := n.factorization p
  let b := n.factorization q
  have hb : 2 ≤ b := he q hq
  have ha1 : 0 < a - 1 := by omega
  have hb1 : 0 < b - 1 := by omega
  have hrp' : r ≠ p := fun h => hr (h.symm ▸ hp)
  have hrq' : r ≠ q := fun h => hr (h.symm ▸ hq)
  let old : List (ℕ × ℕ) := [(p, a), (q, b)]
  let new : List (ℕ × ℕ) := [(r, 1), (p, a - 1), (q, b - 1)]
  refine improve hn hc old new ?_ ?_ ?_ (by simp [old, new]) ?_ ?_ ?_
  · simp [-Nat.mem_primeFactors, old, a, b, hp, hq]
  · simp [old, hpq]
  · simp [new, hpq, hrp', hrq']
  · simp [-Nat.mem_primeFactors, old, new, hp, hq, hr, hrp, Nat.prime_of_mem_primeFactors hp,
      Nat.prime_of_mem_primeFactors hq, ha1, hb1]
  · right
    exact ⟨(p, a - 1), by simp [new], by omega⟩
  · let s := n.primeFactors \ (old.map Prod.fst).toFinset
    let P := profile s n.factorization
    obtain ⟨hP, hab, hbc, hbd, hd⟩ := tail_data (s := s)
      (fun t ht => Nat.prime_of_mem_primeFactors (mem_sdiff.mp ht).1)
      (fun t ht => he t (mem_sdiff.mp ht).1)
    exact ⟨value_split P p q r a b (by omega) (by omega)
      (Nat.prime_of_mem_primeFactors hp).pos (Nat.prime_of_mem_primeFactors hq).pos hP hlt,
      score_split P p q r a b ha hb hab hbc hbd hd⟩

private theorem split_square {n p q r : ℕ} (hn : n ≠ 0) (hc : 3 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (h2 : 2 ∉ n.primeFactors) (hr : r ∉ n.primeFactors) (hrp : r.Prime) (hr2 : r ≠ 2)
    (hlt : 2 * r < p * q) (he : ∀ x ∈ n.primeFactors, n.factorization x = 2) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hrp' : r ≠ p := fun h => hr (h.symm ▸ hp)
  have hrq' : r ≠ q := fun h => hr (h.symm ▸ hq)
  have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
  have hq2 : q ≠ 2 := fun h => h2 (h ▸ hq)
  let old : List (ℕ × ℕ) := [(p, 2), (q, 2)]
  let new : List (ℕ × ℕ) := [(r, 1), (p, 1), (q, 1), (2, 1)]
  let s := n.primeFactors \ (old.map Prod.fst).toFinset
  have hpair : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · exact (mem_singleton.mp hx).symm ▸ hq
  have hs : s = n.primeFactors \ {p, q} := by simp [s, old, List.toFinset_cons]
  have hns : s.Nonempty := card_pos.mp (by rw [hs, card_sdiff_of_subset hpair, card_pair hpq]; omega)
  refine improve hn hc old new ?_ ?_ ?_ (by simp [old, new]) ?_ ?_ ?_
  · simp [-Nat.mem_primeFactors, old, hp, hq, he p hp, he q hq]
  · simp [old, hpq]
  · simp [new, hpq, hrp', hrq', hr2, hp2, hq2]
  · simp [-Nat.mem_primeFactors, old, new, hr, hrp, hp, hq, hpp, hqp, h2, Nat.prime_two]
  · left
    obtain ⟨t, ht⟩ := hns
    exact ⟨t, ht, (he t (mem_sdiff.mp ht).1).ge⟩
  · let P := profile s n.factorization
    obtain ⟨hP, hab, hbc, hbd, _⟩ := tail_data (s := s)
      (fun t ht => Nat.prime_of_mem_primeFactors (mem_sdiff.mp ht).1)
      (fun t ht => (he t (mem_sdiff.mp ht).1).ge)
    exact ⟨value_four P p q r hpp.pos hqp.pos hP hlt, score_four P p q r hab hbc hbd⟩

private theorem split_square_with_two {n p q r : ℕ} (hn : n ≠ 0) (hc : 3 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (h2 : 2 ∈ n.primeFactors) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hr : r ∉ n.primeFactors) (hrp : r.Prime)
    (hlt : 2 * r < p * q) (he : ∀ x ∈ n.primeFactors, n.factorization x = 2) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hrp' : r ≠ p := fun h => hr (h.symm ▸ hp)
  have hrq' : r ≠ q := fun h => hr (h.symm ▸ hq)
  have hr2' : r ≠ 2 := fun h => hr (h.symm ▸ h2)
  let old : List (ℕ × ℕ) := [(p, 2), (q, 2), (2, 2)]
  let new : List (ℕ × ℕ) := [(r, 1), (p, 1), (q, 1), (2, 3)]
  refine improve hn hc old new ?_ ?_ ?_ (by simp [old, new]) ?_ ?_ ?_
  · simp [-Nat.mem_primeFactors, old, hp, hq, h2, he p hp, he q hq, he 2 h2]
  · simp [old, hpq, hp2, hq2]
  · simp [new, hpq, hrp', hrq', hr2', hp2, hq2]
  · simp [-Nat.mem_primeFactors, old, new, hr, hrp, hp, hq, hpp, hqp, h2, Nat.prime_two]
  · right
    exact ⟨(2, 3), by simp [new], by decide⟩
  · let s := n.primeFactors \ (old.map Prod.fst).toFinset
    let P := profile s n.factorization
    obtain ⟨hP, hab, hbc, hbd, hd⟩ := tail_data (s := s)
      (fun t ht => Nat.prime_of_mem_primeFactors (mem_sdiff.mp ht).1)
      (fun t ht => (he t (mem_sdiff.mp ht).1).ge)
    exact ⟨value_with_two P p q r hpp.pos hqp.pos hP hlt,
      score_with_two P p q r hab hbc hbd hd⟩

private theorem split_three {n q r : ℕ} (hn : n ≠ 0) (hc : n.primeFactors.card = 3)
    (h2 : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hq2 : 2 ≠ q)
    (hr : r ∉ n.primeFactors) (hrp : r.Prime) (hlt : r < 2 * q)
    (he : ∀ x ∈ n.primeFactors, n.factorization x = 2) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hrq' : r ≠ q := fun h => hr (h.symm ▸ hq)
  have hr2' : r ≠ 2 := fun h => hr (h.symm ▸ h2)
  let old : List (ℕ × ℕ) := [(2, 2), (q, 2)]
  let new : List (ℕ × ℕ) := [(r, 1), (2, 1), (q, 1)]
  let s := n.primeFactors \ (old.map Prod.fst).toFinset
  have hpair : ({2, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h2
    · exact (mem_singleton.mp hx).symm ▸ hq
  have hs : s = n.primeFactors \ {2, q} := by simp [s, old, List.toFinset_cons]
  have hs1 : s.card = 1 := by rw [hs, card_sdiff_of_subset hpair, card_pair hq2, hc]
  obtain ⟨t, ht⟩ := card_eq_one.mp hs1
  have htm : t ∈ s := by simp [ht]
  have hte := he t (mem_sdiff.mp htm).1
  refine improve hn hc.ge old new ?_ ?_ ?_ (by simp [old, new]) ?_ ?_ ?_
  · simp [-Nat.mem_primeFactors, old, h2, hq, he 2 h2, he q hq]
  · simp [old, hq2]
  · simp [new, hq2, hrq', hr2']
  · simp [-Nat.mem_primeFactors, old, new, hr, hrp, h2, hq, hqp, Nat.prime_two]
  · exact Or.inl ⟨t, htm, hte.ge⟩
  · change ((profile s n.factorization).addList new).value < ((profile s n.factorization).addList old).value ∧ _
    refine ⟨value_split (profile s n.factorization) 2 q r 2 2 (by decide) (by decide)
      (by decide) hqp.pos ?_ hlt, ?_⟩
    · rw [ht]
      simpa only [profile, prod_singleton] using
        pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp htm).1).pos (n.factorization t)
    · change ((profile s n.factorization).addList old).score ≤ ((profile s n.factorization).addList new).score
      rw [ht]
      norm_num [old, new, profile, hte, Profile.addList, Profile.add, Profile.score]

private theorem powerful_improvable {n : ℕ} (hn : n ≠ 0) (hc : 3 ≤ n.primeFactors.card)
    (he : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    ∃ m < n, (¬ Squarefree m ∧ 3 ≤ m.primeFactors.card) ∧ recordCount n ≤ recordCount m := by
  classical
  let s := n.primeFactors
  have hsc : 3 ≤ s.card := hc
  have hs : s.Nonempty := card_pos.mp (by omega)
  let q := s.max' hs
  have hq : q ∈ s := max'_mem s hs
  have hmax (p : ℕ) (hp : p ∈ s) : p ≤ q := le_max' s p hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  obtain ⟨u, hu, hu2⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({2} : Finset ℕ)) (t := s) (by simpa using (show 1 < s.card by omega))
  have hu2' : u ≠ 2 := fun h => hu2 (mem_singleton.mpr h)
  have hq2 : 2 < q := lt_of_lt_of_le (lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hu).two_le hu2'.symm) (hmax u hu)
  obtain ⟨r, hrp, hqr, hrle⟩ := Nat.exists_prime_lt_and_le_two_mul q hqp.ne_zero
  have hr : r ∉ s := fun hm => (not_lt_of_ge (hmax r hm)) hqr
  have hr2 : r ≠ 2 := by omega
  have hrtwo : r < 2 * q := by
    have ho := hrp.eq_two_or_odd.resolve_left hr2
    omega
  by_cases hh : ∃ p ∈ s, 3 ≤ n.factorization p
  · obtain ⟨p, hp, hpa⟩ := hh
    by_cases hpq : p = q
    · subst p
      obtain ⟨b, hb, hbn⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({q} : Finset ℕ)) (t := s) (by simpa using (show 1 < s.card by omega))
      have hbq : b ≠ q := fun h => hbn (mem_singleton.mpr h)
      have hlt : r < q * b := by
        rw [mul_comm q b]
        exact hrtwo.trans_le (Nat.mul_le_mul_right q (Nat.prime_of_mem_primeFactors hb).two_le)
      exact split_large hn hc hq hb hbq.symm hr hrp hlt hpa he
    · exact split_large hn hc hp hq hpq hr hrp
        (hrtwo.trans_le (Nat.mul_le_mul_right q (Nat.prime_of_mem_primeFactors hp).two_le)) hpa he
  have heq (p : ℕ) (hp : p ∈ s) : n.factorization p = 2 := by
    have h₁ := he p hp
    have h₂ : ¬ 3 ≤ n.factorization p := fun h => hh ⟨p, hp, h⟩
    omega
  by_cases h2 : 2 ∈ s
  · by_cases hthree : s.card = 3
    · exact split_three hn hthree h2 hq hq2.ne hr hrp hrtwo heq
    · have hsmall : ({q, 2, 3} : Finset ℕ).card ≤ 3 := by
        have h₁ := card_insert_le q ({2, 3} : Finset ℕ)
        have h₂ := card_insert_le 2 ({3} : Finset ℕ)
        rw [card_singleton] at h₂
        omega
      obtain ⟨p, hp, hpn⟩ := exists_mem_notMem_of_card_lt_card (t := s)
        (show ({q, 2, 3} : Finset ℕ).card < s.card by omega)
      have hpn' : p ≠ q ∧ p ≠ 2 ∧ p ≠ 3 := by
        simpa only [mem_insert, mem_singleton, not_or] using hpn
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hodd := hpp.eq_two_or_odd.resolve_left hpn'.2.1
      have hpp2 := hpp.two_le
      have hp4 : 4 ≤ p := by omega
      have hlt : 2 * r < p * q := by
        exact (show 2 * r < 4 * q by omega).trans_le (Nat.mul_le_mul_right q hp4)
      exact split_square_with_two hn hc hp hq hpn'.1 h2 hpn'.2.1 hq2.ne.symm hr hrp hlt heq
  · have hsmall : ({q, 3} : Finset ℕ).card ≤ 2 := by
      simpa only [card_singleton] using card_insert_le q ({3} : Finset ℕ)
    obtain ⟨p, hp, hpn⟩ := exists_mem_notMem_of_card_lt_card (t := s)
      (show ({q, 3} : Finset ℕ).card < s.card by omega)
    have hpn' : p ≠ q ∧ p ≠ 3 := by
      simpa only [mem_insert, mem_singleton, not_or] using hpn
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpp2 := hpp.two_le
    have hp4 : 4 ≤ p := by omega
    have hlt : 2 * r < p * q := by
      exact (show 2 * r < 4 * q by omega).trans_le (Nat.mul_le_mul_right q hp4)
    exact split_square hn hc hp hq hpn'.1 h2 hr hrp hr2 hlt heq

open OMA.S_oeis_a379753

private theorem cnt_eq (n : ℕ) : cnt n = recordCount n := by
  unfold cnt recordCount
  apply congrArg Finset.card
  ext d
  exact ⟨fun h => mem_filter.mpr (mem_filter.mp h), fun h => mem_filter.mpr (mem_filter.mp h)⟩

end OMA.DivisorRecords

open OMA.DivisorRecords OMA.S_oeis_a379753

theorem solution : OMA.R_oeis_a379753_R1.H2 := by
  intro n hrecord hpower
  have hn : n ≠ 0 := by have := hpower.1.1; omega
  obtain ⟨m, hmn, hm, hcount⟩ := powerful_improvable hn hrecord.1.2 fun p hp =>
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mp (hpower.1.2 p hp)
  rw [← cnt_eq n, ← cnt_eq m] at hcount
  exact (not_lt_of_ge hcount) (hrecord.2 m hmn hm)
end Sol_1
theorem OMA.solution : type_of% @OMA.S_oeis_a379753.main :=
  OMA.R_oeis_a379753_R1.main Sol_0.solution Sol_1.solution
