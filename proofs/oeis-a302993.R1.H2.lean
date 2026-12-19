import OMAReductions.R_oeis_a302993_R1

/-! Density of unitary abundant numbers by periodic approximation. The clipped-valuation CRT and unitary divisor formula reuse the team proofs of H3 and H1. The reciprocal tail estimate adapts the parent reduction by Air-crypto. -/

open Finset

namespace A302993CRT

/-- A truncated valuation, with zero in the last divisibility class. -/
def cappedVal (p cap n : ℕ) : Fin (cap + 1) :=
  ⟨if n = 0 then cap else min cap (n.factorization p), by split <;> omega⟩

/-- The number of representatives of one capped valuation in a prime-power period. -/
def stateCount (p cap e : ℕ) : ℕ :=
  if e < cap then (p - 1) * p ^ (cap - e - 1) else 1

theorem cappedVal_dvd_iff {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) (n : ℕ) :
    k ≤ (cappedVal p cap n).val ↔ p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn, cappedVal, hk]
  · simp [cappedVal, hn, hk, hp.pow_dvd_iff_le_factorization hn]

theorem cappedVal_mod {p cap M : ℕ} (hp : p.Prime) (hM : p ^ cap ∣ M) (n : ℕ) :
    cappedVal p cap (n % M) = cappedVal p cap n := by
  apply Fin.ext
  have h (k : ℕ) (hk : k ≤ cap) :
      p ^ k ∣ n % M ↔ p ^ k ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd n ((Nat.pow_dvd_pow p hk).trans hM)]
  apply Nat.le_antisymm
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← h _ (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt)]
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      h _ (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt)]

theorem factorization_eq_of_cappedVal_lt {p cap n : ℕ}
    (hn : n ≠ 0) (h : (cappedVal p cap n).val < cap) :
    n.factorization p = (cappedVal p cap n).val := by
  simp only [cappedVal, if_neg hn] at h ⊢
  omega

private theorem count_multiples {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ((range (a * b)).filter (fun x => a ∣ x)).card = b := by
  have hinj : Function.Injective (fun x : ℕ => a * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  have hset : (range (a * b)).filter (fun x => a ∣ x) = (range b).image (fun x => a * x) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, y, rfl⟩
      exact ⟨y, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨y, hlt, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hlt ha, dvd_mul_right a y⟩
  rw [hset, card_image_of_injective _ hinj, card_range]

private theorem count_pow_multiples {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) :
    ((range (p ^ cap)).filter (fun x => p ^ k ∣ x)).card = p ^ (cap - k) := by
  rw [← Nat.sub_add_cancel hk, pow_add, mul_comm]
  simpa only [Nat.add_sub_cancel] using count_multiples (pow_pos hp.pos k) (p ^ (cap - k))

/-- Switch between a finite residue type and the equivalent range of naturals. -/
theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {x : Fin n // P x.val} = ((range n).filter P).card := by
  let e : {x : Fin n // P x.val} ≃ ↥((range n).filter P) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.isLt, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, mem_range.mp (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem card_cappedVal {p cap : ℕ} (hp : p.Prime) (e : Fin (cap + 1)) :
    Fintype.card {x : Fin (p ^ cap) // cappedVal p cap x.val = e} = stateCount p cap e.val := by
  rw [card_fin_filter (p ^ cap) (fun x => cappedVal p cap x = e)]
  by_cases he : e.val < cap
  · have he' : e.val ≤ cap := Nat.le_of_lt he
    have he'' : e.val + 1 ≤ cap := he
    let big := (range (p ^ cap)).filter (fun x => p ^ e.val ∣ x)
    let small := (range (p ^ cap)).filter (fun x => p ^ (e.val + 1) ∣ x)
    have hs : small ⊆ big := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx₁, (Nat.pow_dvd_pow p (Nat.le_succ e.val)).trans hx₂⟩
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) = big \ small := by
      ext x
      simp only [big, small, mem_filter, mem_sdiff, ← cappedVal_dvd_iff hp he',
        ← cappedVal_dvd_iff hp he'']
      constructor
      · rintro ⟨hx, h⟩
        simp [hx, h]
      · rintro ⟨⟨hx, hl⟩, hu⟩
        refine ⟨hx, Fin.ext ?_⟩
        have hnot : ¬ e.val + 1 ≤ (cappedVal p cap x).val := fun h => hu ⟨hx, h⟩
        omega
    rw [hset, card_sdiff_of_subset hs, count_pow_multiples hp he', count_pow_multiples hp he'',
      stateCount, if_pos he]
    rw [show cap - e.val = (cap - (e.val + 1)) + 1 by omega, pow_succ', Nat.sub_mul, Nat.add_sub_cancel, one_mul]
  · have heq : e.val = cap := by have := e.isLt; omega
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) =
        (range (p ^ cap)).filter (fun x => p ^ cap ∣ x) := by
      ext x
      simp only [mem_filter, ← cappedVal_dvd_iff hp le_rfl]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, h.symm ▸ heq.ge⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, Fin.ext ?_⟩
        have := (cappedVal p cap x).isLt
        omega
    rw [hset, count_pow_multiples hp le_rfl, Nat.sub_self, pow_zero, stateCount, if_neg he]

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chinese remainder equivalence with coordinates equal to ordinary remainders. -/
noncomputable def crt (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    Fin (∏ i, q i) ≃ (∀ i, Fin (q i)) := by
  classical
  let f (x : Fin (∏ i, q i)) (i : ι) : Fin (q i) := ⟨x.val % q i, Nat.mod_lt _ (hq i)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, by simp⟩)
  intro a
  let z := Nat.chineseRemainderOfFinset (fun i => (a i).val) q univ
    (fun i _ => (hq i).ne') (fun _ _ _ _ h => hcop h)
  have hz : z.val < ∏ i, q i := Nat.chineseRemainderOfFinset_lt_prod ..
  refine ⟨⟨z.val, hz⟩, funext fun i => Fin.ext ?_⟩
  change z.val % q i = (a i).val
  have hzmod : z.val % q i = (a i).val % q i := z.property i (mem_univ i)
  exact hzmod.trans (Nat.mod_eq_of_lt (a i).isLt)

theorem crt_apply_val (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (x : Fin (∏ i, q i)) (i : ι) :
    (crt q hq hcop x i).val = x.val % q i := rfl

theorem card_good (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    Fintype.card {x : Fin (∏ i, p i ^ cap i) // Good (fun i => cappedVal (p i) (cap i) x.val)} =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val := by
  classical
  let q : ι → ℕ := fun i => p i ^ cap i
  let qpos (i : ι) : 0 < q i := pow_pos (hp i).pos _
  let qcop : Pairwise (fun i j => (q i).Coprime (q j)) := fun {i j} hij =>
    Nat.coprime_pow_primes (cap i) (cap j) (hp i) (hp j) (hd.ne hij)
  let val (a : ∀ i, Fin (q i)) (i : ι) : Fin (cap i + 1) := cappedVal (p i) (cap i) (a i).val
  have hval (x : Fin (∏ i, q i)) :
      (fun i => cappedVal (p i) (cap i) x.val) = val (crt q qpos qcop x) := by
    funext i
    simp only [val, crt_apply_val]
    exact (cappedVal_mod (hp i) (dvd_refl (q i)) x.val).symm
  let e : {x : Fin (∏ i, q i) // Good (fun i => cappedVal (p i) (cap i) x.val)} ≃
      {a : (∀ i, Fin (q i)) // Good (val a)} :=
    (crt q qpos qcop).subtypeEquiv fun x => by rw [hval]
  rw [Fintype.card_congr e, Fintype.card_subtype]
  let s := univ.filter (fun a => Good (val a))
  have hmaps : (s : Set (∀ i, Fin (q i))).MapsTo val (univ.filter Good) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  have hgood : Good v := (mem_filter.mp hv).2
  have hfiber : s.filter (fun a => val a = v) = univ.filter (fun a => val a = v) := by
    ext a
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hgood, h⟩⟩
  rw [hfiber, ← Fintype.card_subtype]
  let e' : {a : (∀ i, Fin (q i)) // val a = v} ≃
      {a : (∀ i, Fin (q i)) // ∀ i, cappedVal (p i) (cap i) (a i).val = v i} :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  let e'' := Equiv.subtypePiEquivPi
    (p := fun i (a : Fin (q i)) => cappedVal (p i) (cap i) a.val = v i)
  rw [Fintype.card_congr (e'.trans e''), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_cappedVal (hp i) (v i)

/-- Count good residue classes directly in one period of natural numbers. -/
theorem card_good_range (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    ((range (∏ i, p i ^ cap i)).filter (fun n => Good (fun i => cappedVal (p i) (cap i) n))).card =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val :=
  (card_fin_filter _ _).symm.trans (card_good p cap hp hd Good)

omit [DecidableEq ι] in
/-- A condition on all capped valuations is periodic modulo the joint period. -/
theorem good_mod_iff (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) (n : ℕ) :
    Good (fun i => cappedVal (p i) (cap i) (n % (∏ j, p j ^ cap j))) ↔
      Good (fun i => cappedVal (p i) (cap i) n) := by
  have h i : p i ^ cap i ∣ ∏ j, p j ^ cap j := Finset.dvd_prod_of_mem _ (mem_univ i)
  simp only [cappedVal_mod (hp _) (h _)]

end CRT

theorem total_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) :
    (∑ v : ∀ i, Fin (cap i + 1), ∏ i, stateCount (p i) (cap i) (v i).val) =
      ∏ i, p i ^ cap i := by
  simpa using (card_good_range p cap hp hd (fun _ => True)).symm

end A302993CRT

namespace A302993Density

open Finset

/-- The factors contributed by the primes in a squarefree block. -/
def blockRatio (s : Finset ℕ) : ℚ := ∏ p ∈ s, ((p : ℚ) + 1) / p

private theorem top_in_other {a : ℕ} {s t : Finset ℕ}
    (ha : a.Prime) (hodd : a % 2 = 1) (hs : a ∈ s)
    (hbound : ∀ q ∈ s, q ≤ a ∧ q % 2 = 1)
    (ht : ∀ q ∈ t, 0 < q ∧ q ≤ a) (he : blockRatio s = blockRatio t) : a ∈ t := by
  by_contra hnot
  have hspos {q : ℕ} (hq : q ∈ s) : 0 < q := by
    have h := (hbound q hq).2
    omega
  have hnz : ∀ q ∈ s, (q : ℚ) ≠ 0 := fun q hq => by exact_mod_cast (hspos hq).ne'
  have hnz' : ∀ q ∈ t, (q : ℚ) ≠ 0 := fun q hq => by exact_mod_cast (ht q hq).1.ne'
  unfold blockRatio at he
  rw [prod_div_distrib, prod_div_distrib,
    div_eq_div_iff (Finset.prod_ne_zero_iff.mpr hnz) (Finset.prod_ne_zero_iff.mpr hnz')] at he
  have hcross :
      (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) = (∏ q ∈ t, (q+1)) * (∏ q ∈ s, q) := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    exact he
  have not_num : ¬ a ∣ ∏ q ∈ s, (q+1) := by
    apply ha.prime.not_dvd_finsetProd
    intro q hq hdiv
    rcases (hbound q hq).1.eq_or_lt with rfl | hlt
    · have h1 : q ∣ 1 := Nat.dvd_add_self_left.mp hdiv
      exact ha.not_dvd_one h1
    · have hle := Nat.le_of_dvd (Nat.succ_pos q) hdiv
      have hqo := (hbound q hq).2
      omega
  have not_den : ¬ a ∣ ∏ q ∈ t, q := by
    apply ha.prime.not_dvd_finsetProd
    intro q hq hdiv
    have hle := Nat.le_of_dvd (ht q hq).1 hdiv
    exact hnot ((le_antisymm (ht q hq).2 hle) ▸ hq)
  have hdiv : a ∣ (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) := by
    rw [hcross]
    exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hs).mul_left _
  exact (ha.dvd_mul.mp hdiv).elim not_num not_den

/-- In a finite block of odd primes, the rational unitary-divisor factors
distinguish all subsets. The greatest prime where two configurations differ
cannot divide any smaller prime or its successor. -/
theorem blockRatio_injective (u : Finset ℕ) (hu : ∀ p ∈ u, p.Prime ∧ 2 < p)
    (s t : Finset ℕ) (hs : s ⊆ u) (ht : t ⊆ u)
    (he : blockRatio s = blockRatio t) : s = t := by
  induction u using Finset.induction_on_max generalizing s t with
  | empty => simp_all
  | insert a u hlt ih =>
    have hsmall : ∀ q ∈ u, q.Prime ∧ 2 < q := fun q hq => hu q (mem_insert_of_mem hq)
    have hp := hu a (mem_insert_self a u)
    have odd {q : ℕ} (hq : q ∈ insert a u) : q % 2 = 1 :=
      (hu q hq).1.eq_two_or_odd.resolve_left (by have := (hu q hq).2; omega)
    have bound {q : ℕ} (hq : q ∈ insert a u) : q ≤ a :=
      (mem_insert.mp hq).elim (fun h => h.le) (fun h => (hlt q h).le)
    have pos {q : ℕ} (hq : q ∈ insert a u) : 0 < q := (hu q hq).1.pos
    have haodd := odd (mem_insert_self a u)
    have eqmem : a ∈ s ↔ a ∈ t :=
      ⟨fun ha => top_in_other hp.1 haodd ha (fun q hq => ⟨bound (hs hq), odd (hs hq)⟩)
        (fun q hq => ⟨pos (ht hq), bound (ht hq)⟩) he,
       fun ha => top_in_other hp.1 haodd ha (fun q hq => ⟨bound (ht hq), odd (ht hq)⟩)
        (fun q hq => ⟨pos (hs hq), bound (hs hq)⟩) he.symm⟩
    have erase_sub (c : Finset ℕ) (hc : c ⊆ insert a u) : c.erase a ⊆ u := by
      intro x hx
      exact (mem_insert.mp (hc (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    by_cases has : a ∈ s
    · have hat := eqmem.mp has
      have fac : ((a : ℚ)+1)/a ≠ 0 := by have := hp.1.pos; positivity
      have split (c : Finset ℕ) (hc : a ∈ c) :
          blockRatio c = (((a : ℚ)+1)/a) * blockRatio (c.erase a) :=
        (Finset.mul_prod_erase c (fun q : ℕ => ((q : ℚ)+1)/q) hc).symm
      rw [split s has, split t hat] at he
      have hrec := ih hsmall (s.erase a) (t.erase a) (erase_sub _ hs) (erase_sub _ ht)
        (mul_left_cancel₀ fac he)
      rw [← insert_erase has, ← insert_erase hat, hrec]
    · have hat : a ∉ t := fun h => has (eqmem.mpr h)
      exact ih hsmall s t (by simpa [has] using erase_sub s hs)
        (by simpa [hat] using erase_sub t ht) he


/-- All the rational block factors have a common denominator. -/
theorem blockRatio_grid {u s : Finset ℕ} (hs : s ⊆ u) (hp : ∀ p ∈ u, 0 < p) :
    ∃ k : ℕ, (∏ p ∈ u, (p : ℚ)) * blockRatio s = k := by
  refine ⟨(∏ p ∈ u \ s, p) * ∏ p ∈ s, (p+1), ?_⟩
  have hden : (∏ p ∈ s, (p : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p h => by exact_mod_cast (hp p (hs h)).ne')
  unfold blockRatio
  rw [prod_div_distrib, ← Finset.prod_sdiff (f := fun p : ℕ => (p : ℚ)) hs]
  push_cast
  field_simp

/-- Any interval of width less than one denominator unit meets at most one
configuration, uniformly after multiplication by the remaining factors. -/
theorem blockRatio_interval_unique {u s t : Finset ℕ}
    (hu : ∀ p ∈ u, p.Prime ∧ 2 < p) (hs : s ⊆ u) (ht : t ⊆ u)
    {a b c : ℚ} (hc : 1 ≤ c) (hw : (∏ p ∈ u, (p : ℚ)) * (b-a) < 1)
    (hsl : a ≤ c * blockRatio s) (hsr : c * blockRatio s ≤ b)
    (htl : a ≤ c * blockRatio t) (htr : c * blockRatio t ≤ b) : s = t := by
  let D : ℚ := ∏ p ∈ u, (p : ℚ)
  have hpos (p : ℕ) (h : p ∈ u) : 0 < p := (hu p h).1.pos
  have hD : 0 < D := Finset.prod_pos fun p h => by exact_mod_cast hpos p h
  obtain ⟨i, hi⟩ := blockRatio_grid hs hpos
  obtain ⟨j, hj⟩ := blockRatio_grid ht hpos
  change D * blockRatio s = i at hi
  change D * blockRatio t = j at hj
  change D * (b-a) < 1 at hw
  have close (x y : ℚ) (hx : c*x ≤ b) (hy : a ≤ c*y) : D*x-D*y < 1 := by
    by_cases hxy : x ≤ y
    · linarith [mul_le_mul_of_nonneg_left hxy hD.le]
    · have hz : 0 ≤ x-y := by linarith
      have hh : x-y ≤ c*x-c*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hz]
      have hxy' : x-y ≤ b-a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hxy' hD.le]
  have hij := close _ _ hsr htl
  have hji := close _ _ htr hsl
  rw [hi,hj] at hij hji
  have hil : i < j+1 := by exact_mod_cast (show (i : ℚ) < (j : ℚ)+1 by linarith)
  have hjl : j < i+1 := by exact_mod_cast (show (j : ℚ) < (i : ℚ)+1 by linarith)
  have hij' : i = j := by omega
  exact blockRatio_injective u hu s t hs ht <|
    mul_left_cancel₀ hD.ne' (hi.trans (hij' ▸ hj.symm))

end A302993Density

namespace A302993Density

open Finset

/-- Even after deleting finitely many primes, the probability of missing
every prime in a suitably chosen block can be made arbitrarily small. -/
theorem exists_prime_block (Y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Finset ℕ, (∀ p ∈ u, p.Prime ∧ Y < p) ∧
      (∏ p ∈ u, (1 - 1/(p : ℝ))) < ε := by
  classical
  let f := {n : ℕ | n.Prime}.indicator (fun n : ℕ => (1 : ℝ) / n)
  have hf (n : ℕ) : 0 ≤ f n := by
    simp only [f, Set.indicator_apply]
    split <;> positivity
  let low := range (Y+1)
  have big : ∃ s : Finset ℕ, (∑ n ∈ low, f n) - Real.log ε < ∑ n ∈ s, f n := by
    by_contra! hn
    exact not_summable_one_div_on_primes (summable_of_sum_le hf hn)
  obtain ⟨s, hsum⟩ := big
  let v := (s ∪ low) \ low
  let u := v.filter Nat.Prime
  have hu (p : ℕ) (hp : p ∈ u) : p.Prime ∧ Y < p := by
    obtain ⟨hv, hprime⟩ := mem_filter.mp hp
    have hn := (mem_sdiff.mp hv).2
    exact ⟨hprime, by simpa only [low, mem_range, not_lt, Nat.succ_le_iff] using hn⟩
  have hsplit : (∑ p ∈ v, f p) + ∑ p ∈ low, f p = ∑ p ∈ s ∪ low, f p :=
    sum_sdiff (f := f) subset_union_right
  have hsub : (∑ p ∈ s, f p) ≤ ∑ p ∈ s ∪ low, f p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ => hf p)
  have heq : (∑ p ∈ u, (1 : ℝ)/p) = ∑ p ∈ v, f p := by
    simp only [u, sum_filter, f, Set.indicator_apply, Set.mem_ofPred_eq]
  have upper : -(∑ p ∈ u, (1 : ℝ)/p) < Real.log ε := by linarith
  refine ⟨u, hu, ?_⟩
  calc
    (∏ p ∈ u, (1 - 1/(p : ℝ))) ≤ ∏ p ∈ u, Real.exp (-(1/(p : ℝ))) :=
      Finset.prod_le_prod (fun p hp => by
        have hl : (1 : ℝ) ≤ p := by exact_mod_cast (hu p hp).1.one_le
        exact sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < p)).mpr hl))
        (fun p _ => Real.one_sub_le_exp_neg _)
    _ = Real.exp (-(∑ p ∈ u, (1 : ℝ)/p)) := by rw [← Real.exp_sum, sum_neg_distrib]
    _ < ε := (Real.exp_lt_exp.mpr upper).trans_eq (Real.exp_log hε)

end A302993Density

/-! The product inequality and reciprocal-square count adapt the elementary
estimates in the merged reduction A302993.R1 by Air-crypto (#175412).
Here the Markov threshold is arbitrary, as required by the Cauchy argument. -/
namespace A302993Density

open Finset

theorem prod_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) (hsmall : ∑ i ∈ s, f i < 1) :
    (∏ i ∈ s, (1 + f i)) * (1 - ∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hsmall
    rw [sum_insert ha, prod_insert ha]
    have hf : 0 ≤ f a := h a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi => h i (mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hs
    have hprod : 0 ≤ ∏ i ∈ s, (1 + f i) :=
      prod_nonneg fun i hi => by linarith [hs i hi]
    have hk : (1 + f a) * (1 - (f a + ∑ i ∈ s, f i)) ≤ 1 - ∑ i ∈ s, f i := by
      nlinarith [mul_nonneg hf hsum, sq_nonneg (f a)]
    calc
      _ = (∏ i ∈ s, (1 + f i)) * ((1 + f a) * (1 - (f a + ∑ i ∈ s, f i))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hk hprod).trans (ih hs (by linarith))

theorem reciprocal_square_sum {L X : ℕ} (hL : 0 < L) :
    ∑ p ∈ Ioc L X, (1 : ℝ) / (p : ℝ)^2 ≤ 1 / (L : ℝ) := by
  by_cases hLX : L ≤ X
  · have ht : ∑ p ∈ Ioc L X, ((1 : ℝ) / ((p : ℝ)-1) - 1/(p : ℝ)) =
        1/(L : ℝ) - 1/(X : ℝ) := by
      induction X, hLX using Nat.le_induction with
      | base => simp
      | succ X hX ih =>
        have he : Ioc L (X+1) = insert (X+1) (Ioc L X) := by
          ext i
          simp only [mem_Ioc, mem_insert]
          omega
        rw [he, sum_insert (by simp), ih]
        push_cast
        ring_nf
    calc
      (∑ p ∈ Ioc L X, (1 : ℝ)/(p : ℝ)^2) ≤
          ∑ p ∈ Ioc L X, ((1 : ℝ) / ((p : ℝ)-1) - 1/(p : ℝ)) :=
        sum_le_sum fun p hp => by
        have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := (mem_Ioc.mp hp).1; omega)
        have hp0 : (0 : ℝ) < p := by linarith
        have hpm : (0 : ℝ) < (p : ℝ)-1 := by linarith
        field_simp
        nlinarith
      _ ≤ _ := by rw [ht]; exact sub_le_self _ (by positivity)
  · have he : Ioc L X = ∅ := by
      ext p
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [he, sum_empty]
    positivity

theorem count_tail {L X : ℕ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ((#((range X).filter fun m => 0 < m ∧
      δ < ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0) : ℕ) : ℝ) ≤
      ((X : ℝ) / L) / δ := by
  classical
  let B := (range X).filter fun m => 0 < m ∧
      δ < ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0
  let S := (range X).filter (fun m => 0 < m)
  let F := fun m : ℕ => ∑ p ∈ Ioc L X, if p ∣ m then (1 : ℝ)/(p : ℝ) else 0
  have hBS : B ⊆ S := fun m hm => mem_filter.mpr
    ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩
  have hseed : (B.card : ℝ) * δ ≤ ∑ m ∈ S, F m := calc
    _ = ∑ _m ∈ B, δ := by simp
    _ ≤ ∑ m ∈ B, F m := sum_le_sum fun m hm => (mem_filter.mp hm).2.2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hBS fun _ _ _ =>
      sum_nonneg fun _ _ => by split <;> positivity
  have hsum : ∑ m ∈ S, F m ≤ (X : ℝ) * (1 / (L : ℝ)) := by
    unfold F
    rw [sum_comm]
    calc
      _ ≤ ∑ p ∈ Ioc L X, (X : ℝ) * (1 / (p : ℝ)^2) := sum_le_sum fun p hp => by
        have hp0 : 0 < p := lt_trans hL (mem_Ioc.mp hp).1
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
        rw [← sum_filter]
        have hcard : #((S.filter fun m => p ∣ m)) ≤ X/p := by
          rw [← Nat.card_multiples' X p]
          apply card_le_card
          intro m hm
          rcases mem_filter.mp hm with ⟨hm, hd⟩
          rcases mem_filter.mp hm with ⟨hm, hpos⟩
          exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm; omega), hpos.ne', hd⟩
        calc
          _ = ((#(S.filter fun m => p ∣ m) : ℕ) : ℝ) * (1/(p : ℝ)) := by simp
          _ ≤ ((X/p : ℕ) : ℝ) * (1/(p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ ((X : ℝ)/(p : ℝ)) * (1/(p : ℝ)) :=
            mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
          _ = _ := by ring
      _ = (X : ℝ) * ∑ p ∈ Ioc L X, 1 / (p : ℝ)^2 := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_square_sum hL) (by positivity)
  change (B.card : ℝ) ≤ _
  apply (le_div_iff₀ hδ).mpr
  simpa only [div_eq_mul_inv, one_mul] using hseed.trans hsum

end A302993Density

namespace A302993Density

open Finset

/-- Odd block primes contributing a factor at valuation exactly one. -/
def chosen (u : Finset ℕ) (e : u → ℕ) : Finset ℕ :=
  (univ.filter fun i : u => e i = 1).map ⟨Subtype.val, Subtype.val_injective⟩

theorem chosen_sub (u : Finset ℕ) (e : u → ℕ) : chosen u e ⊆ u := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := mem_map.mp hp
  exact q.property

theorem mem_chosen_iff {u : Finset ℕ} (p : u) (e : u → ℕ) :
    p.val ∈ chosen u e ↔ e p = 1 := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_map.mp h
    have : q = p := Subtype.ext he
    simpa only [this] using (mem_filter.mp hq).2
  · intro h
    exact mem_map.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem blockRatio_chosen (u : Finset ℕ) (e : u → ℕ) :
    blockRatio (chosen u e) =
      ∏ i : u, if e i = 1 then (((i.val : ℚ) + 1) / i.val) else 1 := by
  rw [blockRatio, chosen, prod_map, prod_filter]
  rfl

theorem capped_config_unique {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime ∧ 2 < p)
    (v w : u → ℕ) (hv : ∀ i, v i ≤ 1) (hw : ∀ i, w i ≤ 1)
    {a b c : ℚ} (hc : 1 ≤ c) (hgap : (∏ p ∈ u, (p : ℚ)) * (b-a) < 1)
    (hvlo : a ≤ c * blockRatio (chosen u v)) (hvhi : c * blockRatio (chosen u v) ≤ b)
    (hwlo : a ≤ c * blockRatio (chosen u w)) (hwhi : c * blockRatio (chosen u w) ≤ b) :
    v = w := by
  have h := blockRatio_interval_unique hu (chosen_sub u v) (chosen_sub u w)
    hc hgap hvlo hvhi hwlo hwhi
  funext i
  have hh : v i = 1 ↔ w i = 1 := by rw [← mem_chosen_iff i, h, mem_chosen_iff]
  have h1 := hv i
  have h2 := hw i
  omega

/-- Sum a weighted finite event when conditioning on the outside coordinates
leaves at most one admissible block tuple. -/
theorem weighted_slices {H T : Type*} [Fintype H] [Fintype T]
    (block : H → ℕ) (outside : T → ℕ) (accept : H → T → Prop) [DecidableRel accept]
    (bound : ℕ) (hun : ∀ h k t, accept h t → accept k t → h = k)
    (hb : ∀ h t, accept h t → block h ≤ bound) :
    (∑ t, ∑ h ∈ univ.filter (fun h => accept h t), block h * outside t) ≤
      bound * ∑ t, outside t := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  by_cases he : ∃ h, accept h t
  · obtain ⟨h, hht⟩ := he
    have hsin : (univ.filter fun k => accept k t) = {h} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hk => hun k h t hk hht, fun hk => hk ▸ hht⟩
    rw [hsin, sum_singleton]
    exact Nat.mul_le_mul_right _ (hb h t hht)
  · have hemp : (univ.filter fun h => accept h t) = ∅ := by
      ext h
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun ht => he ⟨h, ht⟩
    simp [hemp]

end A302993Density

namespace A302993Density

open Finset

noncomputable def term (m p : ℕ) : ℝ := 1 / (p : ℝ) ^ m.factorization p

def kept (m K J : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p ≤ K ∧ m.factorization p < J)

noncomputable def truncRatio (m K J : ℕ) : ℝ := ∏ p ∈ kept m K J, (1 + term m p)
noncomputable def fullRatio (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 + term m p)

theorem term_nonneg (m p : ℕ) : 0 ≤ term m p := by unfold term; positivity

theorem trunc_le_full (m K J : ℕ) : truncRatio m K J ≤ fullRatio m := by
  exact prod_le_prod_of_subset_of_one_le (filter_subset ..)
    (fun p _ => by linarith [term_nonneg m p]) (fun p _ _ => by linarith [term_nonneg m p])

private theorem sum_omitted (m K J X : ℕ) (hm : 0 < m) (hX : m < X) :
    (∑ p ∈ m.primeFactors \ kept m K J, term m p) ≤
      ((K+1 : ℕ) : ℝ) * (1/2^J : ℝ) +
        ∑ p ∈ Ioc K X, if p ∣ m then (1 : ℝ)/p else 0 := by
  classical
  let lost := m.primeFactors \ kept m K J
  let lo := lost.filter (· ≤ K)
  let hi := lost.filter (fun p => ¬ p ≤ K)
  have memP (p : ℕ) (hp : p ∈ lost) : p ∈ m.primeFactors := (mem_sdiff.mp hp).1
  have hlo : (∑ p ∈ lo, term m p) ≤ ((K+1 : ℕ) : ℝ) * (1/2^J : ℝ) := by
    have hcard : lo.card ≤ K+1 := by
      apply (card_le_card (show lo ⊆ range (K+1) from fun p hp =>
        mem_range.mpr (by have := (mem_filter.mp hp).2; omega))).trans
      simp
    calc
      _ ≤ ∑ _p ∈ lo, (1/2^J : ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hlost, hb⟩ := mem_filter.mp hp
        have hfac : J ≤ m.factorization p := by
          by_contra! h
          exact (mem_sdiff.mp hlost).2 (mem_filter.mpr ⟨memP p hlost,hb,h⟩)
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (memP p hlost)).two_le
        apply one_div_le_one_div_of_le (by positivity)
        exact (pow_le_pow_left₀ (by norm_num) h2 _).trans (pow_le_pow_right₀ (by linarith) hfac)
      _ = (lo.card : ℝ) * (1/2^J : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hhi : (∑ p ∈ hi, term m p) ≤ ∑ p ∈ Ioc K X, if p ∣ m then (1 : ℝ)/p else 0 := by
    have hs (p : ℕ) (hp : p ∈ hi) : p ∈ m.primeFactors := memP p (mem_filter.mp hp).1
    have hsub : hi ⊆ Ioc K X := fun p hp => mem_Ioc.mpr
      ⟨by have := (mem_filter.mp hp).2; omega, (Nat.le_of_dvd hm
        (Nat.dvd_of_mem_primeFactors (hs p hp))).trans hX.le⟩
    calc
      _ ≤ ∑ p ∈ hi, if p ∣ m then (1 : ℝ)/p else 0 := by
        apply sum_le_sum
        intro p hp
        rw [if_pos (Nat.dvd_of_mem_primeFactors (hs p hp))]
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hs p hp)).one_le
        have he : 1 ≤ m.factorization p := by
          have hh := hs p hp
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hh
          omega
        exact one_div_le_one_div_of_le (by linarith) (by simpa using pow_le_pow_right₀ hpR he)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by split <;> positivity)
  rw [← sum_filter_add_sum_filter_not lost (fun p => p ≤ K)]
  exact add_le_add hlo hhi

/-- With a small omitted reciprocal sum, a true abundance can only be
misclassified in a narrow band below 2. -/
theorem misclassified_in_band {m K J X : ℕ} (hm : 0 < m) (hX : m < X)
    {δ : ℝ} (hδ : δ < 1)
    (small : ((K+1 : ℕ) : ℝ) * (1/2^J : ℝ) +
      (∑ p ∈ Ioc K X, if p ∣ m then (1 : ℝ)/p else 0) ≤ δ)
    (hab : 2 < fullRatio m) : 2*(1-δ) < truncRatio m K J := by
  let lost := m.primeFactors \ kept m K J
  let P := ∏ p ∈ lost, (1 + term m p)
  have hsum : ∑ p ∈ lost, term m p ≤ δ := (sum_omitted m K J X hm hX).trans small
  have hP : 0 ≤ P := prod_nonneg (fun p _ => by linarith [term_nonneg m p])
  have htr : 0 ≤ truncRatio m K J := prod_nonneg (fun p _ => by linarith [term_nonneg m p])
  have hbd : P*(1-δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hsum 1) hP).trans
      (prod_bound lost (term m) (fun p _ => term_nonneg m p) (hsum.trans_lt hδ))
  have hfull : P * truncRatio m K J = fullRatio m :=
    prod_sdiff (f := fun p => 1 + term m p) (filter_subset ..)
  calc
    _ < fullRatio m * (1-δ) := mul_lt_mul_of_pos_right hab (by linarith)
    _ = (P*(1-δ))*truncRatio m K J := by rw [← hfull]; ring
    _ ≤ truncRatio m K J := (mul_le_mul_of_nonneg_right hbd htr).trans_eq (one_mul _)

end A302993Density

namespace A302993Density

open scoped Classical

open Finset

/-- A union bound for block primes of valuation at least two. Zero is
excluded so that every square contributes at most X divided by its value. -/
theorem squareful_count {K X : ℕ} (hK : 0 < K) (u : Finset ℕ) (hu : ∀ p ∈ u, K < p) :
    (((range X).filter (fun m => 0 < m ∧ ∃ p ∈ u, p^2 ∣ m)).card : ℝ) ≤ X / (K : ℝ) := by
  classical
  let U := u.filter (· ≤ X)
  let divs (p : ℕ) := (range X).filter (fun m => 0 < m ∧ p^2 ∣ m)
  have hs : ((range X).filter (fun m => 0 < m ∧ ∃ p ∈ u, p^2 ∣ m)) ⊆ U.biUnion divs := by
    intro m hm
    obtain ⟨hmX, hmpos, p, hp, hd⟩ := mem_filter.mp hm
    have hpX : p ≤ X := by
      have hd' : p ∣ p^2 := ⟨p, by ring⟩
      exact (Nat.le_of_dvd hmpos (hd'.trans hd)).trans (mem_range.mp hmX).le
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,hpX⟩, mem_filter.mpr ⟨hmX, hmpos, hd⟩⟩
  have hsize (p : ℕ) : (divs p).card ≤ X / p^2 := by
    rw [← Nat.card_multiples' X (p^2)]
    apply card_le_card
    intro m hm
    obtain ⟨hmX,hmpos,hd⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hmX; omega),hmpos.ne',hd⟩
  have hI : U ⊆ Ioc K X := fun p hp => mem_Ioc.mpr ⟨hu p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  calc
    _ ≤ ((∑ p ∈ U, (divs p).card : ℕ) : ℝ) := by exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ p ∈ U, ((X : ℝ)/(p : ℝ)^2) := by
      push_cast
      apply sum_le_sum
      intro p _
      have hd := Nat.cast_div_le (α := ℝ) (m := X) (n := p^2)
      have he : ((p^2 : ℕ) : ℝ) = (p : ℝ)^2 := Nat.cast_pow p 2
      calc
        _ ≤ ((X / p^2 : ℕ) : ℝ) := by exact_mod_cast hsize p
        _ ≤ (X : ℝ)/((p^2 : ℕ) : ℝ) := hd
        _ = _ := by rw [he]
    _ = (X : ℝ) * ∑ p ∈ U, (1 : ℝ)/(p : ℝ)^2 := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ (X : ℝ) * (1/(K : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hI (fun p _ _ => by positivity)).trans
        (reciprocal_square_sum hK)
    _ = _ := by ring

end A302993Density

namespace A302993Density

open scoped Classical

open Finset A302993CRT

/-- Split a weighted count by the outside tuple before applying the unique-slice bound. -/
theorem split_weight {H T E : Type*} [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (w : (H ⊕ T) → E → ℕ) (Q : (H → E) → (T → E) → Prop) [DecidableRel Q] :
    (∑ v : (H ⊕ T) → E, if Q (fun i => v (.inl i)) (fun j => v (.inr j))
      then ∏ i, w i (v i) else 0) =
    ∑ t : T → E, ∑ h ∈ univ.filter (fun h : H → E => Q h t),
      (∏ i, w (.inl i) (h i)) * (∏ j, w (.inr j) (t j)) := by
  classical
  rw [← (Equiv.sumPiEquivProdPi (fun _ : H ⊕ T => E)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_filter]
  apply sum_congr rfl
  intro h _
  simp [Equiv.sumPiEquivProdPi, Fintype.prod_sum_type]

def blockGood {u : Finset ℕ} {T : Type*} {J : ℕ}
    (scale : (T → Fin (J+1)) → ℚ) (a b : ℚ) (h : u → Fin (J+1)) (t : T → Fin (J+1)) :
    Prop := (∀ i, (h i).val ≤ 1) ∧
      a ≤ scale t * blockRatio (chosen u (fun i => (h i).val)) ∧
      scale t * blockRatio (chosen u (fun i => (h i).val)) ≤ b

/-- A squarefree band has at most the mass of a single, maximal prime-block
configuration for each tuple of outside valuations. -/
theorem band_mass {u : Finset ℕ} (hu : ∀ p ∈ u, p.Prime ∧ 2 < p)
    {T : Type*} [Fintype T] [DecidableEq T] (q : T → ℕ) (hq : ∀ t, (q t).Prime)
    (hd : Function.Injective q) {J : ℕ} (hJ : 2 ≤ J) (scale : (T → Fin (J+1)) → ℚ)
    (hs : ∀ t, 1 ≤ scale t) (a b : ℚ) (hgap : (∏ p ∈ u, (p : ℚ)) * (b-a) < 1) :
    (∑ v : (u ⊕ T) → Fin (J+1),
      if blockGood scale a b (fun i => v (.inl i)) (fun j => v (.inr j))
      then ∏ i, stateCount (Sum.elim Subtype.val q i) J (v i).val else 0) ≤
    (∏ i : u, (i.val-1) * i.val ^ (J-1)) * ∏ t, q t ^ J := by
  classical
  let wt := fun (i : u ⊕ T) (e : Fin (J+1)) =>
    stateCount (Sum.elim Subtype.val q i) J e.val
  have hun (h k : u → Fin (J+1)) (t : T → Fin (J+1))
      (hh : blockGood scale a b h t) (hk : blockGood scale a b k t) : h = k := by
    have he := capped_config_unique hu (fun i => (h i).val) (fun i => (k i).val)
      hh.1 hk.1 (hs t) hgap hh.2.1 hh.2.2 hk.2.1 hk.2.2
    exact funext fun i => Fin.ext (congrFun he i)
  have hb (h : u → Fin (J+1)) (t : T → Fin (J+1)) (hh : blockGood scale a b h t) :
      (∏ i : u, wt (.inl i) (h i)) ≤ ∏ i : u, (i.val-1)*i.val^(J-1) := by
    apply Finset.prod_le_prod'
    intro i _
    have he := hh.1 i
    change stateCount i.val J (h i).val ≤ _
    rw [stateCount, if_pos (by omega)]
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (hu i.val i.property).1.pos (by omega)
  rw [show (∑ v : (u ⊕ T) → Fin (J+1),
      if blockGood scale a b (fun i => v (.inl i)) (fun j => v (.inr j))
      then ∏ i, stateCount (Sum.elim Subtype.val q i) J (v i).val else 0) = _ from
    split_weight wt (blockGood scale a b)]
  calc
    _ ≤ (∏ i : u, (i.val-1) * i.val ^ (J-1)) * ∑ t : T → Fin (J+1), ∏ j, wt (.inr j) (t j) :=
      weighted_slices (fun h : u → Fin (J+1) => ∏ i, wt (.inl i) (h i))
        (fun t : T → Fin (J+1) => ∏ j, wt (.inr j) (t j)) (blockGood scale a b)
        _ hun hb
    _ = _ := congrArg ((∏ i : u, (i.val-1) * i.val ^ (J-1)) * ·)
      (total_weight q (fun _ => J) hq hd)

end A302993Density

namespace A302993Density

open Finset A302993CRT

/-- A factor at a positive exponent below the chosen cap. -/
def localRatio (p J e : ℕ) : ℚ := if 0 < e ∧ e < J then 1 + 1/(p : ℚ)^e else 1

theorem localRatio_one_le (p J e : ℕ) : 1 ≤ localRatio p J e := by
  unfold localRatio
  split
  · apply le_add_of_nonneg_right
    positivity
  · rfl

theorem localRatio_capped (p J m : ℕ) :
    localRatio p J (cappedVal p J m).val = localRatio p J (m.factorization p) := by
  by_cases hm : m = 0
  · subst m
    simp [localRatio, cappedVal]
  · by_cases he : m.factorization p < J
    · simp [cappedVal, hm, min_eq_right he.le]
    · simp [localRatio, cappedVal, hm, min_eq_left (Nat.le_of_not_gt he), he]

/-- Express the product in the comparison estimate entirely in periodic coordinates. -/
theorem truncRatio_coords (m K J : ℕ) :
    truncRatio m K J =
      ((∏ p ∈ Nat.primesBelow (K+1), localRatio p J (cappedVal p J m).val : ℚ) : ℝ) := by
  classical
  push_cast
  unfold truncRatio
  apply prod_subset_one_on_sdiff
  · intro p hp
    have hm := mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hm.1⟩
  · intro p hp
    obtain ⟨hall, habs⟩ := mem_sdiff.mp hp
    have hb := Nat.mem_primesBelow.mp hall
    have hand : ¬(0 < m.factorization p ∧ m.factorization p < J) := by
      rintro ⟨hpos,hJ⟩
      apply habs
      apply mem_filter.mpr
      refine ⟨?_,by omega,hJ⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    rw [localRatio_capped, localRatio, if_neg hand]
    simp
  · intro p hp
    obtain ⟨hm, _, hJ⟩ := mem_filter.mp hp
    have hpos : 0 < m.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
      omega
    rw [localRatio_capped,localRatio, if_pos ⟨hpos,hJ⟩]
    push_cast
    rfl

/-- The product of the off-block factors, which never shortens a gap. -/
def outsideScale {T : Type*} [Fintype T] (q : T → ℕ) (J : ℕ) (v : T → Fin (J+1)) : ℚ :=
  ∏ i, localRatio (q i) J (v i).val

theorem outsideScale_one_le {T : Type*} [Fintype T] (q : T → ℕ) (J : ℕ)
    (v : T → Fin (J+1)) : 1 ≤ outsideScale q J v :=
  Finset.one_le_prod (fun i _ => localRatio_one_le (q i) J (v i).val)

end A302993Density

namespace A302993Density

open Finset A302993CRT

/-- A finite periodic approximation with a distinguished block of odd primes. -/
structure Frame where
  block : Finset ℕ
  K : ℕ
  J : ℕ
  blockPrimes : ∀ p ∈ block, p.Prime ∧ 2 < p
  bounded : block ⊆ Nat.primesBelow (K+1)
  capTwo : 2 ≤ J

namespace Frame
variable (c : Frame)

def rest : Finset ℕ := Nat.primesBelow (c.K+1) \ c.block
abbrev Idx := c.block ⊕ c.rest
def p : c.Idx → ℕ := Sum.elim Subtype.val Subtype.val
def M : ℕ := ∏ i : c.Idx, c.p i ^ c.J
def val (n : ℕ) (i : c.Idx) : Fin (c.J+1) := cappedVal (c.p i) c.J n
def factor (v : c.Idx → Fin (c.J+1)) : ℚ := ∏ i, localRatio (c.p i) c.J (v i).val
def proxy (n : ℕ) : ℚ := c.factor (c.val n)

theorem prime (i : c.Idx) : (c.p i).Prime := by
  cases i with
  | inl i => exact (c.blockPrimes i.val i.property).1
  | inr i => exact Nat.prime_of_mem_primesBelow (mem_sdiff.mp i.property).1

theorem inj : Function.Injective c.p := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr y =>
      change x.val = y.val at h
      exact False.elim ((mem_sdiff.mp y.property).2 (h ▸ x.property))
  | inr x =>
    cases y with
    | inl y =>
      change x.val = y.val at h
      exact False.elim ((mem_sdiff.mp x.property).2 (h.symm ▸ y.property))
    | inr y => exact congrArg Sum.inr (Subtype.ext h)

theorem modpos : 0 < c.M := prod_pos fun i _ => pow_pos (c.prime i).pos _

theorem coords_mod (n : ℕ) : c.val (n % c.M) = c.val n := by
  funext i
  exact cappedVal_mod (c.prime i) (dvd_prod_of_mem (fun j : c.Idx => c.p j ^ c.J) (mem_univ i)) n

theorem proxy_eq (n : ℕ) : (c.proxy n : ℝ) = truncRatio n c.K c.J := by
  rw [truncRatio_coords]
  congr 1
  unfold proxy factor val
  rw [Fintype.prod_sum_type]
  change (∏ i : c.block, localRatio i.val c.J (cappedVal i.val c.J n).val) *
      (∏ i : c.rest, localRatio i.val c.J (cappedVal i.val c.J n).val) = _
  let g (p : ℕ) := localRatio p c.J (cappedVal p c.J n).val
  rw [Finset.prod_coe_sort c.block g, Finset.prod_coe_sort c.rest g, mul_comm]
  exact prod_sdiff c.bounded

def outs := outsideScale (T := c.rest) Subtype.val c.J

def bandAt (a b : ℚ) (v : c.Idx → Fin (c.J+1)) : Prop :=
  blockGood c.outs a b (fun i => v (.inl i)) (fun t => v (.inr t))

theorem squarefree_band {a b : ℚ} {n : ℕ}
    (hsq : ∀ p ∈ c.block, ¬ p^2 ∣ n) (hl : a ≤ c.proxy n) (hh : c.proxy n ≤ b) :
    c.bandAt a b (c.val n) := by
  have hv (i : c.block) : (c.val n (.inl i)).val ≤ 1 := by
    by_contra! h
    exact hsq i.val i.property ((cappedVal_dvd_iff (c.blockPrimes i.val i.property).1 c.capTwo n).mp h)
  have hf (i : c.block) : localRatio i.val c.J (c.val n (.inl i)).val =
      if (c.val n (.inl i)).val = 1 then (((i.val : ℚ)+1)/i.val) else 1 := by
    have h := hv i
    have he : (c.val n (.inl i)).val = 0 ∨ (c.val n (.inl i)).val = 1 := by omega
    rcases he with he | he
    · simp [he, localRatio]
    · have hp : (0 : ℚ) < i.val := by exact_mod_cast (c.blockPrimes i.val i.property).1.pos
      simp only [he, localRatio, Nat.zero_lt_one, Nat.lt_of_lt_of_le (by decide : 1 < 2) c.capTwo,
        and_self, if_true, pow_one]
      field_simp
  have split' : c.proxy n = c.outs (fun t => c.val n (.inr t)) *
      blockRatio (chosen c.block (fun i => (c.val n (.inl i)).val)) := by
    unfold proxy factor outs outsideScale
    rw [Fintype.prod_sum_type, blockRatio_chosen, mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => hf i)
  exact ⟨hv, split' ▸ hl, split' ▸ hh⟩

open scoped Classical in
theorem band_card {a b : ℚ} (hg : (∏ p ∈ c.block, (p : ℚ))*(b-a) < 1) :
    ((range c.M).filter (fun n => c.bandAt a b (c.val n))).card ≤
      (∏ i : c.block, (i.val-1)*i.val^(c.J-1)) * ∏ j : c.rest, j.val^c.J := by
  classical
  rw [show ((range c.M).filter (fun n => c.bandAt a b (c.val n))).card = _ from
    card_good_range c.p (fun _ => c.J) c.prime c.inj (c.bandAt a b), sum_filter]
  exact band_mass c.blockPrimes (fun j : c.rest => j.val)
    (fun j => c.prime (.inr j)) Subtype.val_injective c.capTwo c.outs
    (outsideScale_one_le _ _) a b hg

end Frame
end A302993Density

namespace A302993Density

open Finset A302993CRT Filter

namespace Frame

open scoped Classical in
theorem band_density_le (c : Frame) {a b : ℚ} (hg : (∏ p ∈ c.block, (p : ℚ)) * (b-a) < 1) :
    (((range c.M).filter (fun n => c.bandAt a b (c.val n))).card : ℝ)/c.M ≤
      ∏ p ∈ c.block, (1-1/(p : ℝ)) := by
  classical
  have hM : c.M = (∏ i : c.block, i.val^c.J) * ∏ j : c.rest, j.val^c.J := by
    unfold M
    rw [Fintype.prod_sum_type]
    rfl
  have hone : ∀ i : c.block, (((i.val-1) * i.val^(c.J-1) : ℕ) : ℝ) =
      (1-1/(i.val : ℝ)) * (i.val : ℝ)^c.J := by
    intro i
    have hpos : (0 : ℝ) < i.val := by exact_mod_cast (c.blockPrimes i.val i.property).1.pos
    have hp : 1 ≤ i.val := (c.blockPrimes i.val i.property).1.one_le
    have hj : (i.val : ℝ)^c.J = (i.val : ℝ)^(c.J-1) * i.val := by
      rw [← pow_succ]
      congr 1
      have := c.capTwo
      omega
    rw [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one, Nat.cast_pow, hj]
    field_simp
  apply (div_le_iff₀ (show 0 < (c.M : ℝ) by exact_mod_cast c.modpos)).mpr
  calc
    _ ≤ (((∏ i : c.block, (i.val-1)*i.val^(c.J-1)) * ∏ j : c.rest, j.val^c.J : ℕ) : ℝ) := by
      exact_mod_cast c.band_card hg
    _ = _ := by
      rw [hM, Nat.cast_mul, Nat.cast_mul]
      rw [Nat.cast_prod, Nat.cast_prod, Nat.cast_prod]
      simp_rw [hone]
      rw [Finset.prod_mul_distrib, ← mul_assoc,
        Finset.prod_coe_sort c.block (fun p : ℕ => (1-1/(p : ℝ)))]
      simp only [Nat.cast_pow]

theorem modBand (c : Frame) (a b : ℚ) (n : ℕ) :
    c.bandAt a b (c.val (n % c.M)) ↔ c.bandAt a b (c.val n) := by rw [c.coords_mod]

theorem modProxy (c : Frame) (n : ℕ) : c.proxy (n % c.M) = c.proxy n := by
  unfold proxy
  rw [c.coords_mod]

end Frame
end A302993Density

open Filter Finset Topology

namespace A302993Density

/-- Every integer counted by the original predicate maps to its residue and block number. -/
theorem count_le_blocks (good residue : ℕ → Prop) [DecidablePred good] [DecidablePred residue]
    {M X : ℕ} (hgood : ∀ a, good a → residue (a % M)) (hm : 0 < M) :
    ((range X).filter good).card ≤ ((range M).filter residue).card * (X / M + 1) := by
  let pair : ℕ → ℕ × ℕ := fun a => (a % M, a / M)
  rw [← card_range (X / M + 1), ← card_product]
  apply card_le_card_of_injOn pair
  · intro a ha
    obtain ⟨haX, hg⟩ := mem_filter.mp ha
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), hgood _ hg⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp haX).le))⟩
  · intro a _ b _ h
    have hm' : a % M = b % M := congrArg Prod.fst h
    have hd : a / M = b / M := congrArg Prod.snd h
    calc
      a = a % M + M * (a / M) := (Nat.mod_add_div a M).symm
      _ = b % M + M * (b / M) := by rw [hm', hd]
      _ = b := Nat.mod_add_div b M

theorem exists_limit_of_approximation (u : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ᶠ n in atTop, |u n - d| ≤ ε) :
    ∃ d : ℝ, Tendsto u atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  refine ⟨N, fun m hm n hn => ?_⟩
  have htri := dist_triangle (u m) d (u n)
  rw [dist_comm d (u n)] at htri
  simp only [Real.dist_eq] at htri ⊢
  linarith [hN m hm, hN n hn]

/-- The incomplete final period contributes at most M/X to the observed proportion. -/
theorem periodic_proportion_error (P : ℕ → Prop) [DecidablePred P] {M X : ℕ}
    (hm : 0 < M) (hx : 0 < X) (hp : ∀ a, P (a % M) ↔ P a) :
    |(((range X).filter P).card : ℝ) / X - (((range M).filter P).card : ℝ) / M| ≤
      (M : ℝ) / X := by
  classical
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  have bound (Q : ℕ → Prop) [DecidablePred Q] (hq : ∀ a, Q a → Q (a % M)) :
      (((range X).filter Q).card : ℝ) / X ≤ (((range M).filter Q).card : ℝ) / M + M / (X : ℝ) := by
    let A : ℕ := ((range M).filter Q).card
    have ha : (A : ℝ) ≤ M := by
      exact_mod_cast ((card_filter_le (range M) Q).trans (card_range M).le)
    have hcount : (((range X).filter Q).card : ℝ) ≤ (A : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by
      exact_mod_cast count_le_blocks Q Q (X := X) hq hm
    have hd : (((X / M : ℕ) : ℝ)) ≤ (X : ℝ) / M := Nat.cast_div_le
    apply (div_le_iff₀ hx').mpr
    calc
      _ ≤ (A : ℝ) * (((X / M : ℕ) : ℝ) + 1) := hcount
      _ ≤ (A : ℝ) * ((X : ℝ) / M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (A : ℝ) / M * X + A := by ring
      _ ≤ (A : ℝ) / M * X + M := by linarith
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hx'.ne']
  have hi := bound P (fun a => (hp a).mpr)
  have lo := bound (fun a => ¬ P a) (fun a hh hm' => hh ((hp a).mp hm'))
  have split (T : ℕ) :
      (((range T).filter P).card : ℝ) + (((range T).filter fun a => ¬ P a).card : ℝ) = T := by
    exact_mod_cast ((range T).card_filter_add_card_filter_not P).trans (card_range T)
  have complement (T : ℕ) (ht : 0 < T) :
      (((range T).filter P).card : ℝ) / T + (((range T).filter fun a => ¬ P a).card : ℝ) / T = 1 := by
    rw [← add_div, split T, div_self (show (T : ℝ) ≠ 0 by exact_mod_cast ht.ne')]
  rw [abs_le]
  exact ⟨by linarith [complement X hx, complement M hm], by linarith⟩


/-- Count every accepted input outside the periodic lower approximation in the exceptional set. -/
theorem proportion_diff_le_exceptions (X : ℕ) (A P : ℕ → Prop)
    [DecidablePred A] [DecidablePred P] (E : Finset ℕ)
    (hpa : ∀ m < X, P m → A m)
    (hap : ∀ m < X, A m → P m ∨ m ∈ E) :
    |(((range X).filter A).card : ℝ) / X - (((range X).filter P).card : ℝ) / X| ≤
      (E.card : ℝ) / X := by
  have hlo : ((range X).filter P) ⊆ ((range X).filter A) := by
    intro m hm
    obtain ⟨hr, h⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hr, hpa m (mem_range.mp hr) h⟩
  have hhi : ((range X).filter A) ⊆ ((range X).filter P) ∪ E := by
    intro m hm
    obtain ⟨hr, h⟩ := mem_filter.mp hm
    rcases hap m (mem_range.mp hr) h with h | he
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_right _ he
  have h1 : (((range X).filter P).card : ℝ) ≤ ((range X).filter A).card := by
    exact_mod_cast card_le_card hlo
  have h2 : (((range X).filter A).card : ℝ) ≤ ((range X).filter P).card + (E.card : ℝ) := by
    exact_mod_cast (card_le_card hhi).trans (card_union_le _ _)
  rw [← sub_div, abs_div, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (Nat.cast_nonneg X)]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg X)

end A302993Density

namespace A302993Density

open Finset

theorem choose_windows {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : ℕ) (S : Finset ℕ) (K J : ℕ) (δ : ℚ),
      2 ≤ Y ∧ (∀ p ∈ S, p.Prime ∧ Y < p) ∧ (∀ p ∈ S, p ≤ K) ∧
      0 < K ∧ 2 ≤ J ∧ 0 < δ ∧ δ < 1 ∧
      ((∏ p ∈ S, p : ℕ) : ℚ) * (2 - 2 * (1 - δ)) < 1 ∧
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) < ε ∧
      1 / (Y : ℝ) < ε ∧ 2 / ((K : ℝ) * (δ : ℝ)) < ε ∧
      ((K+1 : ℕ) : ℝ) * (1 / 2^J : ℝ) ≤ (δ : ℝ) / 2 := by
  obtain ⟨y, hy⟩ := exists_nat_gt (1 / ε)
  let Y := y + 2
  have hY : 2 ≤ Y := by dsimp [Y]; omega
  have hy' : (1 : ℝ) / ε < Y := hy.trans_le (by exact_mod_cast (show y ≤ Y by dsimp [Y]; omega))
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hsmall : 1 / (Y : ℝ) < ε := by
    apply (div_lt_iff₀ hYpos).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hy'
  obtain ⟨S, hs, hp⟩ := exists_prime_block Y hε
  let D : ℕ := ∏ p ∈ S, p
  let δ : ℚ := 1 / (4 * (D + 1 : ℚ))
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg D
  have hden : (0 : ℚ) < 4 * (D + 1 : ℚ) := by positivity
  have hd : 0 < δ := one_div_pos.mpr hden
  have hd1 : δ < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hgap : (D : ℚ) * (2 - 2 * (1 - δ)) < 1 := by
    dsimp only [δ]
    field_simp
    linarith
  have hdR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hd
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (ε * (δ : ℝ)))
  let K := max (k+1) (S.sup id)
  have hk1 : k+1 ≤ K := le_max_left _ _
  have hk0 : 0 < K := by omega
  have hK : (0 : ℝ) < K := by exact_mod_cast hk0
  have hk' : 2 / (ε * (δ : ℝ)) < K := hk.trans_le (by exact_mod_cast (show k ≤ K by omega))
  have htail : 2 / ((K : ℝ) * (δ : ℝ)) < ε := by
    apply (div_lt_iff₀ (mul_pos hK hdR)).mpr
    have hh := (div_lt_iff₀ (mul_pos hε hdR)).mp hk'
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((((K+1 : ℕ) : ℝ) * 2) / (δ : ℝ))
    (by norm_num : (1 : ℝ) < 2)
  let J := j+2
  have hj' := hj.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show j ≤ J by dsimp [J]; omega))
  have hcap : ((K+1 : ℕ) : ℝ) * (1 / 2^J : ℝ) ≤ (δ : ℝ) / 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^J)).mpr
    have hu := (div_lt_iff₀ hdR).mp hj'
    linarith only [hu, mul_comm ((2:ℝ)^J) (δ : ℝ)]
  refine ⟨Y, S, K, J, δ, hY, hs, ?_, hk0, by dsimp [J]; omega, hd, hd1,
    hgap, hp, hsmall, htail, hcap⟩
  intro p hmem
  exact (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)

end A302993Density

namespace A302993Density

open Finset Filter
open scoped Classical

def abundant' (m : ℕ) : Prop := 2 < fullRatio m

private theorem positive_of_abundant {m : ℕ} (h : abundant' m) : 0 < m := by
  by_contra! hn
  have hz : m = 0 := by omega
  subst m
  norm_num [abundant',fullRatio] at h

/-- Uniform finite-prefix error estimate for a chosen periodic proxy. -/
theorem approximation_error (c : Frame) {Y X : ℕ} (hY : 0 < Y)
    (hYb : ∀ p ∈ c.block, Y < p) (hK : 0 < c.K) (hX : 0 < X)
    {δ : ℚ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hgap : (∏ p ∈ c.block, (p : ℚ)) * (2 - 2*(1-δ)) < 1)
    (hcap : ((c.K+1 : ℕ) : ℝ) * (1/2^c.J : ℝ) ≤ (δ : ℝ)/2) :
    |(((range X).filter abundant').card : ℝ)/X -
     (((range c.M).filter (fun n => 2 < c.proxy n)).card : ℝ)/c.M| ≤
        2/((c.K : ℝ)*(δ : ℝ)) + 1/(Y : ℝ) +
        (∏ p ∈ c.block, (1-1/(p : ℝ))) + 2*(c.M : ℝ)/X := by
  classical
  let P (n : ℕ) := 2 < c.proxy n
  let lo := 2*(1-δ)
  let B (n : ℕ) := c.bandAt lo 2 (c.val n)
  let band := (range X).filter B
  let sq := (range X).filter (fun m => 0 < m ∧ ∃ p ∈ c.block, p^2 ∣ m)
  let tailSum (m : ℕ) := ∑ p ∈ Ioc c.K X, if p ∣ m then (1 : ℝ)/p else 0
  let tail := (range X).filter (fun m => 0 < m ∧ (δ : ℝ)/2 < tailSum m)
  have dpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hz : 0 < (X : ℝ) := by exact_mod_cast hX
  have lower : ∀ m < X, P m → abundant' m := by
    intro m _ hp
    have hh : (2 : ℝ) < (c.proxy m : ℝ) := by exact_mod_cast hp
    rw [c.proxy_eq] at hh
    exact hh.trans_le (trunc_le_full ..)
  have covers : ∀ m < X, abundant' m → P m ∨ m ∈ (tail ∪ sq) ∪ band := by
    intro m hm ha
    by_cases hp : P m
    · exact Or.inl hp
    right
    have hr : m ∈ range X := mem_range.mpr hm
    have hm0 := positive_of_abundant ha
    by_cases ht : (δ : ℝ)/2 < tailSum m
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,hm0,ht⟩))
    by_cases hs : ∃ p ∈ c.block, p^2 ∣ m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,hm0,hs⟩))
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hr, c.squarefree_band (fun p hpb hdiv => hs ⟨p,hpb,hdiv⟩) ?_ (le_of_not_gt hp)⟩
    have hl := misclassified_in_band (m := m) (K := c.K) (J := c.J) hm0 hm
      (by exact_mod_cast hδ1 : (δ : ℝ) < 1) (by change _ + tailSum m ≤ _; linarith) ha
    rw [← c.proxy_eq] at hl
    change 2*(1-δ) ≤ c.proxy m
    exact_mod_cast hl.le
  have diff := proportion_diff_le_exceptions X abundant' P ((tail ∪ sq) ∪ band) lower covers
  have hcnt : ((((tail ∪ sq) ∪ band).card : ℕ) : ℝ) ≤
      (tail.card : ℝ) + (sq.card : ℝ) + (band.card : ℝ) := by
    exact_mod_cast (card_union_le (tail ∪ sq) band).trans
      (Nat.add_le_add_right (card_union_le tail sq) _)
  have htail : (tail.card : ℝ)/X ≤ 2/((c.K : ℝ)*(δ : ℝ)) := by
    apply (div_le_iff₀ hz).mpr
    calc
      _ ≤ ((X : ℝ)/c.K)/((δ : ℝ)/2) := count_tail hK (by positivity)
      _ = _ := by ring
  have hsq : (sq.card : ℝ)/X ≤ 1/(Y : ℝ) := by
    apply (div_le_iff₀ hz).mpr
    calc
      _ ≤ (X : ℝ)/Y := squareful_count hY c.block hYb
      _ = _ := by ring
  have hbper := periodic_proportion_error B c.modpos hX (c.modBand lo 2)
  have hband : (band.card : ℝ)/X ≤ (∏ p ∈ c.block, (1-1/(p : ℝ))) + (c.M : ℝ)/X := by
    have hh := (abs_le.mp hbper).2
    have hd := c.band_density_le hgap
    change _ - (((range c.M).filter (fun n => c.bandAt lo 2 (c.val n))).card : ℝ)/c.M ≤ _ at hh
    change _ ≤ (∏ p ∈ c.block, (1-1/(p : ℝ))) + _
    linarith
  have hP := periodic_proportion_error P c.modpos hX (fun n => by dsimp [P]; rw [c.modProxy])
  have hE := div_le_div_of_nonneg_right hcnt hz.le
  rw [add_div,add_div] at hE
  have htri := abs_sub_le ((((range X).filter abundant').card : ℝ)/X)
    ((((range X).filter P).card : ℝ)/X) ((((range c.M).filter P).card : ℝ)/c.M)
  change |_ - (((range c.M).filter P).card : ℝ)/c.M| ≤ _
  have hh := htri.trans (add_le_add (diff.trans (hE.trans (add_le_add (add_le_add htail hsq) hband))) hP)
  exact hh.trans_eq (by ring)

/-- The decimal cutoff is a subsequence of the same finite-prefix estimates. -/
theorem exists_decimal_limit :
    ∃ d : ℝ, Tendsto (fun n : ℕ => (((range (10^n)).filter abundant').card : ℝ)/(10 : ℝ)^n)
      atTop (nhds d) := by
  classical
  apply exists_limit_of_approximation
  intro ε hε
  obtain ⟨Y,S,K,J,δ,hY,hs,hb,hK,hJ,hδ,hδ1,hg,hp,hy,ht,hcap⟩ :=
    choose_windows (show 0 < ε/5 by positivity)
  let c : Frame := ⟨S,K,J,fun p hp => ⟨(hs p hp).1,by have := (hs p hp).2; omega⟩,
    fun p hp => Nat.mem_primesBelow.mpr ⟨by have := hb p hp; omega,(hs p hp).1⟩, hJ⟩
  refine ⟨(((range c.M).filter (fun n => 2 < c.proxy n)).card : ℝ)/c.M, ?_⟩
  have htend : Tendsto (fun n : ℕ => (10 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [htend.eventually (eventually_ge_atTop ((2*(c.M : ℝ))/(ε/5)))] with n hn
  have hpow : 0 < (10 : ℝ)^n := by positivity
  have hrem : 2*(c.M : ℝ)/(10 : ℝ)^n ≤ ε/5 := by
    apply (div_le_iff₀ hpow).mpr
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < ε/5)).mp hn
  have hg' : (∏ p ∈ c.block, (p : ℚ)) * (2-2*(1-δ)) < 1 := by
    simpa only [Nat.cast_prod] using hg
  have h := approximation_error c (X := 10^n) (by omega : 0 < Y) (fun p h => (hs p h).2)
    hK (by positivity) hδ hδ1 hg' hcap
  push_cast at h
  change |_ - _| ≤ ε
  change _ ≤ 2/((K : ℝ)*(δ : ℝ)) + 1/(Y : ℝ) + (∏ p ∈ S, (1-1/(p : ℝ))) +
    2*(c.M : ℝ)/(10 : ℝ)^n at h
  linarith

end A302993Density

open Finset
open scoped BigOperators

-- A unitary divisor keeps the full prime power at each selected prime.
private def restrictedFactorization (m : ℕ) (s : Finset ℕ) : ℕ →₀ ℕ :=
  m.factorization.filter (· ∈ s)

private theorem restrictedFactorization_le (m : ℕ) (s : Finset ℕ) :
    restrictedFactorization m s ≤ m.factorization := by
  intro p
  simp only [restrictedFactorization, Finsupp.filter_apply]
  split <;> simp

private def divisorFromSubset (m : ℕ) (s : Finset ℕ) : ℕ :=
  (restrictedFactorization m s).prod (· ^ ·)

private theorem factorization_divisorFromSubset (m : ℕ) (s : Finset ℕ) :
    (divisorFromSubset m s).factorization = restrictedFactorization m s :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (restrictedFactorization_le m s)

private theorem primeFactors_divisorFromSubset {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : (divisorFromSubset m s).primeFactors = s := by
  rw [← Nat.support_factorization, factorization_divisorFromSubset, restrictedFactorization,
    Finsupp.support_filter, Nat.support_factorization]
  ext p
  simp only [mem_filter]
  exact ⟨And.right, fun hp ↦ ⟨hs hp, hp⟩⟩

private theorem divisorFromSubset_eq_prod {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : divisorFromSubset m s = ∏ p ∈ s, p ^ m.factorization p := by
  have hsupp : (restrictedFactorization m s).support = s := by
    rw [← factorization_divisorFromSubset, Nat.support_factorization,
      primeFactors_divisorFromSubset hs]
  unfold divisorFromSubset restrictedFactorization at *
  rw [Finsupp.prod_filter_index, hsupp]

private theorem divisorFromSubset_mem {m : ℕ} (hm : m ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) :
    divisorFromSubset m s ∈ m.divisors.filter (fun d => d.Coprime (m / d)) := by
  let d := divisorFromSubset m s
  have hdvd : d ∣ m := Nat.prod_pow_dvd_of_le_factorization (restrictedFactorization_le m s)
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdvd
  have hq : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd)
    (Nat.pos_of_ne_zero hd)).ne'
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm⟩, ?_⟩
  apply (Nat.disjoint_primeFactors hd hq).mp
  rw [primeFactors_divisorFromSubset hs]
  refine disjoint_left.mpr fun p hp hqmem ↦ ?_
  have hzero : (m / d).factorization p = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_divisorFromSubset,
      restrictedFactorization, Finsupp.filter_apply, if_pos hp, tsub_self]
  exact (Finsupp.mem_support_iff.mp hqmem) hzero

private theorem divisorFromSubset_primeFactors {m d : ℕ} (hm : m ≠ 0)
    (hdvd : d ∣ m) (hcop : d.Coprime (m / d)) :
    divisorFromSubset m d.primeFactors = d := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdvd
  have hrestrict : restrictedFactorization m d.primeFactors = d.factorization := by
    ext p
    rw [restrictedFactorization, Finsupp.filter_apply]
    by_cases hp : p ∈ d.primeFactors
    · rw [if_pos hp]
      have hnot : p ∉ (m / d).primeFactors := fun hq ↦
        disjoint_left.mp hcop.disjoint_primeFactors hp hq
      have hzero : (m / d).factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      have heq : m.factorization p = d.factorization p + (m / d).factorization p := by
        rw [← Nat.factorization_mul_apply_of_coprime hcop, Nat.mul_div_cancel' hdvd]
      simpa only [hzero, add_zero] using heq
    · exact (if_neg hp).trans (Finsupp.notMem_support_iff.mp hp).symm
  rw [divisorFromSubset, hrestrict, Nat.prod_factorization_pow_eq_self hd]

private theorem sum_unitary_divisors {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors.filter (fun d => d.Coprime (m / d)), d =
      ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun s _ ↦ divisorFromSubset m s) ?_ ?_ ?_ ?_
  · exact fun s hs ↦ divisorFromSubset_mem hm (mem_powerset.mp hs)
  · intro s hs t ht h
    simpa only [primeFactors_divisorFromSubset (mem_powerset.mp hs),
      primeFactors_divisorFromSubset (mem_powerset.mp ht)] using
      congrArg Nat.primeFactors h
  · intro d hd
    obtain ⟨hdiv, hcop⟩ := mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdiv).1
    exact ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hm),
      divisorFromSubset_primeFactors hm hdvd hcop⟩
  · exact fun s hs ↦ (divisorFromSubset_eq_prod (mem_powerset.mp hs)).symm

private theorem unitary_ratio : OMA.R_oeis_a302993_R1.H1 := by
  intro m hm
  have hfactor : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [OMA.S_oeis_a302993.usigma, sum_unitary_divisors hm.ne']
  push_cast
  rw [hfactor, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [add_div, div_self (pow_ne_zero _ hp0), add_comm]


open A302993Density OMA.S_oeis_a302993

private theorem abundant_count_iff (m : ℕ) : abundant' m ↔ 2*m < usigma m := by
  by_cases hm : m = 0
  · subst m
    norm_num [abundant',fullRatio,usigma]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hr : (usigma m : ℝ) / m = fullRatio m := unitary_ratio m hpos
    change (2 : ℝ) < fullRatio m ↔ _
    rw [← hr, lt_div_iff₀ (show (0 : ℝ) < m by exact_mod_cast hpos)]
    exact_mod_cast Iff.rfl

theorem OMA.solution : OMA.R_oeis_a302993_R1.H2 := by
  classical
  obtain ⟨d,hd⟩ := exists_decimal_limit
  have hcount (n : ℕ) : ((range (10^n)).filter abundant').card = a n := by
    unfold a
    congr 1
    apply filter_congr
    exact fun m _ => abundant_count_iff m
  exact ⟨d, by simpa only [hcount] using hd⟩
