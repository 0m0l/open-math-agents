import OMAStatements.S_oeis_a143109

open MvPolynomial OMA.S_oeis_a143109

namespace OMA.R_oeis_a143109_R1

/-- The D’Angelo–Kos–Riehl sharp degree bound for polynomials with positive support. -/
def H1 : Prop :=
  ∀ r : Bivariate, (∀ m, 0 ≤ r.coeff m) → r.coeff 0 = 0 →
    (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] r = 1) →
    (r.totalDegree : ℤ) ≤ 2 * (r.support.card : ℤ) - 3

/-- An extra monomial does not create a linear relation on a sharp support
outside the standard odd-degree family. This tests only monomials of
positive degree within the original degree bound. -/
def H2 : Prop :=
  ∀ r : Bivariate, (∀ m, 0 ≤ r.coeff m) → r.coeff 0 = 0 →
    (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] r = 1) →
    (r.totalDegree : ℤ) = 2 * (r.support.card : ℤ) - 3 →
    (∃ m ∈ r.support,
      ¬ ((m 0 = 0 ∧ m 1 = r.totalDegree) ∨
        (Odd (m 0) ∧ m 0 + 2 * m 1 = r.totalDegree))) →
    ∀ extra : Fin 2 →₀ ℕ, extra ∉ r.support → extra ≠ 0 →
      extra 0 + extra 1 ≤ r.totalDegree →
      ∀ q : Bivariate, q.support ⊆ insert extra r.support →
        (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] q = 0) → q = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143109.main := by
  intro hDegree hIndependent
  classical
  let candidates (n : ℕ) : Set Bivariate :=
    {p | (∀ m, 0 ≤ p.coeff m) ∧ p.coeff 0 = 0 ∧
      p.support.card = n ∧ (p.totalDegree : ℤ) = 2 * (n : ℤ) - 5 ∧
      ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] p = 1}

  let boundedMonomials (d : ℕ) : Finset (Fin 2 →₀ ℕ) :=
    Finset.univ.image fun f : Fin 2 → Fin (d+1) =>
      Finsupp.equivFunOnFinite.symm (fun i => (f i).val)

  have support_subset_bounded {p : Bivariate} {d : ℕ} (hd : p.totalDegree ≤ d) :
      p.support ⊆ boundedMonomials d := by
    classical
    intro m hm
    have hsum := (le_totalDegree hm).trans hd
    have hexp (i : Fin 2) : m i ≤ d := by
      by_cases hi : m i = 0
      · simp [hi]
      have h := Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
      exact h.trans hsum
    exact Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hexp i)⟩,
      Finset.mem_univ _, Finsupp.equivFunOnFinite.symm_apply_apply m⟩

  let blend (p q : Bivariate) (t : ℝ) : Bivariate :=
    C (1-t) * p + C t * q

  have coeff_blend (p q : Bivariate) (t : ℝ) (m : Fin 2 →₀ ℕ) :
      (blend p q t).coeff m = (1-t) * p.coeff m + t * q.coeff m := by
    simp only [blend, coeff_add, coeff_C_mul]

  let normalizes (p : Bivariate) : Prop :=
    (∀ m, 0 ≤ p.coeff m) ∧ p.coeff 0 = 0 ∧
      ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] p = 1

  have normalizes_of_candidate {p : Bivariate} {n : ℕ} (hp : p ∈ candidates n) :
      normalizes p := ⟨hp.1, hp.2.1, hp.2.2.2.2⟩

  have exists_decreasing_coeff {p q : Bivariate}
      (hp : normalizes p) (hq : normalizes q) (hs : p.support = q.support)
      (hne : p ≠ q) : ∃ m ∈ p.support, q.coeff m < p.coeff m := by
    classical
    by_contra! h
    have hstrict : ∃ m ∈ p.support, p.coeff m < q.coeff m := by
      by_contra! h'
      apply hne
      apply MvPolynomial.ext_iff.mpr
      intro m
      by_cases hm : m ∈ p.support
      · exact le_antisymm (h m hm) (h' m hm)
      · have hq' : m ∉ q.support := hs ▸ hm
        simp only [notMem_support_iff.mp hm, notMem_support_iff.mp hq']
    let v : Fin 2 → ℝ := ![1/2, 1/2]
    have hv (i : Fin 2) : 0 < v i := by fin_cases i <;> norm_num [v]
    have hprod (m : Fin 2 →₀ ℕ) : 0 < ∏ i, v i ^ m i :=
      Finset.prod_pos fun i _ => pow_pos (hv i) _
    have hlt : MvPolynomial.eval v p < MvPolynomial.eval v q := by
      rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← hs]
      apply Finset.sum_lt_sum
      · exact fun m hm => mul_le_mul_of_nonneg_right (h m hm) (hprod m).le
      · obtain ⟨m,hm,hpm⟩ := hstrict
        exact ⟨m,hm,mul_lt_mul_of_pos_right hpm (hprod m)⟩
    have he (r : Bivariate) (hr : normalizes r) : MvPolynomial.eval v r = 1 :=
      hr.2.2 _ _ (by norm_num)
    rw [he p hp, he q hq] at hlt
    exact (lt_irrefl _ hlt)

  have drop_support_preserving_degree {p q : Bivariate} {head : Fin 2 →₀ ℕ}
      (hp : normalizes p) (hq : normalizes q) (hs : p.support = q.support) (hne : p ≠ q)
      (hhead : head ∈ p.support) (hd : (head.sum fun _ e => e) = p.totalDegree)
      (hlead : p.coeff head ≤ q.coeff head) :
      ∃ r : Bivariate, normalizes r ∧ r.totalDegree = p.totalDegree ∧ r.support ⊂ p.support := by
    classical
    let decreasing := p.support.filter fun m => q.coeff m < p.coeff m
    let time := fun m => p.coeff m / (p.coeff m - q.coeff m)
    obtain ⟨first, hfirst, hmin⟩ := Finset.exists_min_image decreasing time (by
      obtain ⟨m, hm, hdec⟩ := exists_decreasing_coeff hp hq hs hne
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hdec⟩⟩)
    have hfirst' := Finset.mem_filter.mp hfirst
    have ht : 0 < time first := div_pos (lt_of_le_of_ne (hp.1 first)
      (mem_support_iff.mp hfirst'.1).symm) (sub_pos.mpr hfirst'.2)
    let r := blend p q (time first)
    have hc (m : Fin 2 →₀ ℕ) : r.coeff m = p.coeff m + time first * (q.coeff m - p.coeff m) := by
      rw [show r = blend p q (time first) by rfl, coeff_blend]
      ring
    have hzero (m : Fin 2 →₀ ℕ) (hm : m ∉ p.support) : r.coeff m = 0 := by
      have hq' : m ∉ q.support := hs ▸ hm
      simp [hc, notMem_support_iff.mp hm, notMem_support_iff.mp hq']
    have hnon (m : Fin 2 →₀ ℕ) : 0 ≤ r.coeff m := by
      by_cases hm : m ∈ p.support
      · rw [hc]
        by_cases hd' : q.coeff m < p.coeff m
        · have hm' := hmin m (Finset.mem_filter.mpr ⟨hm,hd'⟩)
          have hmul := (le_div_iff₀ (sub_pos.mpr hd')).mp hm'
          linarith
        · exact add_nonneg (hp.1 m) (mul_nonneg ht.le (sub_nonneg.mpr (le_of_not_gt hd')))
      · simp [hzero m hm]
    have hf : r.coeff first = 0 := by
      rw [hc]
      have hz := div_mul_cancel₀ (p.coeff first) (sub_pos.mpr hfirst'.2).ne'
      linarith
    have hsubset : r.support ⊆ p.support := by
      intro m hm
      by_contra h
      exact mem_support_iff.mp hm (hzero m h)
    have hrhead : head ∈ r.support := by
      apply mem_support_iff.mpr
      rw [hc]
      exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hp.1 head)
        (mem_support_iff.mp hhead).symm) (mul_nonneg ht.le (sub_nonneg.mpr hlead))).ne'
    have hdegree : r.totalDegree = p.totalDegree := le_antisymm
      (totalDegree_le_of_support_subset hsubset) (hd ▸ le_totalDegree hrhead)
    refine ⟨r, ⟨hnon, ?_, ?_⟩, hdegree, ?_⟩
    · simp [hc, hp.2.1, hq.2.1]
    · intro x y hxy
      simp [r, blend, hp.2.2 x y hxy, hq.2.2 x y hxy]
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, fun he =>
        mem_support_iff.mp (he ▸ hfirst'.1) hf⟩

  /- Given the sharp degree bound, two distinct candidates on the same
  support force a sharp polynomial on that support with one monomial removed. -/
  have sharp_subsupport_of_nonunique
      (bound : ∀ r : Bivariate, normalizes r → (r.totalDegree : ℤ) ≤ 2 * (r.support.card : ℤ) - 3)
      {n : ℕ} (hn : 1 ≤ n) {p q : Bivariate} (hp : p ∈ candidates n) (hq : q ∈ candidates n)
      (hs : p.support = q.support) (hne : p ≠ q) :
      ∃ r : Bivariate, normalizes r ∧ r.totalDegree = p.totalDegree ∧
        r.support.card + 1 = n ∧ r.support ⊆ p.support := by
    classical
    have hnonempty : p.support.Nonempty := Finset.card_pos.mp (by rw [hp.2.2.1]; omega)
    obtain ⟨head,hhead,hd⟩ := p.support.exists_mem_eq_sup hnonempty
      (fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e)
    have hed : (head.sum fun _ e => e) = p.totalDegree := hd.symm
    have hchange : ∃ r : Bivariate, normalizes r ∧ r.totalDegree = p.totalDegree ∧
        r.support ⊂ p.support := by
      by_cases hlead : p.coeff head ≤ q.coeff head
      · exact drop_support_preserving_degree (normalizes_of_candidate hp)
          (normalizes_of_candidate hq) hs hne hhead hed hlead
      · have hpq : p.totalDegree = q.totalDegree := le_antisymm
          (totalDegree_le_of_support_subset hs.le) (totalDegree_le_of_support_subset hs.symm.le)
        simpa only [← hpq, ← hs] using drop_support_preserving_degree (normalizes_of_candidate hq)
          (normalizes_of_candidate hp) hs.symm hne.symm (hs ▸ hhead) (hed.trans hpq)
          (le_of_not_ge hlead)
    obtain ⟨r,hr,hd',hsub⟩ := hchange
    have hlt := Finset.card_lt_card hsub
    have hdeg := hp.2.2.2.1
    have hc := hp.2.2.1
    have hb := bound r hr
    exact ⟨r,hr,hd',by omega,hsub.le⟩

  /- The monomials in the standard odd-degree sharp family. -/
  let invariantMonomial (d : ℕ) (m : Fin 2 →₀ ℕ) : Prop :=
    (m 0 = 0 ∧ m 1 = d) ∨ (Odd (m 0) ∧ m 0 + 2 * m 1 = d)

  let probeValue (d a b : ℕ) : ℝ :=
    (-1 : ℝ)^a * 2^b + 2^d * ((1/2)^a * (1/2)^b) - (1+2^d) * (0^a * 1^b)

  have probeValue_eq {d a b : ℕ} (hab : a + b ≤ d) :
      probeValue d a b = (-1 : ℝ)^a * 2^b + 2^(d-(a+b)) - (1+2^d) * 0^a := by
    have hp : (2 : ℝ)^d * (1/2)^(a+b) = 2^(d-(a+b)) := by
      rw [one_div, inv_pow]
      calc
        _ = (2 : ℝ)^(d-(a+b)) * (2^(a+b) * (2^(a+b))⁻¹) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    dsimp only [probeValue]
    rw [← pow_add, hp, one_pow, mul_one]

  have probeValue_zero_iff {d a b : ℕ} (hab : a+b ≤ d) (hn : a+b ≠ 0) :
      probeValue d a b = 0 ↔ (a = 0 ∧ b = d) ∨ (Odd a ∧ a + 2*b = d) := by
    rw [probeValue_eq hab]
    by_cases ha : a = 0
    · subst a
      simp only [Nat.zero_add, pow_zero, one_mul, true_and, Nat.not_odd_zero, false_and, or_false] at *
      by_cases hbd : b = d
      · subst b
        simp [add_comm]
      · have hb : b ≠ 0 := hn
        have hd' : d-b ≠ 0 := by omega
        have hpow : (2 : ℝ)^b * 2^(d-b) = 2^d := by
          rw [← pow_add, show b + (d-b) = d by omega]
        have hgap : 0 < ((2:ℝ)^b-1) * (2^(d-b)-1) :=
          mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) hb))
            (sub_pos.mpr (one_lt_pow₀ (by norm_num) hd'))
        simp only [hbd, iff_false]
        intro he
        nlinarith only [he, hgap, hpow]
    · rw [zero_pow ha, mul_zero, sub_zero]
      rcases Nat.even_or_odd a with hev | hod
      · rw [hev.neg_one_pow, one_mul]
        have hnot : ¬ Odd a := by
          obtain ⟨i,hi⟩ := hev
          rintro ⟨j,hj⟩
          omega
        simp only [ha, false_and, false_or, hnot, iff_false]
        exact (show 0 < (2:ℝ)^b + 2^(d-(a+b)) by positivity).ne'
      · rw [hod.neg_one_pow, neg_one_mul]
        simp only [ha, false_and, false_or, hod, true_and]
        constructor
        · intro he
          have hp : (2 : ℝ)^(d-(a+b)) = 2^b := by linarith only [he]
          have h := pow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) hp
          omega
        · intro he
          rw [show d-(a+b) = b by omega]
          exact neg_add_cancel _

  let evaluationProbe (d : ℕ) (p : Bivariate) : ℝ :=
    MvPolynomial.eval ![-1, 2] p + 2^d * MvPolynomial.eval ![1/2, 1/2] p -
      (1+2^d) * MvPolynomial.eval ![0, 1] p

  have evaluationProbe_sum (d : ℕ) (p : Bivariate) :
      evaluationProbe d p = ∑ m ∈ p.support, p.coeff m * probeValue d (m 0) (m 1) := by
    simp only [evaluationProbe, MvPolynomial.eval_eq', Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold probeValue
    ring

  have exponents_of_mem {p : Bivariate} {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) :
      m 0 + m 1 ≤ p.totalDegree := by
    have he : (m.sum fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype m (fun _ (e : ℕ) => e) (fun _ => rfl), Fin.sum_univ_two]
    rw [← he]
    exact le_totalDegree hm

  /- The standard sharp support cannot be enlarged by one distinct nonconstant
  monomial while preserving the line identity and degree bound. -/
  have no_extra_monomial_on_invariant_support {d : ℕ} {p : Bivariate} {extra : Fin 2 →₀ ℕ}
      (hp : normalizes p) (hd : p.totalDegree ≤ d) (hextra : ¬ invariantMonomial d extra)
      (hrest : ∀ m ∈ p.support, m ≠ extra → invariantMonomial d m) : extra ∉ p.support := by
    classical
    intro hmem
    have hnonzero (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support) : m 0 + m 1 ≠ 0 := by
      intro hz
      have hmz : m = 0 := by
        apply Finsupp.ext
        intro i
        have h₀ : m 0 = 0 := by omega
        have h₁ : m 1 = 0 := by omega
        fin_cases i
        · exact h₀
        · exact h₁
      exact (mem_support_iff.mp hm) (hmz ▸ hp.2.1)
    have hprobe : evaluationProbe d p = 0 := by
      dsimp only [evaluationProbe]
      rw [hp.2.2 (-1) 2 (by norm_num), hp.2.2 (1/2) (1/2) (by norm_num),
        hp.2.2 0 1 (by norm_num)]
      ring
    rw [evaluationProbe_sum, Finset.sum_eq_single extra] at hprobe
    · exact (mul_ne_zero (mem_support_iff.mp hmem)
        (fun hz => hextra ((probeValue_zero_iff ((exponents_of_mem hmem).trans hd)
          (hnonzero extra hmem)).mp hz))) hprobe
    · intro m hm hme
      rw [(probeValue_zero_iff ((exponents_of_mem hm).trans hd) (hnonzero m hm)).mpr
        (hrest m hm hme), mul_zero]
    · exact fun h => (h hmem).elim

  let exponentPair (a b : ℕ) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![a,b]

  have exponentPair_eq (m : Fin 2 →₀ ℕ) : exponentPair (m 0) (m 1) = m := by
    apply Finsupp.equivFunOnFinite.injective
    dsimp only [exponentPair]
    rw [Equiv.apply_symm_apply]
    funext i
    fin_cases i <;> rfl

  have invariant_support_card_le (d : ℕ) (s : Finset (Fin 2 →₀ ℕ))
      (h : ∀ m ∈ s, invariantMonomial d m) : s.card ≤ (d+1)/2+1 := by
    classical
    let mixed := (Finset.range ((d+1)/2)).image fun b => exponentPair (d-2*b) b
    have hsub : s ⊆ insert (exponentPair 0 d) mixed := by
      intro m hm
      rw [Finset.mem_insert]
      rcases h m hm with ⟨h₀,h₁⟩ | ⟨hod,he⟩
      · left
        rw [← h₀, ← h₁, exponentPair_eq]
      · right
        obtain ⟨k,hk⟩ := hod
        have hb : m 1 < (d+1)/2 := by omega
        refine Finset.mem_image.mpr ⟨m 1, Finset.mem_range.mpr hb, ?_⟩
        rw [show d-2*m 1 = m 0 by omega, exponentPair_eq]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hmixed : mixed.card ≤ (d+1)/2 := Finset.card_image_le.trans (Finset.card_range _).le
    omega

  /- A counterexample requires adding a monomial to a sharp support outside
  the standard family in this orientation. -/
  have noninvariant_sharp_subsupport_of_nonunique
      (bound : ∀ r : Bivariate, normalizes r → (r.totalDegree : ℤ) ≤ 2 * (r.support.card : ℤ) - 3)
      {n : ℕ} (hn : 1 ≤ n) {p q : Bivariate} (hp : p ∈ candidates n) (hq : q ∈ candidates n)
      (hs : p.support = q.support) (hne : p ≠ q) :
      ∃ r : Bivariate, normalizes r ∧ r.totalDegree = p.totalDegree ∧
        r.support.card + 1 = n ∧ r.support ⊆ p.support ∧
        ∃ m ∈ r.support, ¬ invariantMonomial r.totalDegree m := by
    classical
    obtain ⟨r,hr,hd,hcard,hsub⟩ := sharp_subsupport_of_nonunique bound hn hp hq hs hne
    refine ⟨r,hr,hd,hcard,hsub,?_⟩
    have hss : r.support ⊂ p.support := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun e => ?_⟩
      have he := congrArg Finset.card e
      have hp' := hp.2.2.1
      omega
    obtain ⟨extra,hpExtra,hrExtra⟩ := Finset.exists_of_ssubset hss
    have hins : insert extra r.support = p.support := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hpExtra,hsub⟩)
      rw [Finset.card_insert_of_notMem hrExtra, hcard, hp.2.2.1]
    by_contra! hall
    have hrest (m : Fin 2 →₀ ℕ) (hm : m ∈ p.support) (hne' : m ≠ extra) :
        invariantMonomial p.totalDegree m := by
      rw [← hins, Finset.mem_insert] at hm
      rw [← hd]
      exact hall m (hm.resolve_left hne')
    by_cases hex : invariantMonomial p.totalDegree extra
    · have hbound := invariant_support_card_le p.totalDegree p.support (fun m hm => by
        by_cases hme : m = extra
        · exact hme ▸ hex
        · exact hrest m hm hme)
      have hdegree := hp.2.2.2.1
      have hp' := hp.2.2.1
      omega
    · exact no_extra_monomial_on_invariant_support (normalizes_of_candidate hp) le_rfl hex hrest hpExtra

  intro n hn
  change (candidates n).Finite
  refine Set.Finite.of_injOn (f := fun p : Bivariate => p.support)
    (t := (↑(boundedMonomials (2*n)).powerset : Set (Finset (Fin 2 →₀ ℕ))))
    ?_ ?_ (Finset.finite_toSet _)
  · intro p hp
    have hd := hp.2.2.2.1
    exact Finset.mem_powerset.mpr (support_subset_bounded (by omega))
  · intro p hp q hq hs
    change p.support = q.support at hs
    by_contra hne
    obtain ⟨r,hr,hd,hcard,hsub,hother⟩ := noninvariant_sharp_subsupport_of_nonunique
      (fun r hr => hDegree r hr.1 hr.2.1 hr.2.2) hn hp hq hs hne
    have hsharp : (r.totalDegree : ℤ) = 2 * (r.support.card : ℤ) - 3 := by
      have hdeg := hp.2.2.2.1
      omega
    have hproper : r.support ⊂ p.support := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => ?_⟩
      have hc := congrArg Finset.card e
      have hpc := hp.2.2.1
      omega
    obtain ⟨extra,hpExtra,hrExtra⟩ := Finset.exists_of_ssubset hproper
    have hins : insert extra r.support = p.support := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hpExtra,hsub⟩)
      rw [Finset.card_insert_of_notMem hrExtra, hcard, hp.2.2.1]
    have hdiff : (p-q).support ⊆ insert extra r.support := by
      rw [hins]
      exact (MvPolynomial.support_sub (Fin 2) p q).trans (by rw [← hs, Finset.union_self])
    have hEval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] (p-q) = 0 := by
      intro x y hxy
      rw [map_sub, hp.2.2.2.2 x y hxy, hq.2.2.2.2 x y hxy, sub_self]
    have hm0 : extra ≠ 0 := by
      rintro rfl
      exact mem_support_iff.mp hpExtra hp.2.1
    have hz := hIndependent r hr.1 hr.2.1 hr.2.2 hsharp hother
      extra hrExtra hm0 (hd ▸ exponents_of_mem hpExtra) (p-q) hdiff hEval
    exact hne (sub_eq_zero.mp hz)

end OMA.R_oeis_a143109_R1
