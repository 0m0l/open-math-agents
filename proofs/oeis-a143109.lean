import OMAStatements.S_oeis_a143109
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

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


namespace Child0

namespace OMA.P_oeis_a143109_R1_H1

open MvPolynomial OMA.S_oeis_a143109

/-! ## Step 1: Exponent helpers and quotient grid `qRec` -/

private noncomputable def exp2 (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

private lemma exp2_apply_zero (j k : ℕ) : exp2 j k 0 = j := by
  simp [exp2]

private lemma exp2_apply_one (j k : ℕ) : exp2 j k 1 = k := by
  simp [exp2]

private lemma exp2_eta (u : Fin 2 →₀ ℕ) : exp2 (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> simp [exp2]

private lemma exp2_inj {j₁ k₁ j₂ k₂ : ℕ} (h : exp2 j₁ k₁ = exp2 j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · simpa [exp2_apply_zero] using congrArg (fun f => f 0) h
  · simpa [exp2_apply_one] using congrArg (fun f => f 1) h

private lemma exp2_zero : exp2 0 0 = 0 := by
  simp [exp2]

private lemma exp2_sum (j k : ℕ) : (exp2 j k).sum (fun _ n => n) = j + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, exp2_apply_zero, exp2_apply_one]

private lemma eval_monomial_exp2 (x y a : ℝ) (j k : ℕ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.monomial (exp2 j k) a) = a * (x ^ j * y ^ k) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, exp2_apply_zero, exp2_apply_one]
  rfl

private lemma coeff_X0_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 0 : Bivariate) * Q).coeff (exp2 j k) =
      if j = 0 then 0 else Q.coeff (exp2 (j - 1) k) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_zero]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private lemma coeff_X1_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 1 : Bivariate) * Q).coeff (exp2 j k) =
      if k = 0 then 0 else Q.coeff (exp2 j (k - 1)) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_one]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private def qRec (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => qRec c 0 k - c 0 (k + 1)
  | j + 1, 0 => qRec c j 0 - c (j + 1) 0
  | j + 1, k + 1 => qRec c j (k + 1) + qRec c (j + 1) k - c (j + 1) (k + 1)

private lemma qRec_eq (c : ℕ → ℕ → ℝ) (j k : ℕ) (hne : ¬ (j = 0 ∧ k = 0)) :
    qRec c j k =
      (if j = 0 then 0 else qRec c (j - 1) k) +
      (if k = 0 then 0 else qRec c j (k - 1)) - c j k := by
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd ⟨rfl, rfl⟩ hne
    | succ k => simp [qRec]
  | succ j =>
    cases k with
    | zero => simp [qRec]
    | succ k => simp [qRec]

private noncomputable def Qpoly (c : ℕ → ℕ → ℝ) (d : ℕ) : Bivariate :=
  ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1),
    MvPolynomial.monomial (exp2 j (m - j)) (qRec c j (m - j))

private lemma Qpoly_coeff (c : ℕ → ℕ → ℝ) (d j k : ℕ) :
    (Qpoly c d).coeff (exp2 j k) = if j + k < d then qRec c j k else 0 := by
  unfold Qpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hlt : j + k < d
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single (j + k)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · intro m _ hm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hlt)
  · rw [if_neg hlt]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    apply Finset.sum_eq_zero
    intro j' hj'
    rw [Finset.mem_range] at hj'
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := exp2_inj h
    omega

private lemma qRec_eq_zero_top (r : Bivariate) (hr0 : r.coeff 0 = 0)
    (heval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) :
    let c := fun j k => r.coeff (exp2 j k)
    let d := r.totalDegree
    ∀ j ≤ d, qRec c j (d - j) = 0 := by
  intro c d
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let Q := Qpoly c d
  let H : Bivariate := r - 1 - (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * Q
  have hH_coeff : ∀ j k : ℕ, H.coeff (exp2 j k) =
      if j + k = d then -qRec c j k else 0 := by
    intro j k
    have hmul : ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) =
        (if j = 0 then 0 else Q.coeff (exp2 (j - 1) k)) +
        (if k = 0 then 0 else Q.coeff (exp2 j (k - 1))) - Q.coeff (exp2 j k) := by
      have hdist : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q =
          MvPolynomial.X 0 * Q + MvPolynomial.X 1 * Q - Q := by ring
      rw [hdist, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
    have h1 : (1 : Bivariate).coeff (exp2 j k) = if j = 0 ∧ k = 0 then 1 else 0 := by
      rw [show (1 : Bivariate) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.coeff_monomial]
      by_cases hjk : j = 0 ∧ k = 0
      · rw [if_pos hjk, if_pos (by rw [hjk.1, hjk.2, exp2_zero])]
      · rw [if_neg hjk, if_neg]
        intro h
        apply hjk
        have := exp2_inj (exp2_zero.trans h)
        exact ⟨this.1.symm, this.2.symm⟩
    change r.coeff (exp2 j k) - (1 : Bivariate).coeff (exp2 j k) -
      ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) = _
    rw [hmul, h1, Qpoly_coeff, Qpoly_coeff, Qpoly_coeff]
    rcases lt_trichotomy (j + k) d with hlt | heq | hgt
    · have hne_d : j + k ≠ d := by omega
      simp only [hlt, hne_d, ↓reduceIte]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        have hr0' : r.coeff (exp2 0 0) = 0 := by rwa [exp2_zero]
        simp [hr0', qRec]
      · simp only [hjk, ↓reduceIte]
        have hq := qRec_eq c j k hjk
        by_cases hj : j = 0
        · subst hj
          have hk : k ≠ 0 := by omega
          simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · by_cases hk : k = 0
          · subst hk
            simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
          · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
              ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      simp only [heq, hne, lt_irrefl, ↓reduceIte]
      have hq := qRec_eq c j k hne
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := by omega
        simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
        dsimp only [c] at hq; linarith
      · by_cases hk : k = 0
        · subst hk
          simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
            ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      have hne_d : j + k ≠ d := by omega
      have hnotlt : ¬ (j + k < d) := by omega
      have hr_zero : r.coeff (exp2 j k) = 0 := by
        by_contra hnz
        have hmem : exp2 j k ∈ r.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle := MvPolynomial.le_totalDegree hmem
        rw [exp2_sum] at hle
        omega
      have h1_not : ¬ (j - 1 + k < d) := by omega
      have h2_not : ¬ (j + (k - 1) < d) := by omega
      simp [hr_zero, hne, hne_d, hnotlt, h1_not, h2_not]
  have hH_eq : H = ∑ j ∈ Finset.range (d + 1),
      MvPolynomial.monomial (exp2 j (d - j)) (-qRec c j (d - j)) := by
    ext u
    rw [← exp2_eta u, hH_coeff (u 0) (u 1), MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hsum : u 0 + u 1 = d
    · rw [if_pos hsum, Finset.sum_eq_single (u 0)]
      · have : d - u 0 = u 1 := by omega
        simp [this]
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      symm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (-qRec c j (d - j))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) = 0 := by
    intro n
    let t : ℝ := n
    have ht1 : t + 1 ≠ 0 := by positivity
    have hxy : t / (t + 1) + 1 / (t + 1) = 1 := by field_simp [ht1]
    have hH0 : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = 0 := by
      simp only [H, map_sub, map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, heval _ _ hxy]
      rw [hxy]
      ring
    have hH_val : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = P.eval t / (t + 1) ^ d := by
      rw [hH_eq, map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [eval_monomial_exp2, Polynomial.eval_monomial, div_pow, div_pow, one_pow]
      have hpow : (t + 1) ^ j * (t + 1) ^ (d - j) = (t + 1) ^ d := by
        rw [← pow_add, show j + (d - j) = d by omega]
      field_simp [ht1]
      rw [← hpow]
      ring
    rw [hH_val] at hH0
    exact (div_eq_zero_iff.mp hH0).resolve_right (pow_ne_zero d ht1)
  have hP_zero : P = 0 := by
    by_contra hPne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hScard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval n
    have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro j hj
  have hcoeff : P.coeff j = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff; linarith
  · intro j' _ hj'; exact if_neg hj'
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Step 2: Sign grid and 18-state local potential proof -/

private inductive Sign
  | N | Z | P
  deriving DecidableEq

private noncomputable def sgn (x : ℝ) : Sign :=
  if 0 < x then .P else if x < 0 then .N else .Z

private def validStep (a0 a1 b : Sign) : Bool :=
  match b with
  | .P => a0 == .P || a1 == .P
  | .Z => !(a0 == .N && a1 != .P) && !(a1 == .N && a0 != .P)
  | .N => true

private def isSink (a0 a1 b : Sign) : Bool :=
  match b with
  | .N => a0 != .N && a1 != .N
  | .Z => a0 != .N && a1 != .N && (a0 == .P || a1 == .P)
  | .P => false

private def w1 : Sign → Sign → ℤ
  | .P, .P => 2
  | .N, .N => 2
  | .P, .Z => 1
  | .Z, .P => 1
  | .N, .Z => 1
  | .Z, .N => 1
  | _, _ => 0

private def hState : Sign → Sign → Bool → ℤ
  | .N, .N, _ => 0
  | .N, .Z, _ => 1
  | .N, .P, _ => 2
  | .Z, .N, _ => 1
  | .Z, .Z, false => 0
  | .Z, .Z, true => 2
  | .Z, .P, _ => 1
  | .P, .N, _ => 2
  | .P, .Z, _ => 1
  | .P, .P, _ => 0

private lemma hState_step (ap bp a b : Sign) (hp : Bool) (hv : validStep ap a b = true) :
    hState a b (hp || a == .P) ≤
      hState ap bp hp + w1 bp b - w1 ap a + if isSink ap a b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases a <;> cases b <;> cases hp <;> decide

private lemma hState_end (ap bp b : Sign) (hv : validStep ap .Z b = true) :
    2 ≤ hState ap bp true + w1 bp b + w1 b .Z - w1 ap .Z + if isSink ap .Z b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases b <;> decide

private lemma final_term_nonneg (a0 a1 : Sign) (hv : validStep a0 a1 .Z = true) :
    0 ≤ (if isSink a0 a1 .Z then (4 : ℤ) else 0) - w1 a0 a1 := by
  revert hv
  cases a0 <;> cases a1 <;> decide

private lemma validStep_of_ineq {x y z : ℝ} (h : z ≤ x + y) :
    validStep (sgn x) (sgn y) (sgn z) = true := by
  unfold sgn
  split_ifs <;> simp [validStep] <;> linarith

private lemma lt_of_isSink {x y z : ℝ} (hs : isSink (sgn x) (sgn y) (sgn z) = true) :
    z < x + y := by
  unfold sgn at hs
  split_ifs at hs <;> simp [isSink] at hs <;> linarith

private def leftVal (f : ℕ → Sign) (j : ℕ) : Sign :=
  if j = 0 then .Z else f (j - 1)

private def phi2 (f : ℕ → Sign) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 2), w1 (leftVal f j) (f j)

private def hasP (f : ℕ → Sign) : ℕ → Bool
  | 0 => false
  | k + 1 => hasP f k || (f k == .P)

private lemma hasP_eq_true (f : ℕ → Sign) :
    ∀ k : ℕ, hasP f k = true ↔ ∃ j < k, f j = .P
  | 0 => by simp [hasP]
  | k + 1 => by
    simp only [hasP, Bool.or_eq_true, beq_iff_eq, hasP_eq_true f k]
    constructor
    · rintro (⟨j, hj, hf⟩ | hk)
      · exact ⟨j, by omega, hf⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨j, hj, hf⟩
      by_cases hjk : j = k
      · right; rwa [← hjk]
      · left; exact ⟨j, by omega, hf⟩

private lemma step_potential_bound (f g : ℕ → Sign) (m : ℕ)
    (hf_tail : f m = .Z) (hg_tail : g (m + 1) = .Z)
    (hvalid : ∀ j ≤ m, validStep (leftVal f j) (f j) (g j) = true)
    (hP : ∃ j < m, f j = .P) :
    2 ≤ phi2 g m - phi2 f (m - 1) +
      4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) := by
  -- Note: for m >= 1, phi2 f (m - 1) = sum_{j < m + 1} w1 (leftVal f j) (f j)
  have hm_pos : 1 ≤ m := by obtain ⟨j, hj, _⟩ := hP; omega
  have hprefix : ∀ k ≤ m,
      hState (leftVal f k) (leftVal g k) (hasP f k) ≤
        ∑ j ∈ Finset.range k,
          (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
            if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) := by
    intro k hk
    induction k with
    | zero => simp [leftVal, hasP, hState]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := hState_step (leftVal f k) (leftVal g k) (f k) (g k) (hasP f k)
        (hvalid k (by omega))
      have hih := ih (by omega)
      have hl1 : leftVal f (k + 1) = f k := by simp [leftVal]
      have hl2 : leftVal g (k + 1) = g k := by simp [leftVal]
      rw [hl1, hl2]
      exact hstep.trans (by linarith)
  have hpm := hprefix m le_rfl
  have hhasP : hasP f m = true := (hasP_eq_true f m).mpr hP
  rw [hhasP] at hpm
  have hv_last : validStep (leftVal f m) .Z (g m) = true := by
    have := hvalid m le_rfl
    rwa [hf_tail] at this
  have hend := hState_end (leftVal f m) (leftVal g m) (g m) hv_last
  have hsum_eq :
      phi2 g m - phi2 f (m - 1) +
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
      (∑ j ∈ Finset.range m,
        (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
          if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0)) +
      (w1 (leftVal g m) (g m) + w1 (g m) .Z - w1 (leftVal f m) .Z +
        if isSink (leftVal f m) .Z (g m) then (4 : ℤ) else 0) := by
    have hm1 : m - 1 + 2 = m + 1 := by omega
    have hcard :
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
        ∑ j ∈ Finset.range (m + 1), if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hm1, hcard, Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) (m + 1),
      Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) m,
      Finset.sum_range_succ (fun j => w1 (leftVal f j) (f j)) m,
      Finset.sum_range_succ (fun j => if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) m]
    have hlg : leftVal g (m + 1) = g m := by simp [leftVal]
    rw [hlg, hg_tail, hf_tail]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsum_eq]
  linarith

private lemma final_potential_bound (f : ℕ → Sign) (d : ℕ) (hd : 1 ≤ d)
    (hf_tail : f d = .Z)
    (hvalid : ∀ j ≤ d, validStep (leftVal f j) (f j) .Z = true)
    (hP : ∃ j < d, f j = .P) :
    6 ≤ 4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
      phi2 f (d - 1) := by
  let term : ℕ → ℤ := fun j =>
    (if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0) - w1 (leftVal f j) (f j)
  have hsum :
      4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
        phi2 f (d - 1) = ∑ j ∈ Finset.range (d + 1), term j := by
    have hd1 : d - 1 + 2 = d + 1 := by omega
    have hcard :
        4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) =
        ∑ j ∈ Finset.range (d + 1), if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hd1, hcard, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hnn : ∀ j ∈ Finset.range (d + 1), 0 ≤ term j := by
    intro j hj
    exact final_term_nonneg _ _ (hvalid j (by rw [Finset.mem_range] at hj; omega))
  let nz := (Finset.range d).filter (fun j => f j ≠ .Z)
  have hnz_ne : nz.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := hP
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hfj]⟩⟩
  let jL := nz.min' hnz_ne
  let jR := nz.max' hnz_ne
  have hjL_mem : jL ∈ nz := nz.min'_mem hnz_ne
  have hjR_mem : jR ∈ nz := nz.max'_mem hnz_ne
  have hjL_lt : jL < d := Finset.mem_range.mp (Finset.mem_filter.mp hjL_mem).1
  have hjR_lt : jR < d := Finset.mem_range.mp (Finset.mem_filter.mp hjR_mem).1
  have hjL_ne : f jL ≠ .Z := (Finset.mem_filter.mp hjL_mem).2
  have hjR_ne : f jR ≠ .Z := (Finset.mem_filter.mp hjR_mem).2
  have hjL_left : leftVal f jL = .Z := by
    unfold leftVal
    split_ifs with h0
    · rfl
    · by_contra hnz'
      have hmem : jL - 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.min'_le (jL - 1) hmem
      omega
  have hjR_right : f (jR + 1) = .Z := by
    by_cases htop : jR + 1 = d
    · rwa [htop]
    · by_contra hnz'
      have hmem : jR + 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.le_max' (jR + 1) hmem
      omega
  have hfL_P : f jL = .P := by
    have hv := hvalid jL (by omega)
    rw [hjL_left] at hv
    cases h : f jL <;> simp [h, validStep] at hv hjL_ne ⊢
  have hfR_P : f jR = .P := by
    have hv := hvalid (jR + 1) (by omega)
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    rw [hlr, hjR_right] at hv
    cases h : f jR <;> simp [h, validStep] at hv hjR_ne ⊢
  have htermL : term jL = 3 := by
    simp [term, hjL_left, hfL_P, isSink, w1]
  have htermR : term (jR + 1) = 3 := by
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    simp [term, hlr, hfR_P, hjR_right, isSink, w1]
  have hleLR : jL ≤ jR := nz.min'_le jR hjR_mem
  have hneLR : jL ≠ jR + 1 := by omega
  have hsub : ({jL, jR + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hle_sum : ∑ j ∈ ({jL, jR + 1} : Finset ℕ), term j ≤ ∑ j ∈ Finset.range (d + 1), term j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
  rw [Finset.sum_pair hneLR, htermL, htermR] at hle_sum
  omega

/-! ## Step 3: Main theorem (D'Angelo–Kos–Riehl sharp degree bound) -/

theorem main_proof : OMA.R_oeis_a143109_R1.H1 := by
  intro r hnonneg hr0 heval
  let c : ℕ → ℕ → ℝ := fun j k => r.coeff (exp2 j k)
  let d : ℕ := r.totalDegree
  have htop_zero : ∀ j ≤ d, qRec c j (d - j) = 0 := qRec_eq_zero_top r hr0 heval
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let D : ℕ → ℕ → Sign := fun m j => if j ≤ m then sgn (qRec c j (m - j)) else .Z
  have hD_tail : ∀ m, D m (m + 1) = .Z := fun m => if_neg (by omega)
  have hD_top : ∀ j, D d j = .Z := by
    intro j
    unfold D
    split_ifs with hj
    · rw [htop_zero j hj]; simp [sgn]
    · rfl
  have hD_zero : phi2 (D 0) 0 = 2 := by
    unfold phi2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h00 : D 0 0 = .P := by simp [D, qRec, sgn]
    have h01 : D 0 1 = .Z := hD_tail 0
    simp [leftVal, h00, h01, w1]
  have hvalid : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      validStep (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true := by
    intro m hm j hj
    have hq := qRec_eq c j (m - j) (by omega)
    have hc_nn : 0 ≤ c j (m - j) := hnonneg (exp2 j (m - j))
    have hineq : qRec c j (m - j) ≤
        (if j = 0 then 0 else qRec c (j - 1) (m - j)) +
        (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by linarith
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3]
    exact validStep_of_ineq hineq
  have hsink_mem : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true →
      exp2 j (m - j) ∈ r.support := by
    intro m hm j hj hs
    have hq := qRec_eq c j (m - j) (by omega)
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3] at hs
    have hlt := lt_of_isSink hs
    have hc_pos : 0 < c j (m - j) := by linarith
    exact MvPolynomial.mem_support_iff.mpr (ne_of_gt hc_pos)
  -- At least one P on diagonal d - 1
  have hP_top : ∃ j < d, D (d - 1) j = .P := by
    have hne : r.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hr0' : r = 0 := MvPolynomial.support_eq_empty.mp hempty
      have h1 := heval 1 0 (by norm_num)
      rw [hr0', map_zero] at h1
      norm_num at h1
    obtain ⟨u, hu_mem, hu_deg⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdu : u 0 + u 1 = d := by
      have hsup : r.totalDegree = r.support.sup' hne (fun s => s.sum fun _ e => e) := by
        rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
      have hsum : u.sum (fun _ e => e) = u 0 + u 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    let j := u 0
    have hj_le : j ≤ d := by omega
    have hc_pos : 0 < c j (d - j) := by
      have hne0 : r.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu_mem
      have hge0 : 0 ≤ r.coeff u := hnonneg u
      have hu_eq : exp2 j (d - j) = u := by
        rw [show d - j = u 1 by omega]
        exact exp2_eta u
      change 0 < r.coeff (exp2 j (d - j))
      rw [hu_eq]
      exact lt_of_le_of_ne hge0 (Ne.symm hne0)
    have hq := qRec_eq c j (d - j) (by omega)
    rw [htop_zero j hj_le] at hq
    have hpos_sum : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j)) +
        (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
    by_cases h1 : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j))
    · have hj0 : j ≠ 0 := by intro h; simp [h] at h1
      simp only [hj0, ↓reduceIte] at h1
      refine ⟨j - 1, by omega, ?_⟩
      simp [D, show j - 1 ≤ d - 1 by omega, show d - 1 - (j - 1) = d - j by omega, sgn, h1]
    · have h2 : 0 < (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
      have hdj : d - j ≠ 0 := by intro h; simp [h] at h2
      simp only [hdj, ↓reduceIte] at h2
      refine ⟨j, by omega, ?_⟩
      simp [D, show j ≤ d - 1 by omega, show d - 1 - j = d - j - 1 by omega, sgn, h2]
  -- Downward propagation: every diagonal m < d has at least one P
  have hP_all : ∀ k : ℕ, k ≤ d - 1 → ∃ j < d - k, D (d - 1 - k) j = .P := by
    intro k hk
    induction k with
    | zero => simpa using hP_top
    | succ k ih =>
      obtain ⟨j, hj, hDj⟩ := ih (by omega)
      have hv := hvalid (d - 1 - k) (by omega) j (by omega)
      rw [hDj] at hv
      simp only [validStep, Bool.or_eq_true, beq_iff_eq] at hv
      have hsub : d - 1 - k - 1 = d - 1 - (k + 1) := by omega
      rw [hsub] at hv
      rcases hv with hl | hr
      · by_cases hj0 : j = 0
        · simp [leftVal, hj0] at hl
        · simp only [leftVal, hj0, ↓reduceIte] at hl
          exact ⟨j - 1, by omega, hl⟩
      · by_cases hlt : j < d - (k + 1)
        · exact ⟨j, hlt, hr⟩
        · have : D (d - 1 - (k + 1)) j = .Z := by simp [D, show ¬ (j ≤ d - 1 - (k + 1)) by omega]
          rw [this] at hr; cases hr
  have hP_diag : ∀ m < d, ∃ j < m + 1, D m j = .P := by
    intro m hm
    have h := hP_all (d - 1 - m) (by omega)
    simpa [show d - (d - 1 - m) = m + 1 by omega, show d - 1 - (d - 1 - m) = m by omega] using h
  -- Define sink count on diagonal m (1 ≤ m ≤ d)
  let sinksOn (m : ℕ) : ℕ :=
    ((Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)).card
  -- Telescoping bound on diagonals 1 .. d - 1
  have htele : ∀ t ≤ d - 1,
      2 * (t : ℤ) ≤ phi2 (D t) t - phi2 (D 0) 0 +
        4 * (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hih := ih (by omega)
      have hstep := step_potential_bound (D t) (D (t + 1)) (t + 1)
        (hD_tail t) (hD_tail (t + 1)) (hvalid (t + 1) (by omega)) (hP_diag t (by omega))
      have hIcc : ∑ m ∈ Finset.Icc 1 (t + 1), (sinksOn m : ℤ) =
          (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) + (sinksOn (t + 1) : ℤ) := by
        rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hIcc]
      push_cast
      simp only [sinksOn, Nat.add_sub_cancel] at hstep ⊢
      linarith
  have hmid := htele (d - 1) le_rfl
  rw [hD_zero] at hmid
  have hfin : 6 ≤ 4 * (sinksOn d : ℤ) - phi2 (D (d - 1)) (d - 1) := by
    have hv_d : ∀ j ≤ d, validStep (leftVal (D (d - 1)) j) (D (d - 1) j) .Z = true := by
      intro j hj
      have := hvalid d hd_pos j hj
      rwa [hD_top j] at this
    have hP_d : ∃ j < d, D (d - 1) j = .P := hP_top
    have hf := final_potential_bound (D (d - 1)) d hd_pos
      (by simpa [show d - 1 + 1 = d by omega] using hD_tail (d - 1)) hv_d hP_d
    have hEq : sinksOn d =
        ((Finset.range (d + 1)).filter fun j => isSink (leftVal (D (d - 1)) j) (D (d - 1) j) .Z).card := by
      simp only [sinksOn, hD_top]
    rwa [← hEq] at hf
  have htot_sinks : 2 * (d : ℤ) + 6 ≤ 4 * (∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ)) := by
    have hIcc : ∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ) =
        (∑ m ∈ Finset.Icc 1 (d - 1), (sinksOn m : ℤ)) + (sinksOn d : ℤ) := by
      rw [show Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp; omega), add_comm]
    rw [hIcc]
    have hd_cast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hd_cast] at hmid
    linarith
  -- Total sinks across diagonals 1..d is at most r.support.card
  have hsinks_le_card : (∑ m ∈ Finset.Icc 1 d, sinksOn m) ≤ r.support.card := by
    let S := (Finset.Icc 1 d).sigma fun m =>
      (Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)
    have hScard : S.card = ∑ m ∈ Finset.Icc 1 d, sinksOn m := by
      rw [Finset.card_sigma]
    rw [← hScard]
    let f : (Σ _ : ℕ, ℕ) → (Fin 2 →₀ ℕ) := fun p => exp2 p.2 (p.1 - p.2)
    have hmaps : ∀ p ∈ S, f p ∈ r.support := by
      intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
      exact hsink_mem p.1 hp.1.1 p.2 (by omega) hp.2.2
    have hinj : Set.InjOn f S := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp hq
      obtain ⟨h2, h12⟩ := exp2_inj heq
      have h1 : p.1 = q.1 := by omega
      cases p; cases q
      dsimp only at h1 h2
      subst h1; subst h2; rfl
    exact Finset.card_le_card_of_injOn f hmaps hinj
  have hsinks_le_int : (∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ)) ≤ (r.support.card : ℤ) := by
    exact_mod_cast hsinks_le_card
  change (d : ℤ) ≤ 2 * (r.support.card : ℤ) - 3
  omega

end OMA.P_oeis_a143109_R1_H1

theorem result : OMA.R_oeis_a143109_R1.H1 :=
  OMA.P_oeis_a143109_R1_H1.main_proof

end Child0

namespace Child1

/-!
# Rigidity of a sharp support after adding one monomial

Step oeis-a143109.R1.H2. Credit: @Cameron-Lyons.

This proves the remaining hypothesis of @romechenko's reduction, including
the group-invariant case without any restriction on the sharp support.
For the quotient grid and the local sign potential through step_potential_bound
I use @skhakim's proof of the first hypothesis (with minor edits).
Source: https://github.com/lefttosolve2/open-math-agents/blob/b7aa76db5c9f04b7f14792e1640ee54ccf8b8fab/proofs/oeis-a143109.R1.H1.lean (via LTS Wiki).
Problem: Lebl and Lichtblau, https://arxiv.org/abs/0808.0284, Sections 2 and 5.

The new argument separates a Pascal step from the subsequent signed changes
to individual coefficients. Equality forces every change below the top to
reverse a nonzero sign. For the affine pencil p + t q, inspect every parameter
where one moving coefficient vanishes, even outside the nonnegative region.
The unused axis guarantees a positive entry in each intermediate row.
Each of these parameters removes exactly one monomial and forces equality.
A moving coefficient of lowest degree sees a fixed input. Each moving
coefficient of highest degree has a fixed output. Thus all their roots
are extreme in the list of roots. There is a strictly lower degree and
there are at least two moving terms of highest degree. Three distinct
roots cannot all be extreme.
-/

open MvPolynomial OMA.S_oeis_a143109
namespace SharpRigidity
noncomputable section

/-! ## Step 1: Exponent helpers and quotient grid `qRec` -/

noncomputable def exp2 (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

lemma exp2_apply_zero (j k : ℕ) : exp2 j k 0 = j := by
  simp [exp2]

lemma exp2_apply_one (j k : ℕ) : exp2 j k 1 = k := by
  simp [exp2]

lemma exp2_eta (u : Fin 2 →₀ ℕ) : exp2 (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> simp [exp2]

lemma exp2_inj {j₁ k₁ j₂ k₂ : ℕ} (h : exp2 j₁ k₁ = exp2 j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · simpa [exp2_apply_zero] using congrArg (fun f => f 0) h
  · simpa [exp2_apply_one] using congrArg (fun f => f 1) h

lemma exp2_zero : exp2 0 0 = 0 := by
  simp [exp2]

lemma exp2_sum (j k : ℕ) : (exp2 j k).sum (fun _ n => n) = j + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, exp2_apply_zero, exp2_apply_one]

lemma eval_monomial_exp2 (x y a : ℝ) (j k : ℕ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.monomial (exp2 j k) a) = a * (x ^ j * y ^ k) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, exp2_apply_zero, exp2_apply_one]
  rfl

lemma coeff_X0_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 0 : Bivariate) * Q).coeff (exp2 j k) =
      if j = 0 then 0 else Q.coeff (exp2 (j - 1) k) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_zero]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

lemma coeff_X1_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 1 : Bivariate) * Q).coeff (exp2 j k) =
      if k = 0 then 0 else Q.coeff (exp2 j (k - 1)) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_one]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

def qRec (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => qRec c 0 k - c 0 (k + 1)
  | j + 1, 0 => qRec c j 0 - c (j + 1) 0
  | j + 1, k + 1 => qRec c j (k + 1) + qRec c (j + 1) k - c (j + 1) (k + 1)

lemma qRec_eq (c : ℕ → ℕ → ℝ) (j k : ℕ) (hne : ¬ (j = 0 ∧ k = 0)) :
    qRec c j k =
      (if j = 0 then 0 else qRec c (j - 1) k) +
      (if k = 0 then 0 else qRec c j (k - 1)) - c j k := by
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd ⟨rfl, rfl⟩ hne
    | succ k => simp [qRec]
  | succ j =>
    cases k with
    | zero => simp [qRec]
    | succ k => simp [qRec]

noncomputable def Qpoly (c : ℕ → ℕ → ℝ) (d : ℕ) : Bivariate :=
  ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1),
    MvPolynomial.monomial (exp2 j (m - j)) (qRec c j (m - j))

lemma Qpoly_coeff (c : ℕ → ℕ → ℝ) (d j k : ℕ) :
    (Qpoly c d).coeff (exp2 j k) = if j + k < d then qRec c j k else 0 := by
  unfold Qpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hlt : j + k < d
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single (j + k)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · intro m _ hm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hlt)
  · rw [if_neg hlt]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    apply Finset.sum_eq_zero
    intro j' hj'
    rw [Finset.mem_range] at hj'
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := exp2_inj h
    omega

lemma qRec_eq_zero_top (r : Bivariate) (hr0 : r.coeff 0 = 0)
    (heval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) :
    let c := fun j k => r.coeff (exp2 j k)
    let d := r.totalDegree
    ∀ j ≤ d, qRec c j (d - j) = 0 := by
  intro c d
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let Q := Qpoly c d
  let H : Bivariate := r - 1 - (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * Q
  have hH_coeff : ∀ j k : ℕ, H.coeff (exp2 j k) =
      if j + k = d then -qRec c j k else 0 := by
    intro j k
    have hmul : ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) =
        (if j = 0 then 0 else Q.coeff (exp2 (j - 1) k)) +
        (if k = 0 then 0 else Q.coeff (exp2 j (k - 1))) - Q.coeff (exp2 j k) := by
      have hdist : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q =
          MvPolynomial.X 0 * Q + MvPolynomial.X 1 * Q - Q := by ring
      rw [hdist, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
    have h1 : (1 : Bivariate).coeff (exp2 j k) = if j = 0 ∧ k = 0 then 1 else 0 := by
      rw [show (1 : Bivariate) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.coeff_monomial]
      by_cases hjk : j = 0 ∧ k = 0
      · rw [if_pos hjk, if_pos (by rw [hjk.1, hjk.2, exp2_zero])]
      · rw [if_neg hjk, if_neg]
        intro h
        apply hjk
        have := exp2_inj (exp2_zero.trans h)
        exact ⟨this.1.symm, this.2.symm⟩
    change r.coeff (exp2 j k) - (1 : Bivariate).coeff (exp2 j k) -
      ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) = _
    rw [hmul, h1, Qpoly_coeff, Qpoly_coeff, Qpoly_coeff]
    rcases lt_trichotomy (j + k) d with hlt | heq | hgt
    · have hne_d : j + k ≠ d := by omega
      simp only [hlt, hne_d, ↓reduceIte]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        have hr0' : r.coeff (exp2 0 0) = 0 := by rwa [exp2_zero]
        simp [hr0', qRec]
      · simp only [hjk, ↓reduceIte]
        have hq := qRec_eq c j k hjk
        by_cases hj : j = 0
        · subst hj
          have hk : k ≠ 0 := by omega
          simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · by_cases hk : k = 0
          · subst hk
            simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
          · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
              ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      simp only [heq, hne, lt_irrefl, ↓reduceIte]
      have hq := qRec_eq c j k hne
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := by omega
        simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
        dsimp only [c] at hq; linarith
      · by_cases hk : k = 0
        · subst hk
          simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
            ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      have hne_d : j + k ≠ d := by omega
      have hnotlt : ¬ (j + k < d) := by omega
      have hr_zero : r.coeff (exp2 j k) = 0 := by
        by_contra hnz
        have hmem : exp2 j k ∈ r.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle := MvPolynomial.le_totalDegree hmem
        rw [exp2_sum] at hle
        omega
      have h1_not : ¬ (j - 1 + k < d) := by omega
      have h2_not : ¬ (j + (k - 1) < d) := by omega
      simp [hr_zero, hne, hne_d, hnotlt, h1_not, h2_not]
  have hH_eq : H = ∑ j ∈ Finset.range (d + 1),
      MvPolynomial.monomial (exp2 j (d - j)) (-qRec c j (d - j)) := by
    ext u
    rw [← exp2_eta u, hH_coeff (u 0) (u 1), MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hsum : u 0 + u 1 = d
    · rw [if_pos hsum, Finset.sum_eq_single (u 0)]
      · have : d - u 0 = u 1 := by omega
        simp [this]
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      symm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (-qRec c j (d - j))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) = 0 := by
    intro n
    let t : ℝ := n
    have ht1 : t + 1 ≠ 0 := by positivity
    have hxy : t / (t + 1) + 1 / (t + 1) = 1 := by field_simp [ht1]
    have hH0 : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = 0 := by
      simp only [H, map_sub, map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, heval _ _ hxy]
      rw [hxy]
      ring
    have hH_val : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = P.eval t / (t + 1) ^ d := by
      rw [hH_eq, map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [eval_monomial_exp2, Polynomial.eval_monomial, div_pow, div_pow, one_pow]
      have hpow : (t + 1) ^ j * (t + 1) ^ (d - j) = (t + 1) ^ d := by
        rw [← pow_add, show j + (d - j) = d by omega]
      field_simp [ht1]
      rw [← hpow]
      ring
    rw [hH_val] at hH0
    exact (div_eq_zero_iff.mp hH0).resolve_right (pow_ne_zero d ht1)
  have hP_zero : P = 0 := by
    by_contra hPne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hScard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval n
    have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro j hj
  have hcoeff : P.coeff j = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff; linarith
  · intro j' _ hj'; exact if_neg hj'
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Step 2: Sign grid and 18-state local potential proof -/

inductive Sign
  | N | Z | P
  deriving DecidableEq

noncomputable def sgn (x : ℝ) : Sign :=
  if 0 < x then .P else if x < 0 then .N else .Z

def validStep (a0 a1 b : Sign) : Bool :=
  match b with
  | .P => a0 == .P || a1 == .P
  | .Z => !(a0 == .N && a1 != .P) && !(a1 == .N && a0 != .P)
  | .N => true

def isSink (a0 a1 b : Sign) : Bool :=
  match b with
  | .N => a0 != .N && a1 != .N
  | .Z => a0 != .N && a1 != .N && (a0 == .P || a1 == .P)
  | .P => false

def w1 : Sign → Sign → ℤ
  | .P, .P => 2
  | .N, .N => 2
  | .P, .Z => 1
  | .Z, .P => 1
  | .N, .Z => 1
  | .Z, .N => 1
  | _, _ => 0

def hState : Sign → Sign → Bool → ℤ
  | .N, .N, _ => 0
  | .N, .Z, _ => 1
  | .N, .P, _ => 2
  | .Z, .N, _ => 1
  | .Z, .Z, false => 0
  | .Z, .Z, true => 2
  | .Z, .P, _ => 1
  | .P, .N, _ => 2
  | .P, .Z, _ => 1
  | .P, .P, _ => 0

lemma hState_step (ap bp a b : Sign) (hp : Bool) (hv : validStep ap a b = true) :
    hState a b (hp || a == .P) ≤
      hState ap bp hp + w1 bp b - w1 ap a + if isSink ap a b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases a <;> cases b <;> cases hp <;> decide

lemma hState_end (ap bp b : Sign) (hv : validStep ap .Z b = true) :
    2 ≤ hState ap bp true + w1 bp b + w1 b .Z - w1 ap .Z + if isSink ap .Z b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases b <;> decide

lemma validStep_of_ineq {x y z : ℝ} (h : z ≤ x + y) :
    validStep (sgn x) (sgn y) (sgn z) = true := by
  unfold sgn
  split_ifs <;> simp [validStep] <;> linarith

lemma lt_of_isSink {x y z : ℝ} (hs : isSink (sgn x) (sgn y) (sgn z) = true) :
    z < x + y := by
  unfold sgn at hs
  split_ifs at hs <;> simp [isSink] at hs <;> linarith

def leftVal (f : ℕ → Sign) (j : ℕ) : Sign :=
  if j = 0 then .Z else f (j - 1)

def phi2 (f : ℕ → Sign) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 2), w1 (leftVal f j) (f j)

def hasP (f : ℕ → Sign) : ℕ → Bool
  | 0 => false
  | k + 1 => hasP f k || (f k == .P)

lemma hasP_eq_true (f : ℕ → Sign) :
    ∀ k : ℕ, hasP f k = true ↔ ∃ j < k, f j = .P
  | 0 => by simp [hasP]
  | k + 1 => by
    simp only [hasP, Bool.or_eq_true, beq_iff_eq, hasP_eq_true f k]
    constructor
    · rintro (⟨j, hj, hf⟩ | hk)
      · exact ⟨j, by omega, hf⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨j, hj, hf⟩
      by_cases hjk : j = k
      · right; rwa [← hjk]
      · left; exact ⟨j, by omega, hf⟩

lemma step_potential_bound (f g : ℕ → Sign) (m : ℕ)
    (hf_tail : f m = .Z) (hg_tail : g (m + 1) = .Z)
    (hvalid : ∀ j ≤ m, validStep (leftVal f j) (f j) (g j) = true)
    (hP : ∃ j < m, f j = .P) :
    2 ≤ phi2 g m - phi2 f (m - 1) +
      4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) := by
  -- Note: for m >= 1, phi2 f (m - 1) = sum_{j < m + 1} w1 (leftVal f j) (f j)
  have hm_pos : 1 ≤ m := by obtain ⟨j, hj, _⟩ := hP; omega
  have hprefix : ∀ k ≤ m,
      hState (leftVal f k) (leftVal g k) (hasP f k) ≤
        ∑ j ∈ Finset.range k,
          (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
            if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) := by
    intro k hk
    induction k with
    | zero => simp [leftVal, hasP, hState]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := hState_step (leftVal f k) (leftVal g k) (f k) (g k) (hasP f k)
        (hvalid k (by omega))
      have hih := ih (by omega)
      have hl1 : leftVal f (k + 1) = f k := by simp [leftVal]
      have hl2 : leftVal g (k + 1) = g k := by simp [leftVal]
      rw [hl1, hl2]
      exact hstep.trans (by linarith)
  have hpm := hprefix m le_rfl
  have hhasP : hasP f m = true := (hasP_eq_true f m).mpr hP
  rw [hhasP] at hpm
  have hv_last : validStep (leftVal f m) .Z (g m) = true := by
    have := hvalid m le_rfl
    rwa [hf_tail] at this
  have hend := hState_end (leftVal f m) (leftVal g m) (g m) hv_last
  have hsum_eq :
      phi2 g m - phi2 f (m - 1) +
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
      (∑ j ∈ Finset.range m,
        (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
          if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0)) +
      (w1 (leftVal g m) (g m) + w1 (g m) .Z - w1 (leftVal f m) .Z +
        if isSink (leftVal f m) .Z (g m) then (4 : ℤ) else 0) := by
    have hm1 : m - 1 + 2 = m + 1 := by omega
    have hcard :
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
        ∑ j ∈ Finset.range (m + 1), if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hm1, hcard, Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) (m + 1),
      Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) m,
      Finset.sum_range_succ (fun j => w1 (leftVal f j) (f j)) m,
      Finset.sum_range_succ (fun j => if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) m]
    have hlg : leftVal g (m + 1) = g m := by simp [leftVal]
    rw [hlg, hg_tail, hf_tail]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsum_eq]
  linarith

/-! ## The sharp cost of a signed coefficient change -/

def jump : Sign → Sign → ℤ
  | .P, .N | .N, .P => 2
  | .Z, .N | .Z, .P | .N, .Z | .P, .Z => 1
  | _, _ => 0

def endJump (a b : Sign) : ℤ := min 1 (jump a b)

lemma edgeBound (a b c d : Sign) :
    w1 a b ≤ w1 c d + jump a c + jump b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma edgeLeft (a b : Sign) : w1 .Z a ≤ w1 .Z b + endJump a b := by
  cases a <;> cases b <;> decide

lemma edgeRight (a b : Sign) : w1 a .Z ≤ w1 b .Z + endJump a b := by
  cases a <;> cases b <;> decide

def edit (m j : ℕ) (a b : Sign) : ℤ :=
  (if j = 0 then endJump a b else jump a b) +
  (if j = m then endJump a b else jump a b)

lemma phi_edit (f g : ℕ → Sign) (m : ℕ) (hf : f (m+1) = .Z) (hg : g (m+1) = .Z) :
    phi2 f m ≤ phi2 g m + ∑ j ∈ Finset.range (m+1), edit m j (f j) (g j) := by
  have h : ∀ k ≤ m,
      (∑ j ∈ Finset.range (k+1), w1 (leftVal f j) (f j)) ≤
      (∑ j ∈ Finset.range (k+1), w1 (leftVal g j) (g j)) +
        (∑ j ∈ Finset.range k, edit m j (f j) (g j)) +
        (if k = 0 then endJump (f k) (g k) else jump (f k) (g k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Finset.range_zero,
        Finset.sum_empty, add_zero, leftVal, ↓reduceIte]
      linarith [edgeLeft (f 0) (g 0)]
    | succ k ih =>
      have hp := ih (by omega)
      rw [Finset.sum_range_succ (n := k+1), Finset.sum_range_succ (n := k+1),
        Finset.sum_range_succ (n := k) (f := fun j => edit m j (f j) (g j))]
      have he : edit m k (f k) (g k) =
          (if k = 0 then endJump (f k) (g k) else jump (f k) (g k)) +
            jump (f k) (g k) := by simp [edit, show k ≠ m by omega]
      rw [he, show leftVal f (k+1) = f k by simp [leftVal],
        show leftVal g (k+1) = g k by simp [leftVal], if_neg (Nat.succ_ne_zero k)]
      linarith [edgeBound (f k) (f (k+1)) (g k) (g (k+1))]
  have hp := h m le_rfl
  unfold phi2
  rw [Finset.sum_range_succ (n := m+1), Finset.sum_range_succ (n := m+1),
    Finset.sum_range_succ (n := m) (f := fun j => edit m j (f j) (g j)),
    show leftVal f (m+1) = f m by simp [leftVal], show leftVal g (m+1) = g m by simp [leftVal],
    hf, hg, show edit m m (f m) (g m) =
      (if m = 0 then endJump (f m) (g m) else jump (f m) (g m)) +
        endJump (f m) (g m) by simp [edit]]
  linarith [edgeRight (f m) (g m)]


lemma edit_same (m j : ℕ) (a : Sign) : edit m j a a = 0 := by
  cases a <;> simp [edit, endJump, jump]

lemma edit_le (m j : ℕ) (a b : Sign) : edit m j a b ≤ 4 := by
  have h : jump a b ≤ 2 := by cases a <;> cases b <;> decide
  have k : endJump a b ≤ 1 := min_le_left _ _
  unfold edit
  split_ifs <;> omega

lemma edit_last (m j : ℕ) (a : Sign) : edit m j a .Z ≤ 2 := by
  have h : jump a .Z ≤ 1 := by cases a <;> decide
  have k : endJump a .Z ≤ 1 := min_le_left _ _
  unfold edit
  split_ifs <;> omega

lemma edit_four {m j : ℕ} {x y : ℝ} (hj : j ≤ m) (h : edit m j (sgn x) (sgn y) = 4) :
    0 < j ∧ j < m ∧ ((0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)) := by
  have ha : jump (sgn x) (sgn y) ≤ 2 := by
    cases sgn x <;> cases sgn y <;> decide
  have hb : endJump (sgn x) (sgn y) ≤ 1 := min_le_left _ _
  unfold edit at h
  have hk : j ≠ 0 ∧ j ≠ m ∧ jump (sgn x) (sgn y) = 2 := by
    split_ifs at h <;> omega
  refine ⟨by omega, by omega, ?_⟩
  have h' := hk.2.2
  unfold sgn at h'
  split_ifs at h' <;> simp [jump] at h' <;> tauto

/-! ## Quotient rows indexed by total degree -/

abbrev Mono := Fin 2 →₀ ℕ
def wt (u : Mono) : ℕ := u 0 + u 1
def ij (m j : ℕ) : Mono := exp2 j (m-j)

lemma wt_ij {m j : ℕ} (hj : j ≤ m) : wt (ij m j) = m := by
  simp [wt, ij, exp2_apply_zero, exp2_apply_one, Nat.add_sub_of_le hj]

lemma ij_wt (u : Mono) : ij (wt u) (u 0) = u := by
  simp [ij, wt, exp2_eta]

lemma ij_first (m j : ℕ) : ij m j 0 = j := exp2_apply_zero _ _

lemma wt_le {p : Bivariate} {u : Mono} (hu : u ∈ p.support) : wt u ≤ p.totalDegree := by
  have h := MvPolynomial.le_totalDegree hu
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

def grid (p : Bivariate) (m j : ℕ) : ℝ :=
  if j ≤ m then qRec (fun a b => p.coeff (exp2 a b)) j (m-j) else 0

def before (p : Bivariate) (m j : ℕ) : ℝ :=
  (if j = 0 then 0 else grid p (m-1) (j-1)) + grid p (m-1) j

lemma grid_at_zero (p : Bivariate) : grid p 0 0 = 1 := by simp [grid, qRec]

lemma grid_out {m j : ℕ} (p : Bivariate) (hj : m < j) : grid p m j = 0 := by
  simp [grid, Nat.not_le.mpr hj]

lemma before_out {m j : ℕ} (p : Bivariate) (hm : 1 ≤ m) (hj : m < j) :
    before p m j = 0 := by
  simp [before, show j ≠ 0 by omega, grid_out p (show m-1 < j-1 by omega),
    grid_out p (show m-1 < j by omega)]

lemma grid_step (p : Bivariate) {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) :
    grid p m j = before p m j - p.coeff (ij m j) := by
  rw [grid, if_pos hj, qRec_eq _ _ _ (by omega)]
  unfold before ij
  congr 2
  · by_cases h : j = 0
    · simp [h]
    · simp [h, grid, show j-1 ≤ m-1 by omega, show m-1-(j-1) = m-j by omega]
  · by_cases h : m-j = 0
    · simp [h, grid_out p (show m-1 < j by omega)]
    · simp [h, grid, show j ≤ m-1 by omega, show m-1-j = m-j-1 by omega]

def levels (p : Bivariate) (d : ℕ) : Prop :=
  ∀ m < d, ∃ j ≤ m, 0 < grid p m j

def ends (p : Bivariate) (d : ℕ) : Prop := ∀ j, grid p d j = 0

lemma ends_deg (p : Bivariate) (h0 : p.coeff 0 = 0)
    (hn : ∀ x y : ℝ, x+y = 1 → MvPolynomial.eval ![x,y] p = 1) :
    ends p p.totalDegree := by
  intro j
  by_cases hj : j ≤ p.totalDegree
  · rw [grid, if_pos hj]
    exact qRec_eq_zero_top p h0 hn j hj
  · exact grid_out p (by omega)

lemma levels_of_pos (p : Bivariate) (d : ℕ) (hd : 1 ≤ d)
    (hc : ∀ u, 0 ≤ p.coeff u) (he : ends p d)
    (hx : ∃ j ≤ d, 0 < p.coeff (ij d j)) : levels p d := by
  have dec (m : ℕ) (hm : 1 ≤ m) (h : ∃ j ≤ m, 0 < before p m j) :
      ∃ j ≤ m-1, 0 < grid p (m-1) j := by
    obtain ⟨j, hj, h⟩ := h
    unfold before at h
    by_cases hg : 0 < grid p (m-1) j
    · exact ⟨j, le_of_not_gt fun e => by rw [grid_out p e] at hg; exact (lt_irrefl _) hg, hg⟩
    · by_cases h0 : j = 0
      · simp [h0] at h hg
        exact (not_lt.mpr hg h).elim
      · rw [if_neg h0] at h
        exact ⟨j-1, by omega, by linarith⟩
  have down : ∀ i < d, ∃ j ≤ d-1-i, 0 < grid p (d-1-i) j := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨j, hj, h⟩ := hx
      have hg := grid_step p hd hj
      rw [he j] at hg
      exact dec d hd ⟨j,hj,by linarith⟩
    | succ i ih =>
      obtain ⟨j, hj, h⟩ := ih (by omega)
      have hm : 1 ≤ d-1-i := by omega
      rw [grid_step p hm hj] at h
      rw [show d - 1 - (i+1) = d - 1 - i - 1 by omega]
      exact dec _ hm ⟨j, hj, by linarith [hc (ij (d-1-i) j)]⟩
  intro m hm
  have h := down (d-1-m) (by omega)
  rwa [show d-1-(d-1-m) = m by omega] at h

/-! A nonzero row has at least two nonzero children in its Pascal transform,
at the two extremities of its support. -/
def pascal (f : ℕ → ℝ) (j : ℕ) : ℝ := (if j = 0 then 0 else f (j-1)) + f j

lemma two_children {m : ℕ} (f g : ℕ → ℝ) (ht : f m = g m)
    (h : ∃ j < m, f j ≠ g j) :
    ∃ i ≤ m, ∃ j ≤ m, i < j ∧ pascal f i ≠ pascal g i ∧ pascal f j ≠ pascal g j := by
  classical
  let S := (Finset.range m).filter fun j => f j ≠ g j
  have hs : S.Nonempty := by
    obtain ⟨j,hj,hg⟩ := h
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hg⟩⟩
  let i := S.min' hs
  let j := S.max' hs
  have hi : i ∈ S := S.min'_mem hs
  have hj : j ∈ S := S.max'_mem hs
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  have hb : j < m := Finset.mem_range.mp hj'.1
  have hij : i ≤ j := S.le_max' i hi
  refine ⟨i,by omega,j+1,by omega,by omega,?_,?_⟩
  · by_cases h0 : i = 0
    · simpa [pascal,h0] using hi'.2
    have hl : f (i-1) = g (i-1) := by
      by_contra hh
      have hmem : i-1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩
      have : i ≤ i-1 := S.min'_le _ hmem
      omega
    simpa [pascal,h0,hl] using hi'.2
  · have hr : f (j+1) = g (j+1) := by
      by_cases hm : j+1 = m
      · rwa [hm]
      by_contra hh
      have hmem : j+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩
      have : j+1 ≤ j := S.le_max' _ hmem
      omega
    simpa [pascal,hr] using hj'.2

lemma final_two (p : Bivariate) {d : ℕ} (hd : 1 ≤ d) (hl : levels p d) (he : ends p d) :
    ∃ i ≤ d, ∃ j ≤ d, i < j ∧ ij d i ∈ p.support ∧ ij d j ∈ p.support := by
  obtain ⟨k,hk,h⟩ := hl (d-1) (by omega)
  obtain ⟨i,hi,j,hj,hij,ha,hb⟩ := two_children (m := d) (grid p (d-1)) (fun _ => 0)
    (grid_out p (by omega)) ⟨k,by omega,h.ne'⟩
  have aux : ∀ t ≤ d, pascal (grid p (d-1)) t ≠ pascal (fun _ => 0) t → ij d t ∈ p.support := by
    intro t ht hg
    apply mem_support_iff.mpr
    intro h0
    have hstep := grid_step p hd ht
    rw [he t, h0, sub_zero] at hstep
    apply hg
    rw [show pascal (fun _ => 0) t = 0 by simp [pascal]]
    exact hstep.symm
  exact ⟨i,hi,j,hj,hij,aux i hi ha,aux j hj hb⟩

def row (p : Bivariate) (m j : ℕ) : Sign := sgn (grid p m j)
def raw (p : Bivariate) (m j : ℕ) : Sign := sgn (before p m j)
def pot (p : Bivariate) (m : ℕ) : ℤ := phi2 (row p m) m
def cost (p : Bivariate) (m j : ℕ) : ℤ := edit m j (raw p m j) (row p m j)
def bill (p : Bivariate) (m : ℕ) : ℤ := ∑ j ∈ Finset.range (m+1), cost p m j
def supportRow (p : Bivariate) (m : ℕ) : Finset ℕ :=
  (Finset.range (m+1)).filter fun j => ij m j ∈ p.support

lemma sign_zero : sgn 0 = .Z := by simp [sgn]

lemma row_after (p : Bivariate) (m : ℕ) : row p m (m+1) = .Z := by
  simp [row, grid_out p (show m < m+1 by omega), sign_zero]

lemma raw_valid (p : Bivariate) (m j : ℕ) :
    validStep (leftVal (row p (m-1)) j) (row p (m-1) j) (raw p m j) = true ∧
    isSink (leftVal (row p (m-1)) j) (row p (m-1) j) (raw p m j) = false := by
  have h : leftVal (row p (m-1)) j =
      sgn (if j = 0 then 0 else grid p (m-1) (j-1)) := by
    by_cases hj : j = 0 <;> simp [leftVal, hj, sign_zero, row]
  rw [h]
  unfold row raw before
  constructor
  · exact validStep_of_ineq le_rfl
  · apply Bool.eq_false_iff.mpr
    intro hs
    exact lt_irrefl _ (lt_of_isSink hs)

lemma cost_step (p : Bivariate) {m : ℕ} (hm : 1 ≤ m)
    (hP : ∃ j < m, 0 < grid p (m-1) j) :
    2 ≤ pot p m - pot p (m-1) + bill p m := by
  have h0 : row p (m-1) m = .Z := by
    rw [row, grid_out p (by omega), sign_zero]
  have h1 : raw p m (m+1) = .Z := by
    rw [raw, before_out p hm (by omega), sign_zero]
  have h2 : ∃ j < m, row p (m-1) j = .P := by
    obtain ⟨j,hj,h⟩ := hP
    exact ⟨j,hj,by simp [row,sgn,h]⟩
  have h := step_potential_bound _ _ m h0 h1 (fun j _ => (raw_valid p m j).1) h2
  simp only [(raw_valid p m _).2, Bool.false_eq_true, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, mul_zero, add_zero] at h
  have e := phi_edit (raw p m) (row p m) m h1 (row_after p m)
  unfold pot bill cost
  linarith

lemma charges (p : Bivariate) {d : ℕ} (hl : levels p d) (he : ends p d) :
    2 * (d : ℤ) + 2 ≤ ∑ m ∈ Finset.Icc 1 d, bill p m := by
  have ht : ∀ k ≤ d, 2 * (k : ℤ) + 2 ≤ pot p k + ∑ m ∈ Finset.Icc 1 k, bill p m := by
    intro k hk
    induction k with
    | zero =>
      have hp : pot p 0 = 2 := by
        simp [pot, phi2, Finset.sum_range_succ, leftVal, row, grid_at_zero, grid_out p
          (show 0 < 1 by decide), sgn, w1]
      simp [hp]
    | succ k ih =>
      obtain ⟨j,hj,h⟩ := hl k hk
      have hs := cost_step p (show 1 ≤ k+1 by omega) ⟨j,by omega,by simpa using h⟩
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      simp only [Nat.add_sub_cancel] at hs
      push_cast
      linarith [ih (by omega)]
  have hz : pot p d = 0 := by
    unfold ends at he
    simp [pot, phi2, leftVal, row, he, sign_zero, w1]
  simpa [hz] using ht d le_rfl

lemma bill_eq (p : Bivariate) {m : ℕ} (hm : 1 ≤ m) :
    bill p m = ∑ j ∈ supportRow p m, cost p m j := by
  unfold bill supportRow
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hc : ij m j ∈ p.support
  · simp [hc]
  have h := grid_step p hm (show j ≤ m from Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hz : p.coeff (ij m j) = 0 := not_not.mp (fun h' => hc (mem_support_iff.mpr h'))
  rw [hz, sub_zero] at h
  rw [if_neg hc, cost, raw, row, h, edit_same]

/-! ## Equality for signed sharp supports -/
lemma sizes (p : Bivariate) (d : ℕ) :
    ∑ m ∈ Finset.Icc 1 d, ((supportRow p m).card : ℤ) ≤ p.support.card := by
  suffices h : ∑ m ∈ Finset.Icc 1 d, (supportRow p m).card ≤ p.support.card by exact_mod_cast h
  let S := (Finset.Icc 1 d).sigma (supportRow p)
  have he : S.card = ∑ m ∈ Finset.Icc 1 d, (supportRow p m).card := Finset.card_sigma _ _
  rw [← he]
  let f : (Σ _ : ℕ, ℕ) → Mono := fun z => ij z.1 z.2
  have hm : ∀ z ∈ S, z.2 ≤ z.1 ∧ f z ∈ p.support := by
    intro z hz
    have hv := Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hv.1),hv.2⟩
  apply Finset.card_le_card_of_injOn f (fun z hz => (hm z hz).2)
  intro z hz w hw h
  have h1 : z.1 = w.1 := (wt_ij (hm z hz).1).symm.trans
    ((congrArg wt h).trans (wt_ij (hm w hw).1))
  have h2 : z.2 = w.2 := (ij_first _ _).symm.trans ((congrArg (fun u : Mono => u 0) h).trans
    (ij_first _ _))
  cases z; cases w
  dsimp only at h1 h2
  subst h1; subst h2; rfl

lemma interior_bound (p : Bivariate) {m : ℕ} (hm : 1 ≤ m) :
    bill p m ≤ 4 * ((supportRow p m).card : ℤ) := by
  rw [bill_eq p hm]
  calc
    _ ≤ ∑ _j ∈ supportRow p m, (4 : ℤ) :=
      Finset.sum_le_sum (fun j _ => edit_le m j _ _)
    _ = _ := by simp [mul_comm]

lemma top_bound (p : Bivariate) {d : ℕ} (hd : 1 ≤ d) (he : ends p d) :
    bill p d ≤ 2 * ((supportRow p d).card : ℤ) := by
  rw [bill_eq p hd]
  calc
    _ ≤ ∑ _j ∈ supportRow p d, (2 : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [cost,row,he j,sign_zero]
      exact edit_last _ _ _
    _ = _ := by simp [mul_comm]

def flipAt (p : Bivariate) (m j : ℕ) : Prop :=
  0 < j ∧ j < m ∧
    ((0 < before p m j ∧ grid p m j < 0) ∨ (before p m j < 0 ∧ 0 < grid p m j))

structure Tight (p : Bivariate) (d : ℕ) : Prop where
  size : (d : ℤ) = 2 * (p.support.card : ℤ) - 3
  top : (supportRow p d).card = 2
  flip : ∀ m, 1 ≤ m → m < d → ∀ j ≤ m, ij m j ∈ p.support → flipAt p m j

lemma tight (p : Bivariate) {d : ℕ} (hd : 1 ≤ d) (hl : levels p d) (he : ends p d)
    (hsize : 2 * (p.support.card : ℤ) - 3 ≤ d) : Tight p d := by
  have two : 2 ≤ (supportRow p d).card := by
    obtain ⟨i,hi,j,hj,hij,ha,hb⟩ := final_two p hd hl he
    have hm : {i,j} ⊆ supportRow p d := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by assumption⟩
    simpa [Finset.card_pair hij.ne] using Finset.card_le_card hm
  have aux (f : ℕ → ℤ) : ∑ m ∈ Finset.Icc 1 d, f m =
      (∑ m ∈ Finset.Icc 1 (d-1), f m) + f d := by
    have h := Finset.sum_Icc_succ_top (show 1 ≤ d-1+1 by omega) f
    rwa [show d-1+1 = d by omega] at h
  have bound : ∀ m ∈ Finset.Icc 1 (d-1),
      bill p m ≤ 4 * ((supportRow p m).card : ℤ) :=
    fun _ hm => interior_bound p (Finset.mem_Icc.mp hm).1
  have ht := charges p hl he
  have hs := sizes p d
  have hu := top_bound p hd he
  rw [aux] at ht hs
  have hb := Finset.sum_le_sum bound
  rw [← Finset.mul_sum] at hb
  refine ⟨by omega,by omega,?_⟩
  intro m hm hmd j hj hp
  have hm' := (Finset.sum_eq_sum_iff_of_le bound).mp
    (by rw [← Finset.mul_sum]; omega) m (Finset.mem_Icc.mpr ⟨hm,by omega⟩)
  rw [bill_eq p hm] at hm'
  have hc : ∀ k ∈ supportRow p m, cost p m k ≤ (4 : ℤ) := fun k _ => edit_le _ _ _ _
  have hx := (Finset.sum_eq_sum_iff_of_le hc).mp
    (by simpa [mul_comm] using hm') j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
  exact edit_four hj hx

def axis (right : Bool) (m : ℕ) : ℕ := if right then m else 0

lemma axis_le (r : Bool) (m : ℕ) : axis r m ≤ m := by cases r <;> simp [axis]

lemma before_axis (p : Bivariate) (r : Bool) {m : ℕ} (hm : 1 ≤ m) :
    before p m (axis r m) = grid p (m-1) (axis r (m-1)) := by
  cases r
  · simp [axis,before]
  · simp [axis,before,show m ≠ 0 by omega,grid_out p (show m-1 < m by omega)]

lemma level_axis (p : Bivariate) (r : Bool) {d : ℕ}
    (h : ∀ m, 1 ≤ m → m < d → ij m (axis r m) ∉ p.support) :
    ∀ m < d, grid p m (axis r m) = 1 := by
  intro m hm
  induction m with
  | zero => simpa [axis] using grid_at_zero p
  | succ m ih =>
    have he : p.coeff (ij (m+1) (axis r (m+1))) = 0 := by
      by_contra hh
      exact h _ (by omega) hm (mem_support_iff.mpr hh)
    rw [grid_step p (by omega) (axis_le _ _), he, sub_zero, before_axis p r (by omega)]
    exact ih (by omega)

lemma Tight.no_axis {p : Bivariate} {d : ℕ} (ht : Tight p d) (r : Bool)
    (m : ℕ) (hm : 1 ≤ m) (hmd : m < d) : ij m (axis r m) ∉ p.support := by
  intro h
  have e := ht.flip m hm hmd (axis r m) (axis_le _ _) h
  unfold flipAt axis at e
  split at e <;> omega

lemma Tight.axis_coeff {p : Bivariate} {d : ℕ} (ht : Tight p d) (he : ends p d)
    (hd : 1 ≤ d) (r : Bool) : p.coeff (ij d (axis r d)) = 1 := by
  have h := grid_step p hd (axis_le r d)
  rw [he _,before_axis p r hd,level_axis p r (ht.no_axis r) _ (by omega)] at h
  linarith

lemma Tight.top_coeff {p : Bivariate} {d : ℕ} (ht : Tight p d) (he : ends p d)
    (hd : 1 ≤ d) (j : ℕ) (hj : j ≤ d) :
    p.coeff (ij d j) = if j = 0 ∨ j = d then 1 else 0 := by
  have h0 : p.coeff (ij d 0) = 1 := ht.axis_coeff he hd false
  have h1 : p.coeff (ij d d) = 1 := ht.axis_coeff he hd true
  split
  · rename_i h
    rcases h with rfl | rfl
    · exact h0
    · exact h1
  · rename_i h
    have hs : ({0,d} : Finset ℕ) = supportRow p d := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [supportRow, Finset.mem_filter, Finset.mem_range, mem_support_iff]
        rcases hk with rfl | rfl <;> simp [h0,h1]
      · rw [ht.top, Finset.card_pair (show 0 ≠ d by omega)]
    by_contra hh
    have hm : j ∈ supportRow p d :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), mem_support_iff.mpr hh⟩
    rw [← hs, Finset.mem_insert, Finset.mem_singleton] at hm
    exact h hm

lemma positive_tight (p : Bivariate) (d : ℕ) (hd : 1 ≤ d) (hdp : p.totalDegree = d)
    (hc : ∀ u, 0 ≤ p.coeff u) (he : ends p d) (hs : (d : ℤ) = 2 * (p.support.card : ℤ)-3) :
    Tight p d := by
  have hn : p.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u,hu,h⟩ := Finset.exists_mem_eq_sup' hn (fun u => u.sum fun _ n => n)
  have hw : wt u = d := by
    have hv : p.totalDegree = p.support.sup' hn (fun u => u.sum fun _ n => n) := by
      rw [MvPolynomial.totalDegree,Finset.sup'_eq_sup]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at h
    unfold wt
    omega
  refine tight p hd (levels_of_pos p d hd hc he ⟨u 0, ?_, ?_⟩) he hs.ge
  · unfold wt at hw; omega
  · rw [← hw,ij_wt]
    exact lt_of_le_of_ne (hc u) (mem_support_iff.mp hu).symm

/-! ## The whole pencil, including parameters with negative coefficients -/

def line (p q : Bivariate) (t : ℝ) : Bivariate := p + C t * q

lemma line_c (p q : Bivariate) (t : ℝ) (u : Mono) :
    (line p q t).coeff u = p.coeff u + t * q.coeff u := by
  simp only [line,coeff_add,coeff_C_mul]

def zeroTime (p q : Bivariate) (u : Mono) : ℝ := -p.coeff u / q.coeff u

lemma at_zeroTime (p q : Bivariate) {u : Mono} (hu : u ∈ q.support) :
    (line p q (zeroTime p q u)).coeff u = 0 := by
  rw [line_c,zeroTime,div_mul_cancel₀ _ (mem_support_iff.mp hu),add_neg_cancel]

lemma ends_above (p : Bivariate) {d : ℕ} (hd : p.totalDegree ≤ d) (he : ends p p.totalDegree) :
    ends p d := by
  induction d, hd using Nat.le_induction with
  | base => exact he
  | succ n hn ih =>
    intro j
    by_cases hj : j ≤ n+1
    · have hz : p.coeff (ij (n+1) j) = 0 := by
        by_contra hh
        have h := wt_le (mem_support_iff.mpr hh)
        rw [wt_ij hj] at h
        omega
      rw [grid_step p (by omega) hj,hz]
      unfold ends at ih
      simp [before,ih]
    · exact grid_out p (by omega)

structure Frame (p q : Bivariate) (extra : Mono) (d : ℕ) : Prop where
  hd : 1 ≤ d
  hp : p.totalDegree = d
  h0 : p.coeff 0 = 0
  he : ∀ x y : ℝ, x+y = 1 → MvPolynomial.eval ![x,y] p = 1
  base : Tight p d
  fresh : extra ∉ p.support
  nz : extra ≠ 0
  small : wt extra ≤ d
  sub : q.support ⊆ insert extra p.support
  van : ∀ x y : ℝ, x+y = 1 → MvPolynomial.eval ![x,y] q = 0

namespace Frame

variable {p q : Bivariate} {extra : Mono} {d : ℕ} (F : Frame p q extra d)
include F

lemma baseEnd : ends p d := F.hp ▸ ends_deg p F.h0 F.he

lemma avoids_zero : (0 : Mono) ∉ insert extra p.support := by
  simp [Ne.symm F.nz, mem_support_iff, F.h0]

lemma sub_line (s : ℝ) : (line p q s).support ⊆ insert extra p.support := by
  intro u hu
  by_contra hh
  have hm : u ∉ p.support := fun h => hh (Finset.mem_insert_of_mem h)
  have hn : u ∉ q.support := fun h => hh (F.sub h)
  have ha : p.coeff u = 0 := by simpa [mem_support_iff] using hm
  have hb : q.coeff u = 0 := by simpa [mem_support_iff] using hn
  exact mem_support_iff.mp hu (by simp [line_c,ha,hb])

lemma atMost {u : Mono} (hu : u ∈ insert extra p.support) : wt u ≤ d := by
  rcases Finset.mem_insert.mp hu with h | h
  · exact h.symm ▸ F.small
  · exact (wt_le h).trans F.hp.le

lemma lineEnd (s : ℝ) : ends (line p q s) d := by
  have hsize : (line p q s).totalDegree ≤ d := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro u hu
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    exact F.atMost (F.sub_line s hu)
  refine ends_above _ hsize (ends_deg _ ?_ ?_)
  · by_contra hh
    exact F.avoids_zero (F.sub_line s (mem_support_iff.mpr hh))
  · intro x y hxy
    simp [line,F.he x y hxy,F.van x y hxy]

lemma lineLevels (s : ℝ) : levels (line p q s) d := by
  -- The extra monomial can meet at most one of the two axes.
  obtain ⟨r,hr⟩ : ∃ r, ∀ m, 1 ≤ m → ij m (axis r m) ≠ extra := by
    by_cases hx : extra 0 = 0
    · refine ⟨true,fun m hm h => ?_⟩
      have h' := congrArg (fun u : Mono => u 0) h
      simp [ij,axis,exp2_apply_zero,hx] at h'
      omega
    · refine ⟨false,fun m _ h => hx ?_⟩
      rw [← h]
      exact exp2_apply_zero _ _
  have h : ∀ m, 1 ≤ m → m < d → ij m (axis r m) ∉ (line p q s).support := by
    intro m hm hmd hmem
    exact (Finset.mem_insert.mp (F.sub_line s hmem)).elim (hr m hm) (F.base.no_axis r m hm hmd)
  intro m hm
  exact ⟨axis r m,axis_le r m,by rw [level_axis _ r h m hm]; norm_num⟩

lemma at_root {u : Mono} (hu : u ∈ q.support) :
    Tight (line p q (zeroTime p q u)) d ∧
    (line p q (zeroTime p q u)).support = (insert extra p.support).erase u := by
  let s := zeroTime p q u
  have h : (line p q s).support ⊆ (insert extra p.support).erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_,F.sub_line s hv⟩
    rintro rfl
    exact mem_support_iff.mp hv (at_zeroTime p q hu)
  have hs : ((insert extra p.support).erase u).card = p.support.card := by
    rw [Finset.card_erase_of_mem (F.sub hu), Finset.card_insert_of_notMem F.fresh,
      Nat.add_sub_cancel]
  have hc := Finset.card_le_card h
  have hb := F.base.size
  have ht := tight _ F.hd (F.lineLevels s) (F.lineEnd s) (by omega)
  have ht' := ht.size
  have hle : ((insert extra p.support).erase u).card ≤ (line p q s).support.card := by omega
  exact ⟨ht,Finset.eq_of_subset_of_card_le h hle⟩

lemma other_root {u v : Mono} (hu : u ∈ q.support) (hv : v ∈ q.support) (hne : u ≠ v) :
    u ∈ (line p q (zeroTime p q v)).support := by
  rw [(F.at_root hv).2]
  exact Finset.mem_erase.mpr ⟨hne,F.sub hu⟩
end Frame

/-! ## The first and last degrees of the moving part -/
lemma fixed_coeff {q : Bivariate} {u : Mono} (h : u ∉ q.support) (p : Bivariate) (t : ℝ) :
    (line p q t).coeff u = p.coeff u := by
  have hz : q.coeff u = 0 := by simpa [mem_support_iff] using h
  simp [line_c,hz]

lemma lower_fixed (p q : Bivariate) {lo : ℕ} (hlo : 1 ≤ lo)
    (h : ∀ u ∈ q.support, lo ≤ wt u) (t : ℝ) :
    before (line p q t) lo = before p lo := by
  have ht : ∀ m < lo, grid (line p q t) m = grid p m := by
    intro m hm
    induction m with
    | zero =>
      funext j
      cases j with
      | zero => rw [grid_at_zero,grid_at_zero]
      | succ n => rw [grid_out _ (by omega),grid_out _ (by omega)]
    | succ m ih =>
      funext j
      by_cases hj : j ≤ m+1
      · have hne : ij (m+1) j ∉ q.support := by
          intro hk
          have he := h _ hk
          rw [wt_ij hj] at he
          omega
        rw [grid_step _ (by omega) hj,grid_step p (by omega) hj,fixed_coeff hne]
        simp only [before,Nat.add_sub_cancel,ih (by omega)]
      · rw [grid_out _ (by omega), grid_out _ (by omega)]
  funext j
  simp only [before, ht (lo-1) (by omega)]

lemma recover_row (a b : Bivariate) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j ≤ m, before a m j = before b m j) : grid a (m-1) = grid b (m-1) := by
  by_contra hn
  have hg : ∃ j < m, grid a (m-1) j ≠ grid b (m-1) j := by
    by_contra! he
    apply hn
    funext j
    by_cases hj : j < m
    · exact he j hj
    · rw [grid_out _ (by omega), grid_out _ (by omega)]
  have he : grid a (m-1) m = grid b (m-1) m := by
    rw [grid_out _ (by omega),grid_out _ (by omega)]
  obtain ⟨i,hi,_,_,_,he',_⟩ := two_children _ _ he hg
  exact he' (h i hi)

namespace Frame
variable {p q : Bivariate} {extra : Mono} {d : ℕ} (F : Frame p q extra d)
include F

lemma positive_deg {u : Mono} (hu : u ∈ q.support) : 1 ≤ wt u := by
  have hn := F.sub hu
  by_contra! h
  have hz : u = 0 := by
    unfold wt at h
    rw [← exp2_eta u,show u 0 = 0 by omega,show u 1 = 0 by omega,exp2_zero]
  exact F.avoids_zero (hz ▸ hn)

lemma upper_fixed {hi : ℕ} (hle : hi ≤ d) (h : ∀ u ∈ q.support, wt u ≤ hi) (t : ℝ) :
    grid (line p q t) hi = grid p hi := by
  have ht : ∀ k ≤ d-hi, grid (line p q t) (d-k) = grid p (d-k) := by
    intro k hk
    induction k with
    | zero =>
      funext j
      exact (F.lineEnd t j).trans (F.baseEnd j).symm
    | succ k ih =>
      rw [show d-(k+1) = d-k-1 by omega]
      refine recover_row _ _ (show 1 ≤ d-k by omega) ?_
      intro j hj
      have hn : ij (d-k) j ∉ q.support := by
        intro hm
        have hv := h _ hm
        rw [wt_ij hj] at hv
        omega
      have hg := congrFun (ih (by omega)) j
      rw [grid_step _ (by omega) hj,grid_step p (by omega) hj,fixed_coeff hn] at hg
      linarith only [hg]
  have h' := ht (d-hi) le_rfl
  rwa [show d-(d-hi) = hi by omega] at h'

lemma two_last {u : Mono} (hu : u ∈ q.support) (h : ∀ v ∈ q.support, wt v ≤ wt u) :
    ∃ v ∈ q.support, wt v = wt u ∧ v ≠ u := by
  let m := wt u
  let a := line p q 1
  have hm : 1 ≤ m := F.positive_deg hu
  have heq : grid a m = grid p m := F.upper_fixed (F.atMost (F.sub hu)) h 1
  have hdiff (j : ℕ) (hj : j ≤ m) :
      before a m j ≠ before p m j ↔ ij m j ∈ q.support := by
    have hv := congrFun heq j
    rw [grid_step _ hm hj,grid_step _ hm hj] at hv
    have hc : a.coeff (ij m j) = p.coeff (ij m j) + q.coeff (ij m j) := by
      simp [a,line_c]
    rw [mem_support_iff]
    constructor <;> intro hn hh <;> apply hn <;> linarith
  have hne : before a m (u 0) ≠ before p m (u 0) := by
    rw [hdiff (u 0) (by simp [m,wt])]
    simpa [m,ij_wt] using hu
  have hg : ∃ j < m, grid a (m-1) j ≠ grid p (m-1) j := by
    by_contra! he
    apply hne
    have hf : grid a (m-1) = grid p (m-1) := by
      funext j
      by_cases hj : j < m
      · exact he j hj
      · rw [grid_out _ (by omega),grid_out _ (by omega)]
    simp [before,hf]
  have ht : grid a (m-1) m = grid p (m-1) m := by
    rw [grid_out _ (by omega),grid_out _ (by omega)]
  obtain ⟨i,hi,j,hj,hij,ha,hb⟩ := two_children _ _ ht hg
  by_cases h0 : ij m i = u
  · refine ⟨_, (hdiff j hj).mp hb, wt_ij hj, ?_⟩
    intro hx
    have hh := congrArg (fun v : Mono => v 0) (hx.trans h0.symm)
    simp only [ij_first] at hh
    omega
  · exact ⟨_, (hdiff i hi).mp ha, wt_ij hi, h0⟩

lemma last_lt {u : Mono} (hu : u ∈ q.support) (h : ∀ v ∈ q.support, wt v ≤ wt u) :
    wt u < d := by
  obtain ⟨v,hv,hw,hn⟩ := F.two_last hu h
  have hd := F.atMost (F.sub hu)
  by_contra! hge
  have heq : d = wt u := by omega
  have h1 : ∀ w ∈ q.support, (line p q (zeroTime p q w)).coeff u =
      if u 0 = 0 ∨ u 0 = d then 1 else 0 := by
    intro w hh
    have hj : u 0 ≤ d := by simp [heq,wt]
    have hc := (F.at_root hh).1.top_coeff (F.lineEnd _) F.hd _ hj
    rwa [show ij d (u 0) = u by rw [heq,ij_wt]] at hc
  have hh := F.other_root hu hv hn.symm
  exact mem_support_iff.mp hh ((h1 v hv).trans ((h1 u hu).symm.trans (at_zeroTime p q hu)))

lemma earlier {u v : Mono} (hu : u ∈ q.support) (hv : v ∈ q.support)
    (hlo : ∀ w ∈ q.support, wt u ≤ wt w) (hhi : ∀ w ∈ q.support, wt w ≤ wt v) :
    wt u < wt v := by
  have h := hlo v hv
  by_contra! h'
  have he : wt v = wt u := by omega
  have hm := F.positive_deg hu
  have hj : u 0 ≤ wt u := by simp [wt]
  have e := congrFun (F.upper_fixed (F.atMost (F.sub hv)) hhi 1) (u 0)
  rw [he, grid_step _ hm hj,grid_step p hm hj,lower_fixed p q hm hlo,ij_wt,line_c,one_mul] at e
  exact mem_support_iff.mp hu (by linarith)
end Frame

/-! ## Three distinct extreme roots -/

def outside (a b c : ℝ) : Prop := (b < a ∧ c < a) ∨ (a < b ∧ a < c)

lemma outside_of_sign (a b c u v : ℝ) (ha : u + a*v = 0)
    (h : (0 < u + b*v ∧ 0 < u + c*v) ∨ (u + b*v < 0 ∧ u + c*v < 0)) :
    outside a b c := by
  rcases lt_trichotomy v 0 with hv | hv | hv
  · rcases h with h | h
    · left; constructor <;> apply lt_of_not_ge <;> intro hh <;> nlinarith
    · right; constructor <;> apply lt_of_not_ge <;> intro hh <;> nlinarith
  · subst v
    simp at ha h
    subst u
    simp at h
  · rcases h with h | h
    · right; constructor <;> apply lt_of_not_ge <;> intro hh <;> nlinarith
    · left; constructor <;> apply lt_of_not_ge <;> intro hh <;> nlinarith

lemma same_sign {a b : Bivariate} {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m)
    (ha : flipAt a m j) (hb : flipAt b m j)
    (he : before a m j = before b m j ∨ grid a m j = grid b m j) :
    (0 < a.coeff (ij m j) ∧ 0 < b.coeff (ij m j)) ∨
    (a.coeff (ij m j) < 0 ∧ b.coeff (ij m j) < 0) := by
  have ea := grid_step a hm hj
  have eb := grid_step b hm hj
  rcases ha.2.2 with ha | ha
  · left
    rcases hb.2.2 with hb | hb
    · constructor <;> linarith
    · rcases he with h | h <;> exfalso <;> linarith
  · right
    rcases hb.2.2 with hb | hb
    · rcases he with h | h <;> exfalso <;> linarith
    · constructor <;> linarith

namespace Frame
variable {p q : Bivariate} {extra : Mono} {d : ℕ} (F : Frame p q extra d)
include F

lemma extreme {u v w : Mono} (hu : u ∈ q.support) (hv : v ∈ q.support)
    (hw : w ∈ q.support) (huv : u ≠ v) (huw : u ≠ w) (hd : wt u < d)
    (h : (∀ z ∈ q.support, wt u ≤ wt z) ∨ (∀ z ∈ q.support, wt z ≤ wt u)) :
    outside (zeroTime p q u) (zeroTime p q v) (zeroTime p q w) := by
  let a := line p q (zeroTime p q v)
  let b := line p q (zeroTime p q w)
  have hm := F.positive_deg hu
  have hj : u 0 ≤ wt u := by simp [wt]
  have ha : flipAt a (wt u) (u 0) :=
    (F.at_root hv).1.flip _ hm hd _ hj (by rw [ij_wt]; exact F.other_root hu hv huv)
  have hb : flipAt b (wt u) (u 0) :=
    (F.at_root hw).1.flip _ hm hd _ hj (by rw [ij_wt]; exact F.other_root hu hw huw)
  have he : before a (wt u) (u 0) = before b (wt u) (u 0) ∨
      grid a (wt u) (u 0) = grid b (wt u) (u 0) := by
    rcases h with hl | hh
    · left; unfold a b
      rw [lower_fixed p q hm hl,lower_fixed p q hm hl]
    · right; unfold a b
      rw [F.upper_fixed hd.le hh,F.upper_fixed hd.le hh]
  have hc := same_sign hm hj ha hb he
  have h0 := at_zeroTime p q hu
  rw [line_c] at h0
  simp only [a,b,ij_wt,line_c] at hc
  exact outside_of_sign _ _ _ _ _ h0 hc

lemma rigid : q = 0 := by
  by_contra hn
  have hne : q.support.Nonempty := by
    by_contra he
    exact hn (MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he))
  obtain ⟨u,hu,hlo⟩ := Finset.exists_min_image q.support wt hne
  obtain ⟨v,hv,hhi⟩ := Finset.exists_max_image q.support wt hne
  obtain ⟨w,hw,hwt,hwv⟩ := F.two_last hv hhi
  have hlt := F.earlier hu hv hlo hhi
  have htop := F.last_lt hv hhi
  have huv : u ≠ v := fun he => hlt.ne (congrArg wt he)
  have huw : u ≠ w := fun he => hlt.ne ((congrArg wt he).trans hwt)
  have hhi' : ∀ z ∈ q.support, wt z ≤ wt w := by rw [hwt]; exact hhi
  have h₁ := F.extreme hu hv hw huv huw (hlt.trans htop) (Or.inl hlo)
  have h₂ := F.extreme hv hu hw huv.symm hwv.symm htop (Or.inr hhi)
  have h₃ := F.extreme hw hu hv huw.symm hwv (hwt.trans_lt htop) (Or.inr hhi')
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;> linarith
end Frame

/-- A sharp normalized support remains independent on adding any one
nonconstant monomial of degree at most the sharp degree. -/
theorem one_more (p : Bivariate) (hc : ∀ u, 0 ≤ p.coeff u)
    (h0 : p.coeff 0 = 0) (he : ∀ x y : ℝ, x+y = 1 → MvPolynomial.eval ![x,y] p = 1)
    (hs : (p.totalDegree : ℤ) = 2 * (p.support.card : ℤ) - 3)
    (extra : Mono) (hf : extra ∉ p.support) (hn : extra ≠ 0)
    (hsmall : extra 0 + extra 1 ≤ p.totalDegree)
    (q : Bivariate) (hq : q.support ⊆ insert extra p.support)
    (hvan : ∀ x y : ℝ, x+y = 1 → MvPolynomial.eval ![x,y] q = 0) : q = 0 := by
  have hd : 1 ≤ p.totalDegree := by omega
  have ht := positive_tight p _ hd rfl hc (ends_deg p h0 he) hs
  exact (show Frame p q extra p.totalDegree from
    ⟨hd,rfl,h0,he,ht,hf,hn,hsmall,hq,hvan⟩).rigid

end
end SharpRigidity

theorem result : OMA.R_oeis_a143109_R1.H2 := by
  intro p hc h0 he hs _
  exact SharpRigidity.one_more p hc h0 he hs

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a143109.main :=
  OMA.R_oeis_a143109_R1.main Child0.result Child1.result
