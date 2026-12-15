import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1_H2_R1

/-!
# A largest-prime test for a local totient histogram

For x=a/b take the left window [x−1/t,x) at t=2b n!. A pattern made entirely
of primes at most n cannot lie in this window. Both tx and its scaled
totient ratio are even integers, whereas the window has scaled width one.

Remove the largest prime p from each remaining squarefree pattern. Its
cofactor e has Euler product u=φ(e)/e. Deleting p raises the product by
u/p≤1/p. Every cofactor prime is strictly less than p, so the assumed
harmonic bound applies at radius 1/p. Chebyshev's bound and divergence of
the sum of reciprocals of primes then show that p>t/2 contributes o(1)
after normalization.

For p≤t/2 put A=bφ(e), J=A−ae. The remaining tests use integers:
J>0, pJ<A and t(A−pJ)≤bpe. If 4p²≤t, the only possible p is
⌊(A−1)/J⌋, with the subtraction accounting for the strict upper endpoint.
The remaining discrepancy is then 1 plus the remainder of A−1 modulo J.
Thus the two open estimates concern a single candidate prime per cofactor
and primes in an explicit interval in the intermediate range. The second
estimate is conditional: if the full histogram has a finite positive limit,
the intermediate primes need only have a limiting contribution smaller than
that limit. In particular they may carry positive mass.
-/

namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1

open Filter Finset Topology
open scoped Classical

/-- On the factorial scales the weighted sum from the single candidate
prime per cofactor has no finite positive limit. -/
def H1 : Prop :=
  ∀ q : ℚ, let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (Squarefree q.den ∧ q.den.Coprime M) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      let T (n : ℕ) := 2*q.den*n.factorial
      let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
      let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
      let e (E : Finset ℕ) := ∏ z ∈ E,z
      let A (E : Finset ℕ) := q.den*(e E).totient
      let J (E : Finset ℕ) := A E - q.num.toNat*e E
      let w (p : ℕ) (E : Finset ℕ) := ((p * e E : ℕ):ℝ)⁻¹
      let c (E : Finset ℕ) := (A E-1)/J E
      ∀ v : ℝ, 0<v → ¬Tendsto (fun n : ℕ =>
        ((T n:ℝ)*r (Q (T n))) * (∑ E ∈ (Q (T n)).powerset.filter (fun E =>
          c E ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ 4*p^2≤T n) ∧
          E ⊆ (Q (T n)).filter (· < c E) ∧ ¬c E∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E<A E ∧ T n*((A E-1)%J E+1) ≤ q.den*c E*e E), w (c E) E)) atTop (𝓝 v)

/-- If the left histogram has a positive limit, the intermediate primes
on factorial scales have a limiting contribution strictly below it. -/
def H2 : Prop :=
  ∀ q : ℚ, let x : ℝ := q
    x ∈ Set.Ioo (1/2:ℝ) 1 → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    ∀ M : ℕ, 0<M → 2∣M → (Squarefree q.den ∧ q.den.Coprime M) → (∀ p : ℕ, p.Prime → ((p:ℝ)-1)/p<x → p∣M) →
      (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
        (∀ d∈D, 0<d) → (∀ d∈D, Nat.Coprime d M) →
        (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
        (∀ d∈D, ∀ p∈d.primeFactors,h*(p:ℝ)<1) →
        (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
        (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
      let T (n : ℕ) := 2*q.den*n.factorial
      let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
      let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
      let e (E : Finset ℕ) := ∏ z ∈ E,z
      let A (E : Finset ℕ) := q.den*(e E).totient
      let J (E : Finset ℕ) := A E - q.num.toNat*e E
      let good (t p : ℕ) (E : Finset ℕ) :=
        ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E < A E ∧
        p*J E < A E ∧ t*(A E-p*J E) ≤ q.den*p*e E
      let w (p : ℕ) (E : Finset ℕ) := ((p * e E : ℕ):ℝ)⁻¹
      ∀ v : ℝ, 0<v →
        Tendsto (fun t : ℕ => ((t:ℝ)*r (Q t)) *
          ∑ D ∈ (Q t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧
            x-1/(t:ℝ) ≤ r D ∧ r D<x ∧ 0<D.card), ((e D:ℕ):ℝ)⁻¹) atTop (𝓝 v) →
        ∃ d : ℝ, d<v ∧ Tendsto (fun n : ℕ =>
          ((T n:ℝ)*r (Q (T n))) * (∑ p ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ ¬4*p^2≤T n),
            ∑ E ∈ ((Q (T n)).filter (· < p)).powerset.filter (good (T n) p), w p E)) atTop (𝓝 d)


namespace E50Cofactor

lemma maxPrime_weight {M t p : ℕ} {x C δ : ℝ} (hp : p.Prime) (hpt : p ≤ t)
    (hδ : 1 / (p : ℝ) < δ)
    (weights : ∀ h : ℝ, 0 < h → h < δ → ∀ A : Finset ℕ,
      (∀ d ∈ A, 0 < d) → (∀ d ∈ A, Nat.Coprime d M) →
      (∀ d ∈ A, ∏ u ∈ d.primeFactors, u = d) →
      (∀ d ∈ A, ∀ u ∈ d.primeFactors, h * (u : ℝ) < 1) →
      (∀ d ∈ A, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ A, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹))
    (S : Finset (Finset ℕ)) (occurs : ∀ D ∈ S, p ∈ D)
    (factors : ∀ D ∈ S, ∀ u ∈ D, Nat.Prime u ∧ u ≤ p ∧ ¬ u ∣ M)
    (window : ∀ D ∈ S,
      x - 1 / (t : ℝ) ≤ ∏ u ∈ D, (1 - 1 / (u : ℝ)) ∧
      ∏ u ∈ D, (1 - 1 / (u : ℝ)) ≤ x) :
    (∑ D ∈ S, ((∏ u ∈ D, u : ℕ) : ℝ)⁻¹) ≤
      (p : ℝ)⁻¹ * (C * (1 / (p : ℝ)) * (1 + Real.log p)) := by
  classical
  let d (D : Finset ℕ) : ℕ := ∏ u ∈ D.erase p, u
  let g (D : Finset ℕ) : ℝ := ∏ u ∈ D, (1 - 1 / (u : ℝ))
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have invp : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have primeErase {D : Finset ℕ} (hD : D ∈ S) (u : ℕ) (hu : u ∈ D.erase p) :
      u.Prime := (factors D hD u (Finset.mem_of_mem_erase hu)).1
  have recover {D : Finset ℕ} (hD : D ∈ S) : (d D).primeFactors = D.erase p :=
    Nat.primeFactors_prod (primeErase hD)
  have dpos {D : Finset ℕ} (hD : D ∈ S) : 0 < d D :=
    Finset.prod_pos fun u hu => (primeErase hD u hu).pos
  have ineq := weights (1 / (p : ℝ)) invp hδ (S.image d)
  have bound : (∑ n ∈ S.image d, (n : ℝ)⁻¹) ≤
      C * (1 / (p : ℝ)) * (1 + Real.log p) := by
    simp only [one_div, inv_inv] at ineq ⊢
    apply ineq
    · intro n hn
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      exact dpos hD
    · intro n hn
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      exact Nat.coprime_prod_left_iff.mpr fun u hu =>
        (primeErase hD u hu).coprime_iff_not_dvd.mpr
          (factors D hD u (Finset.mem_of_mem_erase hu)).2.2
    · intro n hn
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      rw [recover hD]
    · intro n hn u hu
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      rw [recover hD] at hu
      have h := Finset.mem_erase.mp hu
      rw [← div_eq_inv_mul]
      have hlt : u < p := lt_of_le_of_ne (factors D hD u h.2).2.1 h.1
      exact (div_lt_one ppos).mpr (by exact_mod_cast hlt)
    · intro n hn
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hn
      have hr : ((d D).totient : ℝ) / d D = g (D.erase p) := by
        have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (d D))
        push_cast at h
        rw [recover hD] at h
        have hn : ((d D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (dpos hD).ne'
        apply (div_eq_iff hn).mpr
        simpa [g, one_div, mul_comm] using h
      rw [hr]
      have nonneg (u : ℕ) (hu : u ∈ D.erase p) : 0 ≤ 1 - 1 / (u : ℝ) := by
        have hh := primeErase hD u hu
        have hpos : (0 : ℝ) < u := by exact_mod_cast hh.pos
        exact sub_nonneg.mpr ((div_le_one hpos).mpr (by exact_mod_cast hh.one_le))
      have hge : 0 ≤ g (D.erase p) := Finset.prod_nonneg nonneg
      have hle : g (D.erase p) ≤ 1 :=
        Finset.prod_le_one nonneg (fun u _ => sub_le_self _ (by positivity))
      have heq : (1 - 1 / (p : ℝ)) * g (D.erase p) = g D :=
        D.mul_prod_erase (fun u : ℕ => 1 - 1 / (u : ℝ)) (occurs D hD)
      have hdif : g (D.erase p) - g D = (1 / (p : ℝ)) * g (D.erase p) := by
        rw [← heq]; ring
      have hh := window D hD
      change x - 1 / (t : ℝ) ≤ g D ∧ g D ≤ x at hh
      have ht := one_div_le_one_div_of_le ppos (show (p : ℝ) ≤ t by exact_mod_cast hpt)
      have low := mul_nonneg invp.le hge
      have high := mul_le_mul_of_nonneg_left hle invp.le
      rw [← hdif] at low high
      rw [← one_div, abs_le]
      constructor <;> linarith
  have inj : Set.InjOn d (↑S : Set (Finset ℕ)) := by
    intro D hD E hE he
    have same := congrArg Nat.primeFactors he
    rw [recover hD, recover hE] at same
    simpa [Finset.insert_erase (occurs D hD), Finset.insert_erase (occurs E hE)] using
      congrArg (insert p) same
  calc
    _ = (p : ℝ)⁻¹ * (∑ D ∈ S, (d D : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D hD
      have heq : p * d D = ∏ u ∈ D, u := D.mul_prod_erase (fun u : ℕ => u) (occurs D hD)
      rw [← heq, Nat.cast_mul, mul_inv_rev, mul_comm]
    _ = (p : ℝ)⁻¹ * (∑ n ∈ S.image d, (n : ℝ)⁻¹) := by
      rw [Finset.sum_image inj]
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

end E50Cofactor

open Filter Finset Topology
open scoped Classical

namespace E50Tail

theorem product_tendsto_zero :
    Tendsto (fun t : ℕ => ∏ p ∈ (range (t+1)).filter Nat.Prime, (1-1/(p:ℝ)))
      atTop (𝓝 0) := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1:ℝ)/p)
  have fpos (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => by positivity) p
  have divg := (not_summable_iff_tendsto_nat_atTop_of_nonneg fpos).mp not_summable_one_div_on_primes
  have grow : Tendsto (fun t : ℕ => ∑ p ∈ (range (t+1)).filter Nat.Prime, (1:ℝ)/p)
      atTop atTop := by
    apply (divg.comp (tendsto_add_atTop_nat 1)).congr
    intro t
    change (∑ p ∈ range (t+1),f p) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [f, Set.indicator, h]
  have ult := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply squeeze_zero (fun t => Finset.prod_nonneg (fun p hp => ?_)) (fun t => ?_) ult
  · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one₀ (lt_of_lt_of_le zero_lt_one hp')).mpr hp')
  · change _ ≤ Real.exp (-(∑ p ∈ (range (t+1)).filter Nat.Prime, (1:ℝ)/p))
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod _ (fun p _ => Real.one_sub_le_exp_neg _)
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one₀ (lt_of_lt_of_le zero_lt_one hp')).mpr hp')

theorem large_prime_tail (A : ℕ) (hA : 0 < A) :
    Tendsto (fun t : ℕ =>
      ((t:ℝ) * ∏ p ∈ (range (t+1)).filter Nat.Prime,(1-1/(p:ℝ))) *
        ∑ p ∈ (Finset.Ioc (t/A) t).filter Nat.Prime,(1/(p:ℝ)^2) * (1+Real.log p))
      atTop (𝓝 0) := by
  let P (t : ℕ) := ∏ p ∈ (range (t+1)).filter Nat.Prime,(1-1/(p:ℝ))
  have ppos (t : ℕ) : 0 ≤ P t := by
    apply prod_nonneg
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one₀ (lt_of_lt_of_le zero_lt_one hp')).mpr hp')
  let K := 2*(Real.log 4+1)*(A:ℝ)^2
  have tend : Tendsto (fun t : ℕ => P t * K) atTop (𝓝 0) := by
    simpa [P] using product_tendsto_zero.mul_const K
  apply squeeze_zero' _ _ tend
  · filter_upwards with t
    apply mul_nonneg (mul_nonneg (by positivity) (ppos t))
    apply Finset.sum_nonneg
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    have := Real.log_nonneg hp'
    positivity
  · have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have cheb := casts.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) one_pos)
    have logs := (Real.tendsto_log_atTop.comp casts).eventually_ge_atTop 1
    filter_upwards [cheb, logs, eventually_ge_atTop 1] with t hπ hlog ht
    simp only [Nat.floor_natCast] at hπ
    change 1 ≤ Real.log (t:ℝ) at hlog
    have tpos : (0:ℝ) < t := by exact_mod_cast ht
    have logpos : 0 < Real.log (t:ℝ) := by linarith
    let s := (Finset.Ioc (t/A) t).filter Nat.Prime
    have ct : s.card ≤ Nat.primeCounting t := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
    have per (p : ℕ) (hp : p ∈ s) :
        (1/(p:ℝ)^2)*(1+Real.log p) ≤ ((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t) := by
      obtain ⟨hi,pr⟩ := Finset.mem_filter.mp hp
      obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
      have ap : t < p * A := (Nat.div_lt_iff_lt_mul hA).mp lo
      have ap' : (t:ℝ) ≤ (p:ℝ)*A := by exact_mod_cast ap.le
      have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
      have lp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pr.one_lt.le)
      have mon := Real.log_le_log pp (show (p:ℝ)≤t by exact_mod_cast up)
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      rw [div_le_div_iff₀ (sq_pos_of_pos pp) (sq_pos_of_pos tpos)]
      simpa only [one_mul,mul_one,mul_pow,mul_comm] using (pow_le_pow_left₀ tpos.le ap' 2)
    have ss : (∑ p ∈ s,(1/(p:ℝ)^2)*(1+Real.log p)) ≤
        (Nat.primeCounting t:ℝ) * (((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t)) := by
      calc _ ≤ ∑ _p ∈ s, ((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t) := Finset.sum_le_sum per
           _ = (s.card:ℝ) * (((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t)) := by simp
           _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ct) (by positivity)
    have final : (t:ℝ)*(∑ p ∈ s,(1/(p:ℝ)^2)*(1+Real.log p)) ≤ K := by
      calc _ ≤ (t:ℝ)*((Nat.primeCounting t:ℝ)*(((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t))) :=
             mul_le_mul_of_nonneg_left ss tpos.le
           _ ≤ (t:ℝ)*(((Real.log 4+1)*t/Real.log t)*(((A:ℝ)^2/(t:ℝ)^2)*(2*Real.log t))) := by
             gcongr
           _ = K := by dsimp [K]; field_simp
    calc _ = P t * ((t:ℝ)*(∑ p ∈ s,(1/(p:ℝ)^2)*(1+Real.log p))) := by dsimp [P,s]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left final (ppos t)

end E50Tail

open Finset
open scoped Classical

theorem sum_by_largest_above (Q : Finset ℕ) (F : Finset (Finset ℕ)) (m : ℕ)
    (hQ : ∀ D ∈ F, D ⊆ Q) (w : Finset ℕ → ℝ) :
    (∑ D ∈ F.filter (fun D => ∃ z ∈ D, m < z), w D) =
      ∑ p ∈ Q.filter (fun p => m < p),
        ∑ D ∈ F.filter (fun D => p ∈ D ∧ ∀ z ∈ D, z ≤ p), w D := by
  classical
  let tag (D : Finset ℕ) := if h : D.Nonempty then D.max' h else 0
  have is_tag {D : Finset ℕ} (h : D.Nonempty) (p : ℕ) :
      tag D = p ↔ p ∈ D ∧ ∀ z ∈ D, z ≤ p := by
    simpa only [tag, dif_pos h] using D.max'_eq_iff h p
  have counted {D : Finset ℕ} (hD : D ∈ F) :
      (∃ z ∈ D, m < z) ↔ tag D ∈ Q.filter (fun p => m < p) := by
    constructor
    · rintro ⟨z, hz, hmz⟩
      obtain ⟨hit, maxes⟩ := (is_tag ⟨z, hz⟩ (tag D)).mp rfl
      exact mem_filter.mpr ⟨hQ D hD hit, lt_of_lt_of_le hmz (maxes z hz)⟩
    · intro h
      have hmt := (mem_filter.mp h).2
      by_cases hn : D.Nonempty
      · exact ⟨tag D, ((is_tag hn _).mp rfl).1, hmt⟩
      · simp [tag, hn] at hmt
  calc
    _ = ∑ D ∈ F.filter (fun D => tag D ∈ Q.filter (fun p => m < p)), w D := by
      rw [Finset.filter_congr (fun D hD => counted hD)]
    _ = ∑ p ∈ Q.filter (fun p => m < p), ∑ D ∈ F.filter (fun D => tag D = p), w D :=
      (Finset.sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      apply Finset.filter_congr
      intro D hD
      by_cases hn : D.Nonempty
      · exact is_tag hn p
      · have : p ≠ 0 := Nat.ne_of_gt ((mem_filter.mp hp).2.trans_le' (Nat.zero_le m))
        simp [tag, Finset.not_nonempty_iff_eq_empty.mp hn, Ne.symm this]

open Filter Finset Topology
open scoped Classical

namespace E50High

theorem upper_half_vanishes {M : ℕ} {x C δ : ℝ} (hδ : 0 < δ)
    (weights : ∀ h : ℝ, 0 < h → h < δ → ∀ A : Finset ℕ,
      (∀ d ∈ A, 0 < d) → (∀ d ∈ A, Nat.Coprime d M) →
      (∀ d ∈ A, ∏ u ∈ d.primeFactors, u = d) →
      (∀ d ∈ A, ∀ u ∈ d.primeFactors, h * (u : ℝ) < 1) →
      (∀ d ∈ A, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ A, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) :
    let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
    let r (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
    let F (t : ℕ) := (Q t).powerset.filter (fun D =>
      (∀ p∈D, ¬p∣M) ∧ x - 1/(t:ℝ) ≤ r D ∧ r D < x ∧ 0 < D.card)
    Tendsto (fun t : ℕ => ((t:ℝ)*r (Q t)) *
      ∑ D ∈ (F t).filter (fun D => ∃ z ∈ D, t/2 < z), ((∏ p ∈ D,p:ℕ):ℝ)⁻¹)
      atTop (𝓝 0) := by
  intro Q r F
  let w (D : Finset ℕ) := ((∏ p ∈ D,p:ℕ):ℝ)⁻¹
  have Ppos (t : ℕ) : 0 ≤ r (Q t) := by
    apply Finset.prod_nonneg
    intro p hp
    have pr := (Finset.mem_filter.mp hp).2
    have pp : (0 : ℝ) < p := by exact_mod_cast pr.pos
    exact sub_nonneg.mpr ((div_le_one pp).mpr (by exact_mod_cast pr.one_le))
  have tail := (E50Tail.large_prime_tail 2 (by decide)).mul_const C
  rw [zero_mul] at tail
  apply squeeze_zero' _ _ tail
  · filter_upwards with t
    apply mul_nonneg (mul_nonneg (by positivity) (Ppos t))
    exact Finset.sum_nonneg fun D _ => by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop (2*N)] with t ht
  have hsub (D) (hD : D ∈ F t) : D ⊆ Q t :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have eqQ : (Q t).filter (fun p => t/2 < p) = (Finset.Ioc (t/2) t).filter Nat.Prime := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨up,pr⟩,lo⟩; exact ⟨⟨lo, by omega⟩, pr⟩
    · rintro ⟨⟨lo,up⟩,pr⟩; exact ⟨⟨by omega,pr⟩,lo⟩
  change ((t:ℝ)*r (Q t)) * (∑ D ∈ (F t).filter (fun D => ∃ z ∈ D, t/2 < z), w D) ≤
    ((t:ℝ)*r (Q t) * (∑ p ∈ (Finset.Ioc (t/2) t).filter Nat.Prime,
      (1 / (p:ℝ)^2) * (1 + Real.log p))) * C
  rw [sum_by_largest_above (Q t) (F t) (t/2) hsub w, eqQ, mul_assoc ((t:ℝ)*r (Q t))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (Ppos t))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hb,pr⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hb
  have np : N < p := by omega
  have large : 1 / δ < (p:ℝ) := hN.trans (by exact_mod_cast np)
  have pd : 1 / (p:ℝ) < δ := by
    have pp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    rw [div_lt_iff₀ pp]
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp large
  let S := (F t).filter (fun D => p ∈ D ∧ ∀ z ∈ D, z ≤ p)
  have hit (D) (hD : D ∈ S) : p ∈ D := (Finset.mem_filter.mp hD).2.1
  have fs (D) (hD : D ∈ S) (u) (hu : u ∈ D) : Nat.Prime u ∧ u ≤ p ∧ ¬u ∣ M := by
    obtain ⟨hF,_,hmax⟩ := Finset.mem_filter.mp hD
    exact ⟨(Finset.mem_filter.mp (hsub D hF hu)).2, hmax u hu,
      (Finset.mem_filter.mp hF).2.1 u hu⟩
  have win (D) (hD : D ∈ S) : x - 1/(t:ℝ) ≤ r D ∧ r D ≤ x := by
    obtain ⟨hF,_,_⟩ := Finset.mem_filter.mp hD
    obtain ⟨_,low,high,_⟩ := (Finset.mem_filter.mp hF).2
    exact ⟨low, high.le⟩
  calc
    _ ≤ (p:ℝ)⁻¹ * (C * (1 / (p:ℝ)) * (1 + Real.log p)) :=
      E50Cofactor.maxPrime_weight pr up pd weights S hit fs win
    _ = _ := by simp only [one_div]; ring
end E50High
open Finset
open scoped Classical

theorem cofactor_interval {p t u x : ℝ} (hp : 2 ≤ p) (hpt : 2*p ≤ t)
    (hx : 1/2 < x) :
    (x - 1/t ≤ u*(1-1/p) ∧ u*(1-1/p) < x) ↔
      (x < u ∧ p < u/(u-x) ∧ u ≤ p*(u-x+1/t)) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hpt' : p * (1/t) ≤ 1/2 := by
    rw [mul_one_div, div_le_div_iff₀ ht0 (by norm_num : (0:ℝ)<2)]
    linarith
  rw [mul_sub, mul_one, mul_one_div]
  constructor
  · rintro ⟨hl,hh⟩
    have low := (div_le_iff₀ hp0).mp (show u/p ≤ u-x+1/t by linarith)
    have hi := (lt_div_iff₀ hp0).mp (show u-x < u/p by linarith)
    have ux : x<u := by
      by_contra! h
      nlinarith [mul_nonneg (show 0≤p-1 by linarith) (sub_nonneg.mpr h)]
    exact ⟨ux, (lt_div_iff₀ (sub_pos.mpr ux)).mpr (by linarith), by linarith⟩
  · rintro ⟨ux,hi,lo⟩
    have h := (lt_div_iff₀ (sub_pos.mpr ux)).mp hi
    have h' := (lt_div_iff₀ hp0).mpr (show (u-x)*p<u by linarith)
    have l := (div_le_iff₀ hp0).mpr (show u≤(u-x+1/t)*p by linarith)
    exact ⟨by linarith, by linarith⟩

theorem pin_removed_factor {x u p t : ℝ} (hx : 1 / 2 < x) (hp : 2 ≤ p)
    (ht : 4 * p ^ 2 ≤ t) (hlo : x - 1 / t ≤ u * (1 - 1 / p))
    (hhi : u * (1 - 1 / p) < x) :
    x < u ∧ p < u / (u - x) ∧ u / (u - x) ≤ p + 1 := by
  have hp0 : 0 < p := by linarith
  have ht16 : 16 ≤ t := by nlinarith [sq_nonneg (p - 2)]
  have ht0 : 0 < t := by linarith
  have hinv : 1 / t ≤ 1 / 16 := by
    apply (div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 16)).mpr
    linarith
  have hfac : 0 ≤ 1 - 1 / p := by
    have := (div_le_iff₀ hp0).2 (show 1 ≤ 1 * p by linarith)
    linarith
  have hu : 0 < u := by
    by_contra! hu
    have := mul_nonpos_of_nonpos_of_nonneg hu hfac
    linarith
  rw [mul_sub, mul_one, mul_one_div] at hlo hhi
  have hu38 : 3 / 8 ≤ u := by linarith [div_pos hu hp0]
  have hpt : p * (p + 1) ≤ u * t := by
    have h1 := mul_le_mul_of_nonneg_right hu38 ht0.le
    have h2 := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3 / 8)
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp)]
  have hscale : (p + 1) / t ≤ u / p :=
    (div_le_div_iff₀ ht0 hp0).mpr (by linarith)
  have hstrict : 1 / t < (p + 1) / t := by
    apply (div_lt_div_iff_of_pos_right ht0).mpr
    linarith
  have hux : 0 < u - x := by linarith
  refine ⟨by linarith, (lt_div_iff₀ hux).mpr ?_, (div_le_iff₀ hux).mpr ?_⟩
  · have := (lt_div_iff₀ hp0).mp (show u - x < u / p by linarith)
    linarith
  · have ha : u / p - 1 / t ≤ u - x := by linarith
    calc
      u = (p + 1) * (u / p) - u / p := by field_simp; ring
      _ ≤ (p + 1) * (u / p - 1 / t) := by
        rw [mul_sub, mul_one_div]
        linarith
      _ ≤ (p + 1) * (u - x) := mul_le_mul_of_nonneg_left ha (by linarith)

theorem ceil_removed_factor {x u t : ℝ} {p : ℕ} (hx : 1 / 2 < x) (hp : 2 ≤ p)
    (ht : 4 * (p : ℝ) ^ 2 ≤ t) (hlo : x - 1 / t ≤ u * (1 - 1 / p))
    (hhi : u * (1 - 1 / p) < x) :
    ⌈u / (u - x)⌉₊ = p + 1 := by
  have h := pin_removed_factor hx (by exact_mod_cast hp) ht hlo hhi
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    simpa using h.2.2
  · exact Nat.lt_ceil.mpr h.2.1

open Finset
open scoped Classical

namespace E50Arith

lemma shell_iff {p t M : ℕ} {x : ℝ} {E : Finset ℕ}
    (pr : p.Prime) (small : p ≤ t/2) (hx : 1/2 < x) (fresh : p ∉ E) :
    let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
    ((∀ z ∈ insert p E, ¬ z ∣ M) ∧ x - 1/(t:ℝ) ≤ r (insert p E) ∧
        r (insert p E) < x ∧ 0 < (insert p E).card) ↔
      (¬p ∣ M ∧ (∀ z ∈ E, ¬ z ∣ M) ∧ x < r E ∧
        (p:ℝ) < r E/(r E-x) ∧ r E ≤ (p:ℝ)*(r E-x+1/t)) := by
  intro r
  have hp : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  have hpt : (2:ℝ)*p ≤ t := by exact_mod_cast (show 2*p ≤ t by omega)
  have interval := cofactor_interval (u:=r E) hp hpt hx
  have ri : r (insert p E) = r E * (1-1/(p:ℝ)) := by
    simp [r, Finset.prod_insert fresh, mul_comm]
  rw [ri]
  constructor
  · rintro ⟨avoid, lo, hi, _⟩
    exact ⟨avoid p (mem_insert_self ..), fun z hz => avoid z (mem_insert_of_mem hz),
      interval.mp ⟨lo,hi⟩⟩
  · rintro ⟨away, avoid, h⟩
    obtain ⟨lo,hi⟩ := interval.mpr h
    refine ⟨?_, lo, hi, Finset.card_pos.mpr ⟨p, mem_insert_self ..⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact away
    · exact avoid z hz

lemma shell_ceil {p t : ℕ} {x u : ℝ} (pr : p.Prime) (hx : 1/2 < x)
    (tiny : 4*p^2 ≤ t) (h : x < u ∧ (p:ℝ) < u/(u-x) ∧ u ≤ (p:ℝ)*(u-x+1/t)) :
    p = ⌈u/(u-x)⌉₊ - 1 := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  have ht : 4*(p:ℝ)^2 ≤ t := by exact_mod_cast tiny
  have hpt : (2:ℝ)*p ≤ t := by nlinarith [sq_nonneg ((p:ℝ)-1)]
  obtain ⟨lo,hi⟩ := (cofactor_interval hp hpt hx).mpr h
  rw [ceil_removed_factor hx pr.two_le ht lo hi]
  omega

lemma insert_weight {p : ℕ} {E : Finset ℕ} (fresh : p ∉ E) :
    ((∏ z ∈ insert p E, z : ℕ) : ℝ)⁻¹ = ((p * ∏ z ∈ E, z : ℕ) : ℝ)⁻¹ := by
  rw [Finset.prod_insert fresh]

end E50Arith

open Finset
open scoped Classical

theorem sum_erase_largest (Q : Finset ℕ) {p : ℕ} (hpQ : p ∈ Q)
    (S : Finset ℕ → Prop) (w : Finset ℕ → ℝ) :
    (∑ D ∈ (Q.powerset.filter S).filter (fun D => p ∈ D ∧ ∀ z ∈ D, z ≤ p), w D) =
      ∑ E ∈ (Q.filter (fun z => z < p)).powerset.filter (fun E => S (insert p E)),
        w (insert p E) := by
  classical
  refine Finset.sum_bij' (fun D _ => D.erase p) (fun E _ => insert p E) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDS, hpD, hmax⟩
    rcases Finset.mem_filter.mp hDS with ⟨hsub, hS⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro z hz
      obtain ⟨hne, hzD⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mp hsub hzD, lt_of_le_of_ne (hmax z hzD) hne⟩
    · simpa only [Finset.insert_erase hpD] using hS
  · intro E hE
    obtain ⟨hsub, hS⟩ := Finset.mem_filter.mp hE
    have hE' := Finset.mem_powerset.mp hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hS⟩,
      Finset.mem_insert_self _ _, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hpQ
      · exact (Finset.mem_filter.mp (hE' h)).1
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact le_rfl
      · exact (Finset.mem_filter.mp (hE' h)).2.le
  · intro D hD
    exact Finset.insert_erase (Finset.mem_filter.mp hD).2.1
  · intro E hE
    refine Finset.erase_insert ?_
    intro hp
    exact (lt_irrefl p) (Finset.mem_filter.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hp)).2
  · intro D hD
    rw [Finset.insert_erase (Finset.mem_filter.mp hD).2.1]

open Finset
open scoped Classical

theorem sum_largest_shell (Q : Finset ℕ) (S : Finset ℕ → Prop) (B : ℕ → Prop)
    (w : Finset ℕ → ℝ) :
    (∑ D ∈ (Q.powerset.filter S).filter
        (fun D => ∃ p ∈ D, (∀ z ∈ D, z ≤ p) ∧ B p), w D) =
      ∑ p ∈ Q.filter B, ∑ E ∈ (Q.filter (· < p)).powerset.filter
        (fun E => S (insert p E)), w (insert p E) := by
  classical
  let F := Q.powerset.filter S
  let largest (p : ℕ) (D : Finset ℕ) := p ∈ D ∧ ∀ z ∈ D, z ≤ p
  calc
    _ = ∑ D ∈ F, ∑ p ∈ Q.filter B, if largest p D then w D else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro D hD
      have sub : D ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
      by_cases good : ∃ p ∈ D, (∀ z ∈ D, z ≤ p) ∧ B p
      · rw [if_pos good]
        obtain ⟨p,hp,hm,hB⟩ := good
        rw [
          Finset.sum_eq_single_of_mem p (Finset.mem_filter.mpr ⟨sub hp,hB⟩)]
        · rw [if_pos (show largest p D from ⟨hp,hm⟩)]
        · intro q hq hne
          apply if_neg
          rintro ⟨hqD,hqm⟩
          exact hne (le_antisymm (hm q hqD) (hqm p hp))
      · rw [if_neg good]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        exact if_neg (fun h => good ⟨p,h.1,h.2,(Finset.mem_filter.mp hp).2⟩)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      exact sum_erase_largest Q (Finset.mem_filter.mp hp).1 S w

theorem sum_determined_prime (Q P : Finset ℕ) (s : ℕ → Finset ℕ → Prop)
    (cand : Finset ℕ → ℕ) (w : ℕ → Finset ℕ → ℝ)
    (unique : ∀ p ∈ P, ∀ E ⊆ Q.filter (· < p), s p E → p = cand E) :
    (∑ p ∈ P, ∑ E ∈ (Q.filter (· < p)).powerset.filter (s p), w p E) =
      ∑ E ∈ Q.powerset.filter (fun E => cand E ∈ P ∧ E ⊆ Q.filter (· < cand E) ∧ s (cand E) E),
        w (cand E) E := by
  classical
  have lift_sets (p : ℕ) : (Q.filter (· < p)).powerset.filter (s p) =
      Q.powerset.filter (fun E => E ⊆ Q.filter (· < p) ∧ s p E) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨fun z hz => (Finset.mem_filter.mp (h.1 hz)).1,h⟩, And.right⟩
  simp_rw [lift_sets,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  by_cases good : cand E ∈ P ∧ E ⊆ Q.filter (· < cand E) ∧ s (cand E) E
  · rw [if_pos good, Finset.sum_eq_single_of_mem (cand E) good.1,
      if_pos good.2]
    intro p hp hne
    exact if_neg (fun h => hne (unique p hp E h.1 h.2))
  · rw [if_neg good]
    apply Finset.sum_eq_zero
    intro p hp
    apply if_neg
    rintro ⟨hsub,hs⟩
    obtain rfl := unique p hp E hsub hs
    exact good ⟨hp,hsub,hs⟩

open Finset
open scoped Classical

theorem sum_three_ranges (F : Finset (Finset ℕ)) (t : ℕ) (w : Finset ℕ → ℝ)
    (hne : ∀ D ∈ F, D.Nonempty) :
    let part (B : ℕ → Prop) := F.filter (fun D => ∃ p ∈ D, (∀ z ∈ D, z ≤ p) ∧ B p)
    (∑ D ∈ F, w D) =
      (∑ D ∈ part (fun p => p ≤ t / 2 ∧ 4 * p ^ 2 ≤ t), w D) +
      (∑ D ∈ part (fun p => p ≤ t / 2 ∧ ¬ 4 * p ^ 2 ≤ t), w D) +
      ∑ D ∈ F.filter (fun D => ∃ z ∈ D, t / 2 < z), w D := by
  classical
  dsimp only
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  let m := D.max' (hne D hD)
  have hm : m ∈ D := D.max'_mem _
  have hmax : ∀ z ∈ D, z ≤ m := fun z hz => D.le_max' z hz
  have tagged (B : ℕ → Prop) :
      (∃ p ∈ D, (∀ z ∈ D, z ≤ p) ∧ B p) ↔ B m := by
    constructor
    · rintro ⟨p, hp, hall, hB⟩
      rwa [le_antisymm (hmax _ hp) (hall _ hm)] at hB
    · exact fun h => ⟨m, hm, hmax, h⟩
  have above : (∃ z ∈ D, t / 2 < z) ↔ t / 2 < m :=
    ⟨fun ⟨z, hz, h⟩ => h.trans_le (hmax _ hz), fun h => ⟨m, hm, h⟩⟩
  simp only [tagged (fun p => p ≤ t / 2 ∧ 4 * p ^ 2 ≤ t),
    tagged (fun p => p ≤ t / 2 ∧ ¬ 4 * p ^ 2 ≤ t), above]
  by_cases h : m ≤ t / 2
  · by_cases h' : 4 * m ^ 2 ≤ t <;> simp [h, h', Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

open Finset
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem histogram_decomposition (M t : ℕ) (x : ℝ) (hx : 1/2 < x) :
    let Q := (Finset.range (t+1)).filter Nat.Prime
    let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1-1/(z:ℝ))
    let F := Q.powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧
      x-1/(t:ℝ) ≤ r D ∧ r D < x ∧ 0 < D.card)
    let c (E : Finset ℕ) := ⌈r E/(r E-x)⌉₊ - 1
    let good (p : ℕ) (E : Finset ℕ) := ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧
      x < r E ∧ (p:ℝ) < r E/(r E-x) ∧ r E ≤ (p:ℝ)*(r E-x+1/t)
    let w (p : ℕ) (E : Finset ℕ) := ((p * ∏ z ∈ E, z : ℕ) : ℝ)⁻¹
    (∑ D ∈ F, ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹) =
      (∑ E ∈ Q.powerset.filter (fun E =>
        c E ∈ Q.filter (fun p => p ≤ t/2 ∧ 4*p^2 ≤ t) ∧
        E ⊆ Q.filter (· < c E) ∧ good (c E) E), w (c E) E) +
      (∑ p ∈ Q.filter (fun p => p ≤ t/2 ∧ ¬ 4*p^2 ≤ t),
        ∑ E ∈ (Q.filter (· < p)).powerset.filter (good p), w p E) +
      ∑ D ∈ F.filter (fun D => ∃ z ∈ D, t/2 < z), ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹ := by
  intro Q r F c good w
  let S (D : Finset ℕ) := (∀ p∈D, ¬p∣M) ∧ x-1/(t:ℝ) ≤ r D ∧ r D < x ∧ 0 < D.card
  let W (D : Finset ℕ) := ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹
  let part (B : ℕ → Prop) := F.filter (fun D => ∃ p ∈ D, (∀ z ∈ D, z ≤ p) ∧ B p)
  let tiny (p : ℕ) := p ≤ t/2 ∧ 4*p^2 ≤ t
  let middle (p : ℕ) := p ≤ t/2 ∧ ¬ 4*p^2 ≤ t
  have shell (B : ℕ → Prop) (hB : ∀ p, B p → p ≤ t/2) :
      (∑ D ∈ part B, W D) =
        ∑ p ∈ Q.filter B, ∑ E ∈ (Q.filter (· < p)).powerset.filter (good p), w p E := by
    calc
      _ = ∑ p ∈ Q.filter B, ∑ E ∈ (Q.filter (· < p)).powerset.filter
          (fun E => S (insert p E)), W (insert p E) := by
        have hF : F = Q.powerset.filter S := by
          apply Finset.filter_congr_decidable
        unfold part
        rw [hF]
        convert! sum_largest_shell Q S B W using 1 <;> congr!
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have small := hB p (Finset.mem_filter.mp hp).2
        have fresh {E : Finset ℕ} (hE : E ∈ (Q.filter (· < p)).powerset) : p ∉ E :=
          fun hpE => (lt_irrefl p) (Finset.mem_filter.mp (Finset.mem_powerset.mp hE hpE)).2
        apply Finset.sum_congr
        · apply Finset.filter_congr
          intro E hE
          exact E50Arith.shell_iff pr small hx (fresh hE)
        · intro E hE
          exact E50Arith.insert_weight (fresh (Finset.mem_filter.mp hE).1)
  have unique : ∀ p ∈ Q.filter tiny, ∀ E ⊆ Q.filter (· < p), good p E → p = c E := by
    intro p hp E _ h
    obtain ⟨hpQ, _, ht⟩ := Finset.mem_filter.mp hp
    exact E50Arith.shell_ceil (Finset.mem_filter.mp hpQ).2 hx ht h.2.2
  have hne (D : Finset ℕ) (hD : D ∈ F) : D.Nonempty :=
    Finset.card_pos.mp (Finset.mem_filter.mp hD).2.2.2.2
  have h := sum_three_ranges F t W hne
  change (∑ D ∈ F, W D) =
    (∑ D ∈ part tiny, W D) + (∑ D ∈ part middle, W D) +
    ∑ D ∈ F.filter (fun D => ∃ z ∈ D, t/2 < z), W D at h
  rw [shell tiny (fun _ hp => hp.1), shell middle (fun _ hp => hp.1)] at h
  have hs := sum_determined_prime Q (Q.filter tiny) good c w unique
  refine h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl)
  · convert! hs using 1 <;> congr!
  · congr!

namespace E50Integer

lemma ceil_pred_quotient {A J : ℕ} (hA : 0 < A) (hJ : 0 < J) :
    ⌈(A : ℝ) / J⌉₊ - 1 = (A-1)/J := by
  let k := (A-1)/J
  have below : k * J < A :=
    lt_of_le_of_lt (Nat.div_mul_le_self (A-1) J) (by omega)
  have above : A ≤ (k+1)*J := by
    have := (Nat.div_lt_iff_lt_mul hJ).mp (show (A-1)/J < k+1 by omega)
    omega
  have jp : 0 < (J:ℝ) := by exact_mod_cast hJ
  have low : k < ⌈(A:ℝ)/J⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ jp).mpr (by exact_mod_cast below))
  have high : ⌈(A:ℝ)/J⌉₊ ≤ k+1 :=
    Nat.ceil_le.mpr ((div_le_iff₀ jp).mpr (by exact_mod_cast above))
  rw [le_antisymm high low]
  exact Nat.add_sub_cancel k 1

lemma positive_remainder {A J : ℕ} (hA : 0 < A) :
    A - ((A-1)/J)*J = (A-1)%J + 1 := by
  have K := Nat.mod_add_div (A-1) J
  rw [mul_comm J] at K
  omega

lemma cast_num_nat {q : ℚ} (hq : 0 ≤ q) :
    (q:ℝ) = (q.num.toNat : ℝ) / q.den := by
  rw [Rat.cast_def]
  have z : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  exact congrArg (fun y : ℝ => y / q.den) (by exact_mod_cast z.symm)

lemma integer_candidate {q : ℚ} {e : ℕ} (hq : 0 < q) (he : 0 < e)
    (hu : (q:ℝ) < (e.totient:ℝ)/e) :
    ⌈((e.totient:ℝ)/e) / ((e.totient:ℝ)/e - (q:ℝ))⌉₊ - 1 =
      (q.den * e.totient - 1)/(q.den * e.totient - q.num.toNat * e) := by
  let A := q.den * e.totient
  let J := A - q.num.toNat * e
  have ep : (0:ℝ) < e := by exact_mod_cast he
  have bp : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have castq := cast_num_nat hq.le
  rw [castq] at hu ⊢
  have cross := (div_lt_div_iff₀ bp ep).mp hu
  have hcross : q.num.toNat * e < A := by
    dsimp [A]
    rw [mul_comm q.den]
    exact_mod_cast cross
  have hA : 0 < A := Nat.lt_of_le_of_lt (Nat.zero_le _) hcross
  have hJ : 0 < J := Nat.sub_pos_of_lt hcross
  have jc : (J:ℝ) = (q.den:ℝ)*e.totient - (q.num.toNat:ℝ)*e := by
    simp [J, Nat.cast_sub hcross.le, A]
  have ratio : ((e.totient:ℝ)/e) / ((e.totient:ℝ)/e - (q.num.toNat:ℝ)/q.den) =
      (A:ℝ)/J := by
    rw [div_eq_div_iff (sub_ne_zero.mpr hu.ne') (by exact_mod_cast hJ.ne')]
    rw [jc]
    dsimp [A]
    push_cast
    field_simp
  rw [ratio]
  exact ceil_pred_quotient hA hJ

lemma integer_candidate_eq {q : ℚ} (hq : 0 < q) (e : ℕ) :
    ⌈((e.totient:ℝ)/e) / ((e.totient:ℝ)/e - (q:ℝ))⌉₊ - 1 =
      (q.den * e.totient - 1)/(q.den * e.totient - q.num.toNat * e) := by
  by_cases ez : e = 0
  · simp [ez]
  have he := Nat.pos_of_ne_zero ez
  by_cases hu : (q:ℝ) < (e.totient:ℝ)/e
  · exact integer_candidate hq he hu
  have inv : (e.totient:ℝ)/e ≤ (q:ℝ) := le_of_not_gt hu
  have signed : ((e.totient:ℝ)/e) / ((e.totient:ℝ)/e - (q:ℝ)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr inv)
  rw [cast_num_nat hq.le] at inv
  have br : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have er : (0:ℝ) < e := by exact_mod_cast he
  have ord : q.den * e.totient ≤ q.num.toNat * e := by
    rw [mul_comm q.den]
    exact_mod_cast (div_le_div_iff₀ er br).mp inv
  simp [Nat.sub_eq_zero_of_le ord, Nat.ceil_eq_zero.mpr signed]

lemma integer_window {a b f e p t : ℕ} (hb : 0 < b) (he : 0 < e) (ht : 0 < t) :
    let x := (a : ℝ)/b
    let u := (f : ℝ)/e
    let A := b*f
    let J := A - a*e
    (x < u ∧ (p:ℝ) < u/(u-x) ∧ u ≤ (p:ℝ)*(u-x+1/t)) ↔
      (a*e < A ∧ p*J < A ∧ t*(A - p*J) ≤ b*p*e) := by
  intro x u A J
  have br : 0 < (b:ℝ) := by exact_mod_cast hb
  have er : 0 < (e:ℝ) := by exact_mod_cast he
  have tr : 0 < (t:ℝ) := by exact_mod_cast ht
  have base : x < u ↔ a*e < A := by
    dsimp [x,u,A]
    rw [div_lt_div_iff₀ br er, mul_comm b]
    exact_mod_cast Iff.rfl
  by_cases hc : a*e < A
  · have jcast : (J:ℝ) = (b:ℝ)*f - (a:ℝ)*e := by simp [J, Nat.cast_sub hc.le, A]
    have xpos := base.mpr hc
    have scale : 0 < (b:ℝ)*e := mul_pos br er
    have uval : u * ((b:ℝ)*e) = (A:ℝ) := by dsimp [u,A]; push_cast; field_simp
    have diff : (u-x) * ((b:ℝ)*e) = (J:ℝ) := by
      rw [sub_mul, uval, jcast]
      dsimp [x,A]
      push_cast
      field_simp
    have first : (p:ℝ) < u/(u-x) ↔ p*J < A := by
      rw [lt_div_iff₀ (sub_pos.mpr xpos), ← mul_lt_mul_iff_left₀ scale, uval, mul_assoc, diff]
      exact_mod_cast Iff.rfl
    have last (hpj : p*J < A) :
        u ≤ (p:ℝ)*(u-x+1/t) ↔ t*(A-p*J) ≤ b*p*e := by
      have kc : ((A-p*J : ℕ):ℝ) = (A:ℝ) - (p:ℝ)*J := by
        simp only [Nat.cast_sub hpj.le, Nat.cast_mul]
      have half : u ≤ (p:ℝ)*(u-x+1/t) ↔
          (t:ℝ)*((A:ℝ) - (p:ℝ)*J) ≤ (b:ℝ)*p*e := by
        rw [← mul_le_mul_iff_left₀ scale, uval, mul_assoc, add_mul, diff,
            ← mul_le_mul_iff_left₀ tr]
        have h : ((1/(t:ℝ))*((b:ℝ)*e))*t = (b:ℝ)*e := by field_simp
        constructor <;> intro H <;> nlinarith only [H, congrArg (fun z : ℝ => (p:ℝ)*z) h]
      rw [half, ← kc]
      exact_mod_cast Iff.rfl
    constructor
    · rintro ⟨_,h1,h2⟩
      exact ⟨hc,first.mp h1,(last (first.mp h1)).mp h2⟩
    · rintro ⟨_,h1,h2⟩
      exact ⟨xpos,first.mpr h1,(last h1).mpr h2⟩
  · simp [base, hc]

end E50Integer

theorem pinned_window_test (a b e A J t : ℕ) :
    let p := (A-1)/J
    (a*e<A ∧ p*J<A ∧ t*(A-p*J)≤b*p*e) ↔
      (a*e<A ∧ t*((A-1)%J+1)≤b*p*e) := by
  intro p
  by_cases h : a*e < A
  · have hA : 0 < A := lt_of_le_of_lt (Nat.zero_le _) h
    have bound : p*J<A := lt_of_le_of_lt (Nat.div_mul_le_self (A-1) J) (by omega)
    simp only [h, true_and, bound, p, E50Integer.positive_remainder hA]
  · simp [h]

open Finset Filter Topology
open scoped Classical

namespace E50Factorial

theorem small_product_dvd {D : Finset ℕ} {n : ℕ} (h : ∀ p ∈ D, 0 < p ∧ p ≤ n) :
    (∏ p ∈ D,p) ∣ n.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  apply Finset.prod_dvd_prod_of_subset D _ id
  intro p hp
  obtain ⟨hl,hu⟩ := h p hp
  exact Finset.mem_Ico.mpr ⟨hl, Nat.lt_succ_of_le hu⟩

theorem scale_gap (q : ℚ) (a d n : ℕ) (hd : 0 < d) (dvd : d ∣ n.factorial) :
    let T := 2*q.den*n.factorial
    ¬ ((q:ℝ)-1/(T:ℝ) ≤ (a:ℝ)/d ∧ (a:ℝ)/d < q) := by
  intro T
  have br : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have fp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have tp : (0:ℝ) < T := by dsimp [T]; push_cast; positivity
  obtain ⟨k,hk⟩ := dvd
  let L : ℤ := q.num*n.factorial
  let R : ℤ := (q.den*a*k:ℕ)
  have eqL : (q:ℝ)*T = 2*(L:ℝ) := by
    dsimp [T,L]; rw [Rat.cast_def]; push_cast; field_simp
  have eqR : ((a:ℝ)/d)*T = 2*(R:ℝ) := by
    dsimp [T,R]; rw [hk]; push_cast; field_simp
  rintro ⟨lo,hi⟩
  have lower := mul_le_mul_of_nonneg_right lo tp.le
  have upper := mul_lt_mul_of_pos_right hi tp
  rw [sub_mul, eqL, eqR,div_mul_cancel₀ _ tp.ne'] at lower
  rw [eqL,eqR] at upper
  have less : R < L := by exact_mod_cast (show (R:ℝ) < L by linarith)
  have step : (R:ℝ)+1 ≤ L := by exact_mod_cast (show R+1 ≤ L by omega)
  linarith

theorem factorial_exclusion (q : ℚ) (n : ℕ) (D : Finset ℕ)
    (hD : ∀ p ∈ D, p.Prime ∧ p ≤ n) :
    let T := 2*q.den*n.factorial
    let r : ℝ := ∏ p ∈ D, (1-1/(p:ℝ))
    ¬ ((q:ℝ)-1/(T:ℝ) ≤ r ∧ r < q) := by
  intro T r
  let a := ∏ p ∈ D, (p-1)
  let d := ∏ p ∈ D, p
  have pd (p : ℕ) (hp : p ∈ D) := (hD p hp).1.pos
  have dp : 0 < d := Finset.prod_pos pd
  have dv := small_product_dvd (fun p hp => ⟨pd p hp,(hD p hp).2⟩)
  have rr : r = (a:ℝ)/d := by
    dsimp [r,a,d]
    simp only [Nat.cast_prod]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pr : (p:ℝ) ≠ 0 := by exact_mod_cast (pd p hp).ne'
    rw [Nat.cast_sub (pd p hp)]
    push_cast
    field_simp
  rw [rr]
  exact scale_gap q a d n dp dv

theorem factorial_scale_tendsto (q : ℚ) :
    Tendsto (fun n : ℕ => 2*q.den*n.factorial) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left _ (by have := q.pos; omega))) factorial_tendsto_atTop

end E50Factorial

open Finset
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem integer_histogram_decomposition (q : ℚ) (M n : ℕ) (hx : 1/2 < (q:ℝ)) :
    let t := 2*q.den*n.factorial
    let Q := (Finset.range (t+1)).filter Nat.Prime
    let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1-1/(z:ℝ))
    let F := Q.powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧
      (q:ℝ)-1/(t:ℝ) ≤ r D ∧ r D < q ∧ 0 < D.card)
    let e (E : Finset ℕ) := ∏ z ∈ E, z
    let A (E : Finset ℕ) := q.den*(e E).totient
    let J (E : Finset ℕ) := A E - q.num.toNat*e E
    let c (E : Finset ℕ) := (A E-1)/J E
    let good (p : ℕ) (E : Finset ℕ) := ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧
      q.num.toNat*e E < A E ∧ p*J E < A E ∧ t*(A E-p*J E) ≤ q.den*p*e E
    let w (p : ℕ) (E : Finset ℕ) := ((p * ∏ z ∈ E, z : ℕ) : ℝ)⁻¹
    (∑ D ∈ F, ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹) =
      (∑ E ∈ Q.powerset.filter (fun E =>
        c E ∈ Q.filter (fun p => n < p ∧ p ≤ t/2 ∧ 4*p^2 ≤ t) ∧
        E ⊆ Q.filter (· < c E) ∧ good (c E) E), w (c E) E) +
      (∑ p ∈ Q.filter (fun p => n < p ∧ p ≤ t/2 ∧ ¬ 4*p^2 ≤ t),
        ∑ E ∈ (Q.filter (· < p)).powerset.filter (good p), w p E) +
      ∑ D ∈ F.filter (fun D => ∃ z ∈ D, t/2 < z), ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹ := by
  intro t Q r F e A J c good w
  let C (E : Finset ℕ) := ⌈r E/(r E-(q:ℝ))⌉₊ - 1
  let G (p : ℕ) (E : Finset ℕ) := ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧
    (q:ℝ) < r E ∧ (p:ℝ) < r E/(r E-(q:ℝ)) ∧ r E ≤ (p:ℝ)*(r E-(q:ℝ)+1/t)
  have hq : (0 : ℚ) < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos (by decide) q.pos) n.factorial_pos
  have prime {z : ℕ} (h : z ∈ Q) : z.Prime := (Finset.mem_filter.mp h).2
  have primeQ {E : Finset ℕ} (hE : E ⊆ Q) : ∀ z ∈ E, z.Prime :=
    fun _ hz => prime (hE hz)
  have posE {E : Finset ℕ} (hE : E ⊆ Q) : 0 < e E :=
    Finset.prod_pos fun _ hz => (primeQ hE _ hz).pos
  have ratio {E : Finset ℕ} (hE : E ⊆ Q) : r E = ((e E).totient:ℝ)/(e E) := by
    have eq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (e E))
    push_cast at eq
    have factors : (e E).primeFactors = E := Nat.primeFactors_prod (primeQ hE)
    rw [factors] at eq
    symm
    apply (div_eq_iff (by exact_mod_cast (posE hE).ne' : (e E:ℝ) ≠ 0)).mpr
    simpa [r, one_div, mul_comm] using eq
  have candidates {E : Finset ℕ} (hE : E ⊆ Q) : C E = c E := by
    dsimp only [C,c,A,J]
    rw [ratio hE]
    exact E50Integer.integer_candidate_eq hq (e E)
  have windows {p : ℕ} {E : Finset ℕ} (hE : E ⊆ Q) : G p E ↔ good p E := by
    have hw := E50Integer.integer_window (a:=q.num.toNat) (f:=(e E).totient)
      (p:=p) q.pos (posE hE) ht
    dsimp only [G,good,A,J]
    rw [ratio hE,E50Integer.cast_num_nat hq.le]
    exact and_congr_right (fun _ => and_congr_right (fun _ => hw))
  have cutoff {p : ℕ} {E : Finset ℕ} (hp : p ∈ Q) (hsmall : p ≤ t/2)
      (hE : E ⊆ Q.filter (· < p)) (h : G p E) : n < p := by
    by_contra! hpn
    have fresh : p ∉ E := fun hmem => lt_irrefl p (Finset.mem_filter.mp (hE hmem)).2
    have ins := (E50Arith.shell_iff (M:=M) (prime hp) hsmall hx fresh).mpr h
    apply E50Factorial.factorial_exclusion q n (insert p E) ?_ ⟨ins.2.1,ins.2.2.1⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨prime hp, hpn⟩
    · obtain ⟨hzQ, hlt⟩ := Finset.mem_filter.mp (hE hz)
      exact ⟨prime hzQ, hlt.le.trans hpn⟩
  have base := histogram_decomposition M t (q:ℝ) hx
  change (∑ D ∈ F, ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹) =
    (∑ E ∈ Q.powerset.filter (fun E => C E ∈ Q.filter (fun p => p≤t/2 ∧ 4*p^2≤t) ∧
      E ⊆ Q.filter (· < C E) ∧ G (C E) E), w (C E) E) +
    (∑ p ∈ Q.filter (fun p => p≤t/2 ∧ ¬4*p^2≤t),
      ∑ E ∈ (Q.filter (· < p)).powerset.filter (G p), w p E) +
    ∑ D ∈ F.filter (fun D => ∃ z ∈ D, t/2 < z), ((∏ z ∈ D, z : ℕ) : ℝ)⁻¹ at base
  refine base.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl)
  · apply Finset.sum_congr
    · apply Finset.filter_congr
      intro E hE
      have hQ := Finset.mem_powerset.mp hE
      rw [candidates hQ]
      constructor
      · rintro ⟨hp,hs,h⟩
        obtain ⟨hpQ,hm,htiny⟩ := Finset.mem_filter.mp hp
        exact ⟨Finset.mem_filter.mpr ⟨hpQ,cutoff hpQ hm hs h,hm,htiny⟩,hs,(windows hQ).mp h⟩
      · rintro ⟨hp,hs,h⟩
        obtain ⟨hpQ,_,hm,htiny⟩ := Finset.mem_filter.mp hp
        exact ⟨Finset.mem_filter.mpr ⟨hpQ,hm,htiny⟩,hs,(windows hQ).mpr h⟩
    · intro E hE
      rw [candidates (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)]
  · calc
      _ = ∑ p ∈ Q.filter (fun p => p≤t/2 ∧ ¬4*p^2≤t),
          ∑ E ∈ (Q.filter (· < p)).powerset.filter (good p), w p E := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
        intro E hE
        exact windows ((Finset.mem_powerset.mp hE).trans (Finset.filter_subset _ _))
      _ = _ := by
        symm
        apply Finset.sum_subset
        · intro p hp
          obtain ⟨hpQ,_,hm,htiny⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpQ,hm,htiny⟩
        · intro p hp hnmem
          obtain ⟨hpQ,hm,htiny⟩ := Finset.mem_filter.mp hp
          apply Finset.sum_eq_zero
          intro E hE
          obtain ⟨hsub,hgood⟩ := Finset.mem_filter.mp hE
          have hs := Finset.mem_powerset.mp hsub
          have hg := (windows (hs.trans (Finset.filter_subset _ _))).mpr hgood
          exact (hnmem (Finset.mem_filter.mpr ⟨hpQ,cutoff hpQ hm hs hg,hm,htiny⟩)).elim

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1.H1 := by
  intro single intermediate q x hx nonratio M hM even admissible screen weights v hv
  let T (n : ℕ) := 2*q.den*n.factorial
  let Q (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
  let r (D : Finset ℕ) : ℝ := ∏ z ∈ D, (1 - 1/(z:ℝ))
  let e (E : Finset ℕ) := ∏ z ∈ E,z
  let A (E : Finset ℕ) := q.den*(e E).totient
  let J (E : Finset ℕ) := A E - q.num.toNat*e E
  let good (t p : ℕ) (E : Finset ℕ) :=
    ¬p∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E < A E ∧
    p*J E < A E ∧ t*(A E-p*J E) ≤ q.den*p*e E
  let w (p : ℕ) (E : Finset ℕ) := ((p * e E : ℕ):ℝ)⁻¹
  let c (E : Finset ℕ) := (A E-1)/J E
  let F (t : ℕ) := (Q t).powerset.filter (fun D =>
    (∀ p∈D, ¬p∣M) ∧ x - 1/(t:ℝ) ≤ r D ∧ r D < x ∧ 0 < D.card)
  let low (n : ℕ) := (∑ E ∈ (Q (T n)).powerset.filter (fun E =>
      c E ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ 4*p^2≤T n) ∧
      E ⊆ (Q (T n)).filter (· < c E) ∧ ¬c E∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E<A E ∧ T n*((A E-1)%J E+1) ≤ q.den*c E*e E), w (c E) E)
  let rawLow (n : ℕ) := (∑ E ∈ (Q (T n)).powerset.filter (fun E =>
      c E ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ 4*p^2≤T n) ∧
      E ⊆ (Q (T n)).filter (· < c E) ∧ good (T n) (c E) E), w (c E) E)
  let mid (n : ℕ) := (∑ p ∈ (Q (T n)).filter (fun p => n<p ∧ p≤T n/2 ∧ ¬4*p^2≤T n),
      ∑ E ∈ ((Q (T n)).filter (· < p)).powerset.filter (good (T n) p), w p E)
  let high (t : ℕ) := ∑ D ∈ (F t).filter (fun D => ∃ z∈D,t/2<z), ((∏ p ∈ D,p:ℕ):ℝ)⁻¹
  let scale (t : ℕ) := (t:ℝ)*r (Q t)
  have weightCopy := weights
  obtain ⟨C,_,δ,hδ,weight⟩ := weightCopy
  have highZero : Tendsto (fun t : ℕ => scale t * high t) atTop (𝓝 0) :=
    E50High.upper_half_vanishes hδ weight
  have grows : Tendsto T atTop atTop := E50Factorial.factorial_scale_tendsto q
  have reduced (t : ℕ) (E : Finset ℕ) :
      good t (c E) E ↔ (¬c E∣M ∧ (∀ z∈E, ¬z∣M) ∧ q.num.toNat*e E < A E ∧
        t*((A E-1)%J E+1) ≤ q.den*c E*e E) := by
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      pinned_window_test q.num.toNat q.den (e E) (A E) (J E) t))
  have rawEq (n : ℕ) : rawLow n = low n := by
    dsimp only [rawLow, low]
    simp_rw [reduced]
  refine ⟨-1,0,by norm_num,0,?_⟩
  intro limit
  simp only [zero_div, add_zero, neg_div, ← sub_eq_add_neg, sub_neg_eq_add, zero_add,
    mul_one] at limit
  change Tendsto (fun t : ℕ => scale t * ∑ D ∈ F t, ((∏ p∈D,p:ℕ):ℝ)⁻¹)
    atTop (𝓝 v) at limit
  obtain ⟨d,hd,midLimit⟩ := intermediate q hx nonratio M hM even admissible screen weights v hv limit
  have midTerm : Tendsto (fun n : ℕ => scale (T n)*mid n) atTop (𝓝 d) := midLimit
  apply single q hx nonratio M hM even admissible screen weights (v-d) (sub_pos.mpr hd)
  have subtract := ((limit.comp grows).sub midTerm).sub (highZero.comp grows)
  rw [sub_zero] at subtract
  apply subtract.congr
  intro n
  change scale (T n) * (∑ D∈F (T n), ((∏ p∈D,p:ℕ):ℝ)⁻¹) -
    scale (T n)*mid n - scale (T n)*high (T n) = _
  have split : (∑ D∈F (T n), ((∏ p∈D,p:ℕ):ℝ)⁻¹) = rawLow n + mid n + high (T n) :=
    integer_histogram_decomposition q M n hx.1
  rw [split, rawEq]
  ring

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H2_R1_H1_R1
