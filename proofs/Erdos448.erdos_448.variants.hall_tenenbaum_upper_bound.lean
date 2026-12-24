import FormalConjectures.ErdosProblems.«448»
import Mathlib
open Finset renaming mem_filter → 𝒞,sum_le_sum → 𝒢,range → 𝒥,sum_le_sum_of_subset_of_nonneg → 𝒦,mul_sum → 𝒬,sum_congr → 𝒱,sum_add_distrib → 𝒳,mem_powerset → 𝒴,sum_comm → 𝒵,sum_nonneg → 𝒶,mem_Icc → 𝒷,prod_nonneg → 𝒸,mem_product → 𝒻,sum_filter → 𝒽,Icc → 𝒾,sum_const → 𝒿,mem_range → 𝓀,mem_image → 𝓁,card_le_card → 𝓃,mem_sdiff → 𝓅,prod_div_distrib → 𝓆,sum_image → 𝓉,prod_congr → 𝓑,mem_sigma → 𝓒,Ico → 𝓔,card_biUnion_le → 𝓖,prod_one_add → 𝓘,mem_biUnion → 𝓜,prod_const → 𝓠,mem_erase → 𝓣,prod_dvd_prod_of_subset → 𝓥,card_pos → 𝓦,sum_sub_distrib → 𝓬,mem_union_right → 𝓭,sum_range_succ → 𝓮,mem_union_left → 𝓯,single_le_sum → 𝓱,filter_subset → 𝓲,card_image_le → 𝓳,prod_filter → 𝓺,card_range → 𝓾,sum_sigma → 𝓿,prod_pos → 𝔃,sum_mul → 𝔇,mem_coe → 𝔈,mem_Ico → 𝔉,le_sup → 𝔊,sup_mem_of_nonempty → 𝔗,sup_empty → 𝔘,sum_union_inter → 𝔙,sum_sigma' → 𝔚,sum_range_reflect → 𝔛,sum_range_add_sum_Ico → 𝔜,sum_mul_sq_le_sq_mul_sq → 𝔞,sum_ite_eq' → 𝔟,sum_insert → 𝔡,sum_empty → 𝔢,sum_Ico_eq_sum_range → 𝔣,sdiff_subset → 𝔤,range_mono → 𝔥,prod_union → 𝔦,prod_sum → 𝔧,prod_subset → 𝔨,prod_singleton → 𝔩,prod_le_prod_of_subset_of_le_one → 𝔪,prod_le_prod → 𝔫,prod_le_one → 𝔬,prod_eq_zero → 𝔭,prod_attach → 𝔮,mul_prod_erase → 𝔯,mem_union → 𝔰,mem_pi → 𝔱,mem_of_mem_erase → 𝔲,mem_image_of_mem → 𝔳,image_subset_image → 𝔴,image_subset_iff → 𝔵,dvd_prod_of_mem → 𝔶,disjoint_left → 𝔷,card_union_le → 𝔸,card_product → 𝔹,card_powerset → 𝔾,card_image_of_injective → 𝕀,card_filter_le → 𝕁,card_erase_add_one → 𝕂,card_eq_sum_card_image → 𝕃,card_eq_sum_card_fiberwise → 𝕄,Ico_eq_empty_of_le → 𝕆
open Nat renaming primesLE → 𝒜,prime_of_mem_primeFactors → 𝒩,mem_primesLE → 𝒪,cast_nonneg → 𝒯,prod_primeFactors_of_squarefree → 𝒰,dvd_of_mem_primeFactors → 𝒲,pos_of_ne_zero → 𝒹,mem_divisors → 𝓂,mul_comm → 𝓇,cast_div_le → 𝓈,mul_div_cancel' → 𝓊,le_of_dvd → 𝓋,pos_of_mem_divisors → 𝓌,dvd_div_iff_mul_dvd → 𝓍,coprime_of_squarefree_mul → 𝓎,squarefree_mul → 𝓏,eq_zero_or_pos → 𝓐,cast_prod → 𝓓,le_div_iff_mul_le → 𝓗,cast_ofNat → 𝓙,one_mem_divisors → 𝓚,mem_primeFactors → 𝓛,card_multiples → 𝓢,primeFactors → 𝓨,le_of_mem_primeFactors → 𝓪,support_factorization → 𝓫,le_mul_of_pos_right → 𝓰,lt_or_ge → 𝓴,le_floor → 𝓵,floor_le → 𝓶,cast_mul → 𝓷,primeFactors_mono → 𝓸,pos_of_dvd_of_pos → 𝓹,mul_pos → 𝓻,primeFactors_mul → 𝓼,coprime_one_left → 𝓽,sub_add_cancel → 𝔀,one_le_two_pow → 𝔁,div_mul_cancel → 𝔂,factorial_pos → 𝔄,card_divisors → 𝔅,cast_pow → 𝔎,cast_one → 𝔏,cast_add → 𝔐,div_pos → 𝔑,find → 𝔓
open Nat.Coprime renaming mul_right → 𝓩,mul_left → 𝔒
open Set renaming InjOn → 𝓧


/-!
# The Hall–Tenenbaum upper bound for dyadic divisor occupancy

We bound the number of squarefree inputs with sparse divisor occupancy at every
finite cutoff. The q52 of close divisor pairs is grouped by the largest
prime in their reduced support. Small supports use a fractional prime weight,
and large supports use a Rankin estimate. Summing over powerful factors
extends the finite bound to all inputs before taking the upper density.

The powerful decomposition is adapted from the Apache-2.0 open-math-agents proof
`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3.lean`. The density
monotonicity and the coprime factor argument are adapted from its Apache-2.0
reduction `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.lean`
(credited there to @marcusbuffett). The Mertens estimates in this file are from
the staged Apache-2.0 proof `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1.lean`
(credit @deepqntm, with the estimates taken there from the Romanoff proof).
-/

namespace OMA.HT448
open Real

open Erdos448 Filter Set Real
open scoped Topology

def q56 (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d

theorem q89 (n : ℕ) : 0 < n →
    ∃ d m : ℕ, 0 < d ∧ n = d * m ∧ d.Coprime m ∧ Squarefree m ∧ q56 d := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, p, one_pos, by simp, 𝓽                    p, hp.squarefree, ?_⟩
      intro q hq hqd
      have := 𝓋             one_pos hqd
      have := hq.two_le
      omega
    · refine ⟨p ^ k, 1, pow_pos hp.pos k, by simp, Nat.coprime_one_right _, squarefree_one, ?_⟩
      intro q hq hqd
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
      subst hqp
      exact pow_dvd_pow q (by omega)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    refine ⟨1, 1, one_pos, by simp, 𝓽                    1, squarefree_one, ?_⟩
    intro q hq hqd
    have := 𝓋             one_pos hqd
    have := hq.two_le
    omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨d₁, m₁, hd₁, rfl, hc₁, hs₁, hp₁⟩ := iha (by omega)
    obtain ⟨d₂, m₂, hd₂, rfl, hc₂, hs₂, hp₂⟩ := ihb (by omega)
    have h12 : Nat.Coprime d₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_right d₁ m₁)
    have h21 : Nat.Coprime d₂ m₁ :=
      (hab.symm.coprime_dvd_right (dvd_mul_left m₁ d₁)).coprime_dvd_left (dvd_mul_right d₂ m₂)
    have hmm : Nat.Coprime m₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_left m₁ d₁)
    refine ⟨d₁ * d₂, m₁ * m₂, 𝓻           hd₁ hd₂, by ring, ?_, ?_, ?_⟩
    · exact 𝔒                    (𝓩                     hc₁ h12) (𝓩                     h21 hc₂)
    · exact (𝓏                  hmm).mpr ⟨hs₁, hs₂⟩
    · intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · exact Dvd.dvd.mul_right (hp₁ q hq h) d₂
      · exact Dvd.dvd.mul_left (hp₂ q hq h) d₁



def bad (t : ℝ) : Set ℕ := {m | (tauPlus m : ℝ) < t * m.divisors.card}

def q15 (t : ℝ) : Set ℕ := {m | Squarefree m ∧ m ∈ bad t}

theorem q111 (t : ℝ) : bad t ⊆
    {n | ∃ d m : ℕ, 0 < d ∧ q56 d ∧ n = d * m ∧ m ∈ q15 (t * d.divisors.card)} := by
  intro n hn
  change (tauPlus n : ℝ) < t * n.divisors.card at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [tauPlus] at hn
  obtain ⟨d,m,hd,rfl,hdm,hm,hdf⟩ := q89 n (𝒹                  hn0)
  refine ⟨d,m,hd,hdf,rfl,hm,?_⟩
  have hdiv : m.divisors ⊆ (d*m).divisors := by
    intro a ha
    exact 𝓂.mpr                ⟨(𝓂.mp                ha).1.trans (dvd_mul_left _ _),hn0⟩
  have hτ : tauPlus m ≤ tauPlus (d*m) := 𝓃                   (𝔴                         hdiv)
  rw [hdm.card_divisors_mul, 𝓷           , ← mul_assoc] at hn
  exact lt_of_le_of_lt (by exact_mod_cast hτ) hn



private theorem q90 (A : Set ℕ) : 0 ≤ A.upperDensity := by
  apply Filter.le_limsup_of_le
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (Filter.Eventually.of_forall (fun _ => Set.partialDensity_le_one _ _ _))
  · intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact le_trans (by unfold Set.partialDensity; positivity) hn


def q52 (n : ℕ) : ℕ :=
  ∑ k ∈ n.divisors.image (Nat.log 2), ((n.divisors.filter (fun d => Nat.log 2 d = k)).card)^2

theorem q105 (n : ℕ) : n.divisors.card ^ 2 ≤ tauPlus n * q52 n := by
  simpa only [one_mul, one_pow, 𝒿               , smul_eq_mul, mul_one,
    ← 𝕃                            , tauPlus, q52] using 𝔞                              (R := ℕ) (n.divisors.image (Nat.log 2))
    (fun _ => 1) (fun k => (n.divisors.filter (fun d => Nat.log 2 d = k)).card)

/-- Prime harmonic mass in an interval whose upper endpoint is at most four
times its lower endpoint. The lower endpoint can be larger than the scale y. -/
theorem q77 (S : Finset ℕ) {y v : ℝ} (hy : 1 < y) (hyv : y ≤ v)
    (hS : ∀ p ∈ S, p.Prime ∧ v ≤ (p:ℝ) ∧ (p:ℝ) ≤ 4*v) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 * log 4 / log y := by
  have hv : 0 < v := by linarith
  have hlog := log_pos hy
  have hsum : (∑ p ∈ S, (1:ℝ)/p) * (v * log y) ≤ Chebyshev.theta (4*v) := by
    rw [𝔇             , Chebyshev.theta_eq_sum_primesLE]
    apply le_trans (b := ∑ p ∈ S, log p)
    · apply 𝒢                
      intro p hp
      obtain ⟨_,hvp,_⟩ := hS p hp
      have hp0 : 0 < (p:ℝ) := hv.trans_le hvp
      calc
        _ = (v / p) * log y := by ring
        _ ≤ 1 * log y := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 hvp) hlog.le
        _ ≤ _ := by simpa using log_le_log (by linarith : 0 < y) (hyv.trans hvp)
    · apply 𝒦                                    
      · intro p hp
        exact 𝒪.mpr                ⟨𝓵            (hS p hp).2.2,(hS p hp).1⟩
      · intro p hp _
        exact log_nonneg (by exact_mod_cast (𝒪.mp                hp).2.one_le)
  have h := hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  apply (le_div_iff₀ hlog).2
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [h]

/-- Squarefree logarithmic mean estimate obtained by deleting one prime at a time. -/
theorem q109 (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hdel : ∀ n, Squarefree n → ∀ p ∈ n.primeFactors, f n ≤ f (n/p)) :
    (∑ n ∈ 𝒾          1 X, f n * log n) ≤
      log 4 * X * ∑ m ∈ 𝒾          1 X, f m / m := by
  classical
  let I := 𝒾          1 X
  let S := I.sigma (fun n => n.primeFactors)
  let T := I.sigma (fun m => 𝒜            (X/m))
  let g (i : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨i.1/i.2, i.2⟩
  let F (i : Σ _ : ℕ, ℕ) := f i.1 * log i.2
  have memS {n p : ℕ} (h : (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      (1 ≤ n ∧ n ≤ X) ∧ p ∈ n.primeFactors := by simpa [S,I] using h
  have hinj : 𝓧         g S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm he
    obtain hpq : p = q := congrArg Sigma.snd he
    subst q
    have hd : n/p = m/p := congrArg Sigma.fst he
    have hn' := 𝓊                   (𝒲                           (memS hn).2)
    have hm' := 𝓊                   (𝒲                           (memS hm).2)
    have : n = m := by rw [← hn',hd,hm']
    subst m
    rfl
  have hsub : S.image g ⊆ T := by
    intro i hi
    obtain ⟨⟨n,p⟩,hn,rfl⟩ := 𝓁.mp                hi
    obtain ⟨⟨hn1,hnX⟩,hp⟩ := memS hn
    have hd := 𝒲                           hp
    have hpr := 𝒩                             hp
    have hm : 0 < n/p := 𝔑           (𝓋             hn1 hd) hpr.pos
    exact 𝓒.mpr                ⟨𝒷.mpr              ⟨hm,(Nat.div_le_self ..).trans hnX⟩,
      𝒪.mpr                ⟨(𝓗                     hm).2 (by change p * (n/p) ≤ X; rwa [𝓊                   hd]),hpr⟩⟩
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ n.primeFactors, f (n/p) * log p := by
      apply 𝒢                
      intro n _
      by_cases hn : Squarefree n
      · have he : log n = ∑ p ∈ n.primeFactors, log p := by
          conv_lhs => rw [← 𝒰                                   hn, 𝓓            ]
          exact log_prod (fun p hp => by exact_mod_cast (𝒩                             hp).ne_zero)
        rw [he, 𝒬             ]
        apply 𝒢                
        intro p hp
        apply mul_le_mul_of_nonneg_right (hdel n hn p hp)
        exact log_nonneg (by exact_mod_cast (𝒩                             hp).one_le)
      · rw [hs n hn, zero_mul]
        exact 𝒶                 fun p hp => mul_nonneg (hf _) (log_nonneg
          (by exact_mod_cast (𝒩                             hp).one_le))
    _ = ∑ i ∈ S.image g, F i := by rw [𝓉                hinj]; exact 𝔚                 ..
    _ ≤ ∑ i ∈ T, F i := by
      apply 𝒦                                     hsub
      intro i hi _
      exact mul_nonneg (hf _) (log_nonneg (by exact_mod_cast
        (𝒪.mp                (𝓒.mp                hi).2).2.one_le))
    _ = ∑ m ∈ I, f m * Chebyshev.theta (X/m : ℕ) := by
      simp only [T,F,𝓿               ,Chebyshev.theta_eq_sum_primesLE_log,𝒬             ]
    _ ≤ ∑ m ∈ I, log 4 * X * (f m / m) := by
      apply 𝒢                
      intro m hm
      have hm1 := (𝒷.mp              hm).1
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
      have hc : ((X/m : ℕ):ℝ) ≤ X / (m:ℝ) := 𝓈              
      calc
        _ ≤ f m * (log 4 * ((X/m : ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (hf _)
        _ ≤ f m * (log 4 * (X/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (hf _)
        _ = _ := by ring
    _ = _ := (𝒬              ..).symm

noncomputable def q0 (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem q62 (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ n ∈ 𝒾          1 X, q0 a n / n) ≤
      ∏ p ∈ 𝒜            X, (1 + a p / p) := by
  classical
  let S := (𝒾          1 X).filter Squarefree
  let w (s : Finset ℕ) := ∏ p ∈ s, a p / (p:ℝ)
  have hinj : 𝓧         𝓨                S := by
    intro m hm n hn h
    have hm' : Squarefree m := (𝒞.mp                 hm).2
    have hn' : Squarefree n := (𝒞.mp                 hn).2
    exact (𝒰                                   hm').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (𝒰                                   hn'))
  have hsub : S.image 𝓨                ⊆ (𝒜            X).powerset := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := 𝓁.mp                ht
    apply 𝒴.mpr                  
    intro p hp
    exact 𝒪.mpr                ⟨(𝓪                          hp).trans
      (𝒷.mp              (𝒞.mp                 hn).1).2, 𝒩                             hp⟩
  calc
    _ = ∑ n ∈ S, w n.primeFactors := by
      dsimp only [S]
      rw [𝒽                ]
      apply 𝒱                rfl
      intro n _
      by_cases hn : Squarefree n
      · simp only [w, q0, if_pos hn, 𝓆                      ]
        rw [← 𝓓            , 𝒰                                   hn]
      · simp [q0, hn]
    _ = ∑ t ∈ S.image 𝓨               , w t := (𝓉                hinj).symm
    _ ≤ ∑ t ∈ (𝒜            X).powerset, w t :=
      𝒦                                     hsub (fun _ _ _ =>
        𝒸                  (fun p _ => div_nonneg (ha p) (𝒯               _)))
    _ = _ := (𝓘                   _).symm

theorem q78 (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ 𝒾          1 X, q0 a n * log n) ≤
      log 4 * X * ∏ p ∈ 𝒜            X, (1 + a p / p) := by
  refine (q109 X (q0 a) ?_ ?_ ?_).trans ?_
  · intro n
    unfold q0
    split
    · exact 𝒸                  (fun p _ => ha p)
    · rfl
  · intro n hn
    simp [q0, hn]
  · intro n hn p hp
    have hd := Nat.div_dvd_of_dvd (𝒲                           hp)
    simp only [q0, if_pos hn, if_pos (hn.squarefree_of_dvd hd)]
    exact 𝔪                                       (𝓸                     hd hn.ne_zero)
      (fun i _ => ha i) (fun i _ _ => ha' i)

  · exact mul_le_mul_of_nonneg_left (q62 X a ha) (by positivity)

/-- A uniform finite exponential-moment bound for divisibility by distinct
primes. Taking constant local weight z−1 gives the upper tail of the number
of small prime factors. -/
theorem q106 (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ i ∈ 𝒥            X, ∏ p ∈ P, (1 + if p ∣ i+1 then a p else 0)) ≤
      X * ∏ p ∈ P, (1 + a p / p) := by
  classical
  have hlocal (D : Finset ℕ) (hD : D ∈ P.powerset) (i : ℕ) :
      (∏ p ∈ D, (if p ∣ i+1 then a p else 0)) =
        if (∏ p ∈ D, p) ∣ i+1 then ∏ p ∈ D, a p else 0 := by
    by_cases h : ∀ p ∈ D, p ∣ i+1
    · have hsub : D ⊆ (i+1).primeFactors :=
        fun p hp => 𝓛.mpr                    ⟨hP p (𝒴.mp                   hD hp),h p hp,by omega⟩
      have hdiv := (𝓥                              _ _ (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd _)
      rw [if_pos hdiv]
      exact 𝓑                 rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hnd⟩ := h
      have hnot : ¬(∏ p ∈ D, p) ∣ i+1 := fun hd =>
        hnd ((𝔶                      (fun k : ℕ => k) hp).trans hd)
      rw [if_neg hnot]
      exact 𝔭                   hp (if_neg hnd)
  simp_rw [𝓘                  ]
  rw [𝒵              , 𝒬             ]
  apply 𝒢                
  intro D hD
  simp_rw [hlocal D hD, ← 𝒽                ]
  rw [𝒿               , nsmul_eq_mul, 𝓢                 , 𝓆                      , ← 𝓓            ]
  calc
    _ ≤ ((X:ℝ) / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, a p :=
      mul_le_mul_of_nonneg_right 𝓈               (𝒸                  fun p _ => ha p)
    _ = _ := by ring

end OMA.HT448

namespace OMA.HT448.Mertens
open Real

open scoped Classical
open Real Finset

theorem q35 (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ 𝒜            N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [𝓫                        , 𝓛                   ] at hp
    rw [𝒪               ]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem q40 {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := 𝓱                    (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem q46 (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem q79 (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases 𝓐                  N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast 𝔄                 N)
  exact_mod_cast Nat.factorial_le_pow N

theorem q80 (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases 𝓐                  N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (𝒯               N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast 𝔄                 N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith


theorem q45 :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases 𝓴            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases 𝓴            n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ 𝒜            N, log p / p ≤ log N + log 4 := by
  rcases 𝓐                  N with rfl | hN
  · simp only [Nat.primesLE_zero, 𝔢               , Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ 𝒜            N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [q35]
    apply 𝒢                
    intro p hp
    have hpp := (𝒪.mp                hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := q46 N p hpp.pos
      _ ≤ _ := by exact_mod_cast q40 hpp N
  have hsplit : ∑ p ∈ 𝒜            N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ 𝒜            N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, 𝒬             , ← 𝓬                     ]
    apply 𝒱                rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (𝒯               N : (0 : ℝ) ≤ N)
  have hf := q79 N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ 𝒜            N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def q21 : ℝ := ∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem q14 (s : Finset ℕ) :
    ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ q21 := by
  apply q45.sum_le_tsum s
  intro n _
  rcases 𝓴            n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem q68 (N : ℕ) :
    log N - 1 - q21 ≤ ∑ p ∈ 𝒜            N, log p / p := by
  rcases 𝓐                  N with rfl | hN
  · have := q14 ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : log (N.factorial : ℝ) ≤
      ∑ p ∈ 𝒜            N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [q35]
    apply 𝒢                
    intro p hp
    have hpp := (𝒪.mp                hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := 𝓈              
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ 𝒜            N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ 𝒜            N, log p / p +
        ∑ p ∈ 𝒜            N, log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← 𝒳                     , 𝒬             ]
    apply 𝒱                rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := q14 (𝒜            N)
  have hf := q80 N
  have : (N : ℝ) * (log N - 1 - q21) ≤ N * ∑ p ∈ 𝒜            N, log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem q33 : 0 ≤ q21 := by
  have := q14 ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def q4 : ℝ := log 4 + 1 + q21

theorem q27 (N : ℕ) :
    |∑ p ∈ 𝒜            N, log p / p - log N| ≤ q4 := by
  have h1 := sum_log_div_le_nat N
  have h2 := q68 N
  have h3 := q33
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_le]; unfold q4; constructor <;> linarith

theorem q64 (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ 𝒜            (N + 1), f p =
      (∑ p ∈ 𝒜            N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [𝔡                , add_comm]
    intro hm
    have := (𝒪.mp                hm).1
    omega
  · simp

theorem q112 (N : ℕ) :
    (∑ p ∈ 𝒜            (N + 1), (1 : ℝ) / p) - ∑ p ∈ 𝒜            N, (1 : ℝ) / p =
      ((∑ p ∈ 𝒜            (N + 1), log p / p) - ∑ p ∈ 𝒜            N, log p / p) /
        log ((N + 1 : ℕ) : ℝ) := by
  rw [q64, q64]
  split_ifs with h
  · have hl : 0 < log ((N + 1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem q60 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (log b - log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : log b - log a = log (b / a) := (log_div hb.ne' ha.ne').symm
  have hup := log_le_sub_one_of_pos hq
  have hlo := one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def q5 (N : ℕ) : ℝ :=
  (∑ p ∈ 𝒜            N, (1 : ℝ) / p) - log (log N) -
    ((∑ p ∈ 𝒜            N, log p / p) - log N) / log N

theorem q96 (N : ℕ) (hN : 2 ≤ N) :
    |q5 (N + 1) - q5 N| ≤
      (q4 + 1) * (1 / log N - 1 / log ((N + 1 : ℕ) : ℝ)) := by
  set a := log N with ha_def
  set b := log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := log_pos (by linarith)
  have hab : a ≤ b := log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = log (((N + 1 : ℕ) : ℝ) / N) :=
      (log_div (by positivity) (by positivity)).symm
    have h2 := log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ 𝒜            N, log p / p
  set S1 := ∑ p ∈ 𝒜            (N + 1), log p / p
  set F0 := ∑ p ∈ 𝒜            N, (1 : ℝ) / p
  set F1 := ∑ p ∈ 𝒜            (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := q112 N
  have hR : |S0 - a| ≤ q4 := q27 N
  have hdiff : q5 (N + 1) - q5 N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a)) := by
    have e : q5 (N + 1) - q5 N =
        (F1 - F0) - (log b - log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [q5]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := q60 ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (log b - log a)| := abs_add_le _ _
    _ ≤ q4 * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (q4 + 1) * (1 / a - 1 / b) := by ring

theorem q65 (N : ℕ) (hN : 2 ≤ N) :
    |q5 N - q5 2| ≤ (q4 + 1) * (1 / log 2 - 1 / log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := q96 n hn
    calc |q5 (n + 1) - q5 2|
        = |(q5 (n + 1) - q5 n) + (q5 n - q5 2)| := by ring_nf
      _ ≤ |q5 (n + 1) - q5 n| + |q5 n - q5 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |q5 2| + (2 * q4 + 1) / log 2

theorem q63 : 0 ≤ q4 := by
  have := q33
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold q4; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ 𝒜            N, (1 : ℝ) / p - log (log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN : log 2 ≤ log N := log_le_log (by norm_num) hN2
  have hlN0 : 0 < log N := by linarith
  have hG := q65 N hN
  have hR := q27 N
  have hC := q63
  have e : ∑ p ∈ 𝒜            N, (1 : ℝ) / p - log (log N) =
      q5 2 + (q5 N - q5 2) +
        ((∑ p ∈ 𝒜            N, log p / p) - log N) / log N := by
    rw [show q5 2 + (q5 N - q5 2) = q5 N by ring]
    unfold q5; ring
  rw [e]
  have h1 : |((∑ p ∈ 𝒜            N, log p / p) - log N) / log N| ≤
      q4 / log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ q4 / log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ q4 / log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (q4 + 1) * (1 / log 2 - 1 / log N) ≤
      (q4 + 1) / log 2 := by
    have : 0 ≤ 1 / log N := by positivity
    have : (q4 + 1) * (1 / log 2 - 1 / log N) ≤
        (q4 + 1) * (1 / log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (q4 + 1)]
    exact this
  have h3 : mertens2NatConst =
      |q5 2| + (q4 + 1) / log 2 + q4 / log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |q5 2 + (q5 N - q5 2)| +
        |((∑ p ∈ 𝒜            N, log p / p) - log N) / log N| := abs_add_le _ _
    _ ≤ |q5 2| + |q5 N - q5 2| +
        |((∑ p ∈ 𝒜            N, log p / p) - log N) / log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith


end OMA.HT448.Mertens

namespace OMA.HT448
open Real

/-- Euler-product saving from downweighting primes up to Y. The exponential
form keeps both prime cutoffs visible. -/
theorem q49 {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∏ p ∈ 𝒜            X, (1 + (if p ≤ Y then q else 1) / p)) ≤
      exp (log (log X) - (1-q) * log (log Y) +
        (2-q)*Mertens.mertens2NatConst) := by
  apply (prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (show 0 ≤ (if p ≤ Y then q else 1) by split <;> positivity) (𝒯               _))).trans
  apply exp_le_exp.mpr
  have heq : (𝒜            X).filter (fun p => p ≤ Y) = 𝒜            Y := by
    ext p
    simp only [𝒞                , 𝒪               ]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYX, h.2⟩,h.1⟩⟩
  have hsplit : (∑ p ∈ 𝒜            X, (if p ≤ Y then q else 1) / p) =
      (∑ p ∈ 𝒜            X, (1:ℝ)/p) - (1-q) * ∑ p ∈ 𝒜            Y, (1:ℝ)/p := by
    rw [← heq, 𝒬             , 𝒽                , ← 𝓬                     ]
    apply 𝒱                rfl
    intro p _
    split <;> ring
  rw [hsplit]
  have hx := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat X (hY.trans hYX))).2
  have hy := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1)
    (sub_nonneg.mpr hy)]

/-- Remove the logarithm in the weighted mean by splitting at the square root.
All cutoffs and constants here are finite. -/
theorem q91 {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ 𝒾          1 X, q0 a n) ≤
      sqrt X + (2 / log X) * (log 4 * X *
        ∏ p ∈ 𝒜            X, (1 + a p / p)) := by
  classical
  let I := 𝒾          1 X
  let M := ⌊sqrt X⌋₊
  have hlog : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsmall : (∑ n ∈ I, (if n ≤ M then (1:ℝ) else 0)) ≤ sqrt X := by
    rw [← 𝒽                , 𝒿               , nsmul_eq_mul, mul_one]
    apply le_trans (b := (M:ℝ)) _ (𝓶            (sqrt_nonneg _))
    exact_mod_cast (show (I.filter (fun n => n ≤ M)).card ≤ M by
      have hsub : I.filter (fun n => n ≤ M) ⊆ 𝒾          1 M :=
        fun n hn => 𝒷.mpr              ⟨(𝒷.mp              (𝒞.mp                 hn).1).1,
          (𝒞.mp                 hn).2⟩
      simpa using 𝓃                   hsub)
  have hmajor (n : ℕ) (hn : n ∈ I) : q0 a n ≤
      (if n ≤ M then (1:ℝ) else 0) + (2 / log X) * (q0 a n * log n) := by
    have hn1 := (𝒷.mp              hn).1
    have hwn : 0 ≤ q0 a n := by
      unfold q0
      split
      · exact 𝒸                  (fun p _ => ha p)
      · rfl
    by_cases h : n ≤ M
    · rw [if_pos h]
      have hw1 : q0 a n ≤ 1 := by
        unfold q0
        split
        · exact 𝔬                  (fun p _ => ha p) (fun p _ => ha' p)
        · norm_num
      have hl := log_nonneg (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      have hn' : sqrt X < n := (Nat.floor_lt' (by omega)).mp (lt_of_not_ge h)
      have hl := log_le_log (sqrt_pos.mpr (by positivity)) hn'.le
      rw [log_sqrt (𝒯               _)] at hl
      have hc : 1 ≤ 2/log X * log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwn]
  have h := 𝒢                 hmajor
  rw [𝒳                     , ← 𝒬             ] at h
  exact h.trans (add_le_add hsmall
    (mul_le_mul_of_nonneg_left (q78 X a ha ha') (by positivity)))

/-- The Rankin tilt used for large divisor supports costs only an absolute
constant in the Euler product, uniformly for h log Y at most two. -/
theorem q50 {Y : ℕ} (hY : 2 ≤ Y) {h : ℝ} (hh : 0 ≤ h)
    (ht : h * log Y ≤ 2) :
    (∏ p ∈ 𝒜            Y, (1 + (p:ℝ)^h / p)) ≤
      exp (Mertens.mertens2NatConst + 6 * exp 2) * log Y := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hlog : 0 < log Y := log_pos (by linarith)
  apply (prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (rpow_nonneg (𝒯               _) _) (𝒯               _))).trans
  rw [← exp_log hlog, ← exp_add]
  apply exp_le_exp.mpr
  have hl (p : ℕ) (hp : p ∈ 𝒜            Y) :
      (p:ℝ)^h / p ≤ 1/p + exp 2 * h * (log p / p) := by
    obtain ⟨hpY,hpr⟩ := 𝒪.mp                hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hz : 0 ≤ log p * h :=
      mul_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) hh
    have hz2 : log p * h ≤ 2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (log_le_log hp0 (by exact_mod_cast hpY)) hh).trans ht
    let z := log p * h
    have he : exp z ≤ 1 + exp 2 * z := by
      have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-z)) (exp_nonneg z)
      rw [← exp_add, add_neg_cancel, exp_zero] at h1
      nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr hz2) hz]
    rw [rpow_def_of_pos hp0]
    calc
      _ ≤ (1 + exp 2 * z) / p := div_le_div_of_nonneg_right he hp0.le
      _ = _ := by dsimp [z]; ring
  have hs := 𝒢                 hl
  rw [𝒳                     , ← 𝒬             ] at hs
  have hM := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
  have h4 : log 4 ≤ 2 * log Y := by
    have hl2 := log_le_log (by norm_num : (0:ℝ)<2) hy
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num at *
    linarith
  have hweighted : exp 2 * h * (∑ p ∈ 𝒜            Y, log p / p) ≤ 6 * exp 2 := by
    have hp := (Mertens.sum_log_div_le_nat Y).trans (show log Y + log 4 ≤ 3 * log Y by linarith)
    have h3 : h * (∑ p ∈ 𝒜            Y, log p / p) ≤ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left hp hh]
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_nonneg 2)]
  linarith

/-- The number of distinct prime divisors of n at most Y. -/
def q22 (Y n : ℕ) : ℕ := ((𝒜            Y).filter (fun p => p ∣ n)).card

/-- Uniform finite tail estimate for the exceptional set, in exponential
form. Its exponent is strictly negative when z = b = 5/4. -/
theorem q73 (X Y : ℕ) (hY : 2 ≤ Y) {z : ℝ} (hz : 1 < z) (b : ℝ) :
    (((𝒥            X).filter (fun i =>
      b * log (log Y) < q22 Y (i+1))).card : ℝ) ≤
      X * exp ((z-1) * Mertens.mertens2NatConst +
        (z-1-b*log z) * log (log Y)) := by
  classical
  let P := 𝒜            Y
  let I := (𝒥            X).filter (fun i => b * log (log Y) < q22 Y (i+1))
  let u := b * log (log Y) * log z
  have hz0 : 0 < z := by linarith
  have hzlog := log_pos hz
  have hmoment := q106 X P (fun _ hp => (𝒪.mp                hp).2)
    (fun _ => z-1) (fun _ => by linarith)
  have he (i : ℕ) : (∏ p ∈ P, (1 + if p ∣ i+1 then z-1 else 0)) =
      z^(q22 Y (i+1)) := by
    unfold q22
    rw [← 𝓠                ]
    rw [𝓺                 ]
    apply 𝓑                 rfl
    intro p _
    split <;> ring
  simp_rw [he] at hmoment
  have hmark : (I.card:ℝ) * exp u ≤ ∑ i ∈ 𝒥            X, z^(q22 Y (i+1)) := by
    calc
      _ = ∑ _i ∈ I, exp u := by simp
      _ ≤ ∑ i ∈ I, z^(q22 Y (i+1)) := by
        apply 𝒢                
        intro i hi
        rw [← rpow_natCast, rpow_def_of_pos hz0]
        apply exp_le_exp.mpr
        dsimp [u]
        simpa [mul_comm (log z)] using
          (mul_le_mul_of_nonneg_right (𝒞.mp                 hi).2.le hzlog.le)
      _ ≤ _ := 𝒦                                     (𝓲                    ..)
        (fun i _ _ => pow_nonneg hz0.le _)
  have hp := prod_one_add_le_exp_sum P (f := fun p => (z-1)/p)
    (fun p => div_nonneg (by linarith) (𝒯               _))
  have hsum : (∑ p ∈ P, (z-1)/(p:ℝ)) ≤ (z-1)*(Mertens.mertens2NatConst + log (log Y)) := by
    have hm := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
    calc
      _ = (z-1)*∑ p ∈ P, (1:ℝ)/p := by rw [𝒬             ]; apply 𝒱                rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (by linarith)
  have hall := (hmark.trans hmoment).trans
    (mul_le_mul_of_nonneg_left (hp.trans (exp_le_exp.mpr hsum)) (𝒯               X))
  change (I.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (exp_pos u)).mp
  calc
    _ ≤ (X:ℝ) * exp ((z-1)*(Mertens.mertens2NatConst + log (log Y))) := hall
    _ = ((X:ℝ) * exp ((z-1)*Mertens.mertens2NatConst +
        (z-1-b*log z)*log (log Y))) * exp u := by
      rw [mul_assoc (X:ℝ) _ (exp u), ← exp_add]
      congr 2
      dsimp [u]
      ring

/-- Choose a support D and then the primes of D placed on the first side of
an ordered coprime pair. The number of orientations cancels the pair weight. -/
theorem q41 (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ P.powerset, ∑ _A ∈ D.powerset, (1/2 : ℝ)^D.card * ∏ p ∈ D, w p) =
      ∏ p ∈ P, (1+w p) := by
  rw [𝓘                  ]
  apply 𝒱                rfl
  intro D _
  rw [𝒿               , nsmul_eq_mul, 𝔾                   , 𝔎           , 𝓙             ,
    ← mul_assoc, ← mul_pow]
  norm_num

theorem q30 :
    0 < (5/4 : ℝ) * log (5/4) - 1/4 ∧
    1/12 < (1/2 : ℝ) + (5/4) * log (3/4) := by
  constructor
  · have h := log_lt_sub_one_of_pos (by norm_num : 0 < (5/4 : ℝ)⁻¹) (by norm_num)
    rw [log_inv] at h
    norm_num at h
    linarith
  · have h := log_lt_sub_one_of_pos (by norm_num : 0 < (3/4 : ℝ)⁻¹) (by norm_num)
    rw [log_inv] at h
    norm_num at h
    linarith

end OMA.HT448

namespace OMA.HT448
open Real

private noncomputable def q12 (p k : ℕ) : ℝ :=
  if k = 1 then 0 else ((k : ℝ) + 1) / (p : ℝ)^k

private theorem q42 (p k : ℕ) : 0 ≤ q12 p k := by
  unfold q12
  split <;> positivity

private theorem q97 (p D : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ 𝒥            (D+2), q12 p k ≤ 1 + 8 / (p:ℝ)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  let F (k : ℕ) := (2*(k:ℝ)+4)/(p:ℝ)^k
  have step (k : ℕ) (hk : 2 ≤ k) : q12 p k + F (k+1) ≤ F k := by
    simp only [q12, if_neg (show k ≠ 1 by omega), F, 𝔐           , 𝔏           , pow_succ]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) (sub_nonneg.mpr h)]
  have aux (d : ℕ) : (∑ k ∈ 𝒥            (d+2), q12 p k) + F (d+2) ≤ 1 + F 2 := by
    induction d with
    | zero => simp [𝓮                    , q12]
    | succ d ih =>
      rw [show d+1+2 = (d+2)+1 by omega, 𝓮                    , add_assoc]
      exact (add_le_add_right (step _ (by omega)) _).trans ih
  have hF : 0 ≤ F (D+2) := by dsimp [F]; positivity
  have := aux D
  norm_num [F] at this hF ⊢
  linarith

noncomputable def q24 (D : ℕ) : Finset ℕ := by
  classical
  exact (𝒾          1 D).filter q56

theorem q98 (D : ℕ) :
    (∑ n ∈ q24 D, (n.divisors.card : ℝ)/n) ≤
       exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) := by
  classical
  let S := q24 D
  let P := 𝒜            D
  let code (n : ℕ) (p : ℕ) (_ : p ∈ P) := n.factorization p
  let W (f : ∀ p ∈ P, ℕ) := ∏ p ∈ P.attach, q12 p.1 (f p.1 p.2)
  have info {n : ℕ} (hn : n ∈ S) : 1 ≤ n ∧ n ≤ D ∧ q56 n := by
    simpa [S, q24, and_assoc] using hn
  have support {n : ℕ} (hn : n ∈ S) : n.primeFactors ⊆ P := fun p hp =>
    𝒪.mpr                ⟨(𝓪                          hp).trans (info hn).2.1,
      𝒩                             hp⟩
  have outside {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa only [𝓫                        ] using h)
  have valid {n : ℕ} (hn : n ∈ S) : code n ∈ P.pi (fun _ => 𝒥            (D+2)) := by
    apply 𝔱.mpr            
    intro p hp
    apply 𝓀.mpr               
    change n.factorization p < D+2
    rw [n.factorization_def (𝒪.mp                hp).2]
    exact lt_of_le_of_lt (Nat.padicValNat_le_self n) (by have := (info hn).2.1; omega)
  have inject : 𝓧         code S := by
    intro a ha b hb e
    apply Nat.factorization_inj (show a ≠ 0 by have := (info ha).1; omega)
      (show b ≠ 0 by have := (info hb).1; omega)
    ext p
    by_cases hp : p ∈ P
    · exact congrArg (fun f : ∀ i ∈ P, ℕ => f p hp) e
    · rw [outside (fun h => hp (support ha h)), outside (fun h => hp (support hb h))]
  have mass {n : ℕ} (hn : n ∈ S) : W (code n) = (n.divisors.card:ℝ)/n := by
    have hn0 : n ≠ 0 := by have := (info hn).1; omega
    simp only [W, code]
    rw [𝔮                  P (fun p => q12 p (n.factorization p))]
    rw [← 𝔨                  (f := fun p => q12 p (n.factorization p)) (support hn) (fun p _ h => by simp [outside h, q12])]
    calc
      _ = ∏ p ∈ n.primeFactors, (((n.factorization p:ℕ):ℝ)+1)/(p:ℝ)^(n.factorization p) := by
        apply 𝓑                 rfl
        intro p hp
        have hpr := 𝒩                             hp
        have h2 := (hpr.pow_dvd_iff_le_factorization hn0).mp
          ((info hn).2.2 p hpr (𝒲                           hp))
        simp [q12, show n.factorization p ≠ 1 by omega]
      _ = _ := by
        rw [𝓆                      , 𝔅                 hn0, 𝓓            ]
        simp only [𝔐           , 𝔏           ]
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  calc
    _ = ∑ f ∈ S.image code, W f := by
      rw [𝓉                inject]
      exact 𝒱                rfl (fun n hn => (mass hn).symm)
    _ ≤ ∑ f ∈ P.pi (fun _ => 𝒥            (D+2)), W f :=
      𝒦                                     (𝔵.mpr                       (fun _ => valid))
        (fun _ _ _ => 𝒸                  (fun _ _ => q42 ..))
    _ = ∏ p ∈ P, ∑ k ∈ 𝒥            (D+2), q12 p k := (𝔧               ..).symm
    _ ≤ ∏ p ∈ P, (1 + 8 / (p:ℝ)^2) := 𝔫                  
      (fun _ _ => 𝒶                 (fun _ _ => q42 ..))
      (fun p hp => q97 p D (𝒪.mp                hp).2.two_le)
    _ ≤ exp (∑ p ∈ P, 8 / (p:ℝ)^2) :=
      prod_one_add_le_exp_sum _ (fun p => by positivity)
    _ ≤ _ := by
      apply exp_le_exp.mpr
      simp_rw [div_eq_mul_inv, ← 𝒬             ]
      gcongr
      apply Summable.sum_le_tsum _ (fun _ _ => by positivity)
      simpa only [rpow_two] using
        (summable_nat_rpow_inv.mpr (by norm_num : 1 < (2:ℝ)))
end OMA.HT448
namespace OMA.HT448
open Real
open Erdos448 Filter Set Real
open scoped Topology

noncomputable def q6 (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (𝒾          1 X).filter (· ∈ A)

private theorem q61 (A : Set ℕ) (X : ℕ) :
    (q6 A X).card ≤ X := by
  classical
  simpa [q6] using
    (𝕁                     (𝒾          1 X) (fun n => n ∈ A))

/-- Extend a bound on positive squarefree inputs to all positive inputs at the same
finite cutoff, summing over the powerful factor before taking any limits. -/
theorem q85 {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ (u : ℝ), 0 < u → u ≤ 1/2 → ∀ X : ℕ,
      ((q6 (q15 u) X).card:ℝ) ≤ X * (C * (u * log (2/u)))) (X : ℕ) :
    ((q6 (bad t) X).card:ℝ) ≤ X *
      ((exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4) * (t * log (2/t))) := by
  classical
  let M := max C 4
  let L := log (2/t)
  have hL : 1/2 ≤ L := by
    have := log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    dsimp [L]
    linarith [log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hM : 4 ≤ M := le_max_right ..
  have hM0 : 0 ≤ M := by linarith
  let F (d : ℕ) := q6 (q15 (t * d.divisors.card)) (X/d)
  have sub : q6 (bad t) X ⊆
      (q24 X).biUnion (fun d => (F d).image (d * ·)) := by
    intro n hn
    obtain ⟨⟨hn1, hnX⟩, hbad⟩ := (show (1 ≤ n ∧ n ≤ X) ∧ n ∈ bad t by
      simpa [q6] using hn)
    obtain ⟨d,m,hd,hp,rfl,hm⟩ := q111 t hbad
    have hm1 : m ≠ 0 := by rintro rfl; simp at hn1
    apply 𝓜.mpr                 
    refine ⟨d, ?_, 𝓁.mpr                ⟨m, ?_, rfl⟩⟩
    · have hdX := (𝓰                       d (𝒹                  hm1)).trans hnX
      exact 𝒞.mpr                 ⟨𝒷.mpr              ⟨hd,hdX⟩,hp⟩
    · have hmX : m ≤ X/d := (𝓗                     hd).mpr (by simpa [𝓇           ] using hnX)
      exact 𝒞.mpr                 ⟨𝒷.mpr              ⟨𝒹                  hm1,hmX⟩,hm⟩
  have count := (𝓃                   sub).trans
    ((𝓖                     ).trans (𝒢                 (fun _ _ => 𝓳                   )))
  have per (d : ℕ) (hd : d ∈ q24 X) : ((F d).card:ℝ) ≤
      ((X:ℝ) * (M * (t * L))) * ((d.divisors.card:ℝ)/d) := by
    have hd0 := (𝒷.mp              (𝒞.mp                 hd).1).1
    let T : ℝ := d.divisors.card
    have hT : 1 ≤ T := by
      dsimp [T]
      exact_mod_cast (show 1 ≤ d.divisors.card from 𝓦.mpr               ⟨1, 𝓚.mpr                    (by omega : d ≠ 0)⟩)
    have hT0 : 0 ≤ T := by linarith
    have htu : 0 < t*T := by positivity
    have scale : ((F d).card:ℝ) ≤ ((X/d:ℕ):ℝ) * (M * ((t*T)*L)) := by
      by_cases h : t*T ≤ 1/2
      · apply (hs _ htu h _).trans
        apply mul_le_mul_of_nonneg_left _ (𝒯               _)
        have hlog : log (2/(t*T)) ≤ L :=
          log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith))
        calc
          _ ≤ C * ((t*T)*L) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
      · apply le_trans (b := ((X/d:ℕ):ℝ)) (by exact_mod_cast q61 _ _)
        have hML : 2 ≤ M * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hL0]
        have h1 : 1 ≤ M * ((t*T)*L) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hML) htu.le]
        simpa using mul_le_mul_of_nonneg_left h1 (𝒯               (X/d))
    apply scale.trans
    calc
      _ ≤ (X/d:ℝ) * (M * ((t*T)*L)) :=
        mul_le_mul_of_nonneg_right 𝓈               (by positivity)
      _ = _ := by dsimp [T]; ring
  calc
    _ ≤ ∑ d ∈ q24 X, ((F d).card:ℝ) := by exact_mod_cast count
    _ ≤ _ := 𝒢                 per
    _ = ((X:ℝ) * (M * (t * L))) * ∑ d ∈ q24 X, ((d.divisors.card:ℝ)/d) := by
      rw [𝒬             ]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (q98 X) (by positivity)).trans_eq (by ring)

theorem of_squarefree_finite (square : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((q6 (q15 t) X).card:ℝ) ≤ X * (C * (t * log (2/t)))) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound := by
  classical
  obtain ⟨C,hC,hs⟩ := square
  let K := exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change 0 < t at ht
  change t < 1/2 at ht'
  have hlog : 0 ≤ log (2/t) := log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  change ‖(bad t).upperDensity‖ ≤ K * ‖t * log (2/t)‖
  rw [norm_eq_abs, abs_of_nonneg (q90 _), norm_eq_abs, abs_of_nonneg (by positivity)]
  apply Filter.limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have e : ((bad t ∩ Set.univ) ∩ Set.Iio N) = (q6 (bad t) (N-1) : Set ℕ) := by
    ext n
    have hz : 0 ∉ bad t := by simp [bad, tauPlus]
    simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio, 𝔈             ,
      q6, 𝒞                , 𝒷             ]
    constructor
    · intro ⟨hn,hlt⟩
      exact ⟨⟨by by_contra! h; exact hz (by simpa [show n = 0 by omega] using hn), by omega⟩,hn⟩
    · intro ⟨⟨_,h⟩,hn⟩
      exact ⟨hn,by omega⟩
  simp only [Set.partialDensity, e, Set.ncard_coe_finset, Set.univ_inter, Set.ncard_Iio_nat]
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).mpr
  apply (q85 hC ht ht'.le hs (N-1)).trans
  rw [mul_comm (K * _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
    (by positivity)
end OMA.HT448
namespace OMA.HT448
open Real

def q25 (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z => Nat.log 2 z.1 = Nat.log 2 z.2

def q9 (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1.Coprime z.2 ∧ z.1*z.2 ∣ n ∧ z.1 < 2*z.2 ∧ z.2 < 2*z.1

theorem q53 (n : ℕ) : q52 n = (q25 n).card := by
  classical
  let B (k : ℕ) := n.divisors.filter (fun d => Nat.log 2 d = k)
  have hf {z : ℕ × ℕ} (hz : z ∈ q25 n) :
      Nat.log 2 z.1 ∈ n.divisors.image (Nat.log 2) :=
    𝔳                       _ (𝒻.mp                  (𝒞.mp                 hz).1).1
  rw [𝕄                                 (f := fun z : ℕ × ℕ => Nat.log 2 z.1) (fun _ => hf)]
  apply 𝒱                rfl
  intro k _
  have e : (q25 n).filter (fun z => Nat.log 2 z.1 = k) = B k ×ˢ B k := by
    ext z
    simp only [q25, B, 𝒞                , 𝒻                 ]
    grind
  rw [e, 𝔹                  , sq]

private theorem q69 {x y : ℕ} (hy : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y) :
    x < 2*y := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [e, pow_succ] at h
  linarith [Nat.pow_log_le_self 2 hy]

theorem q86 (n : ℕ) :
    q52 n ≤ ∑ z ∈ q9 n, (n/(z.1*z.2)).divisors.card := by
  classical
  let lifts (z : ℕ × ℕ) := (n/(z.1*z.2)).divisors.image (fun g => (z.1*g,z.2*g))
  have sub : q25 n ⊆ (q9 n).biUnion lifts := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,e⟩ := 𝒞.mp                 hz
    obtain ⟨hx,hy⟩ := 𝒻.mp                  hxy
    have hx' := (𝓂.mp                hx).1
    have hy' := (𝓂.mp                hy).1
    have hn := (𝓂.mp                hx).2
    have hx0 := (𝓌                       hx).ne'
    have hy0 := (𝓌                       hy).ne'
    let g := x.gcd y
    let a := x/g
    let b := y/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (𝒹                  hx0)
    have hgx : g ∣ x := Nat.gcd_dvd_left .. 
    have hgy : g ∣ y := Nat.gcd_dvd_right ..
    have hgn := hgx.trans hx'
    have hax : a*g = x := 𝔂                  hgx
    have hby : b*g = y := 𝔂                  hgy
    have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have ha : a ∣ n/g := (𝓍                       hgn).mpr (by simpa [𝓇           , hax, 𝓇            g a] using hx')
    have hb : b ∣ n/g := (𝓍                       hgn).mpr (by simpa [𝓇           , hby, 𝓇            g b] using hy')
    have hd : g*(a*b) ∣ n := (𝓍                       hgn).mp (hc.mul_dvd_of_dvd_of_dvd ha hb)
    have hab : a*b ∣ n := (dvd_mul_left ..).trans hd
    have hgne : n/(a*b) ≠ 0 := (𝔑           (𝓋             (𝒹                  hn) hab)
      (𝓹                     hab (𝒹                  hn))).ne'
    have hclose (x y a b : ℕ) (hy0 : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y)
        (hax : a*g = x) (hby : b*g = y) : a < 2*b := by
      apply (Nat.mul_lt_mul_right hg).mp
      simpa [hax, Nat.mul_assoc, hby] using q69 hy0 e
    refine 𝓜.mpr                  ⟨(a,b), 𝒞.mpr                 ⟨𝒻.mpr                 
      ⟨𝓂.mpr                ⟨(dvd_mul_right ..).trans hab,hn⟩,
       𝓂.mpr                ⟨(dvd_mul_left ..).trans hab,hn⟩⟩,
      hc,hab,hclose _ _ _ _ hy0 e hax hby,hclose _ _ _ _ hx0 e.symm hby hax⟩, ?_⟩
    apply 𝓁.mpr               
    exact ⟨g,𝓂.mpr                ⟨(𝓍                       hab).mpr (by simpa [𝓇           ] using hd),hgne⟩,
      Prod.ext hax hby⟩
  rw [q53]
  exact (𝓃                   sub).trans (𝓖.trans                     
    (𝒢                 (fun _ _ => 𝓳                   )))

noncomputable def q54 (n : ℕ) : ℝ :=
  ∑ z ∈ q9 n, 1 / ((z.1*z.2).divisors.card : ℝ)

theorem q55 {n : ℕ} (hn : Squarefree n) :
    (q52 n:ℝ)/n.divisors.card ≤ q54 n := by
  have hpos (v : ℕ) (hv : v ≠ 0) : 0 < (v.divisors.card:ℝ) := by
    exact_mod_cast 𝓦.mpr               ⟨1,𝓚.mpr                    hv⟩
  apply (div_le_iff₀ (hpos n hn.ne_zero)).mpr
  rw [q54, 𝔇             ]
  apply le_trans (b := ∑ z ∈ q9 n, ((n/(z.1*z.2)).divisors.card:ℝ)) (by exact_mod_cast q86 n)
  apply 𝒢                
  intro z hz
  let s := z.1*z.2
  have hd : s ∣ n := (𝒞.mp                 hz).2.2.1
  have hsn : s*(n/s) = n := 𝓊                   hd
  have hc : s.Coprime (n/s) := 𝓎                             (by rwa [hsn])
  have hτ : (n.divisors.card:ℝ) = s.divisors.card * ((n/s).divisors.card:ℝ) := by
    exact_mod_cast (congrArg (fun v : ℕ => v.divisors.card) hsn.symm).trans hc.card_divisors_mul
  change ((n/s).divisors.card:ℝ) ≤ 1/(s.divisors.card:ℝ)*n.divisors.card
  rw [hτ, ← mul_assoc, one_div_mul_cancel (hpos s ((𝓹                     hd (𝒹                  hn.ne_zero)).ne')).ne', one_mul]

end OMA.HT448
namespace OMA.HT448
open Real

theorem q43 {a : ℕ → ℝ} {s r : ℕ} (h : Squarefree (s*r)) :
    q0 a (s*r) = q0 a s * q0 a r := by
  classical
  have hc := 𝓎                             h
  obtain ⟨hs,hr⟩ := (𝓏                  hc).mp h
  rw [q0, if_pos h, 𝓼                    hs.ne_zero hr.ne_zero,
    𝔦                 hc.disjoint_primeFactors, q0, if_pos hs, q0, if_pos hr]

/-- An integer residual cutoff above the distinguished prime is already above Y. -/
theorem q92 {X s p Y : ℕ} (hs : 0 < s) (h : s*s ≤ X)
    (hp : p ∣ s) (hy : Y ≤ p) : Y ≤ X/s :=
  (hy.trans (𝓋             hs hp)).trans ((𝓗                     hs).mpr h)

theorem q57 {R Y : ℕ} (hY : 2 ≤ Y) (hR : Y ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ 𝒾          1 R, q0 (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * log 4 * exp ((2-q)*Mertens.mertens2NatConst)) *
        R * exp (-(1-q)*log (log Y)) := by
  let v := (1-q)*log (log Y)
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hY.trans hR
  have hY2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hRpos : 0 < (R:ℝ) := by linarith
  have hlogR := log_pos (show (1:ℝ) < R by linarith)
  have hlogY := log_pos (show (1:ℝ) < Y by linarith)
  have hroot : 1 ≤ sqrt R := (one_le_sqrt).mpr (by linarith)
  have hLY : log Y ≤ 2 * sqrt R := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hRpos)
    rw [log_sqrt hRpos.le] at h
    linarith [log_le_log (by linarith : 0 < (Y:ℝ)) (by exact_mod_cast hR : (Y:ℝ) ≤ R)]
  have hv : exp v ≤ 2 * sqrt R := by
    by_cases h : 0 ≤ log (log Y)
    · apply le_trans _ hLY
      rw [← exp_log hlogY]
      exact exp_le_exp.mpr (show v ≤ log (log Y) by dsimp [v]; nlinarith)
    · have hn : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      linarith [exp_le_one_iff.mpr hn]
  have hsqrt : sqrt R ≤ 2 * R * exp (-v) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hv (sqrt_nonneg R), sq_sqrt hRpos.le]
  have he := q49 hY hR hq hq1
  have he' : (∏ p ∈ 𝒜            R, (1+(if p ≤ Y then q else 1)/p)) ≤
      log R * exp (-v) * exp ((2-q)*Mertens.mertens2NatConst) := by
    simpa only [v, sub_eq_add_neg, exp_add, exp_log hlogR] using he
  have hw := q91 (hY.trans hR) (fun p => if p ≤ Y then q else 1)
    (fun _ => by split <;> linarith) (fun _ => by split <;> linarith)
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  apply hw.trans
  change _ ≤ _ * R * exp (-(1-q)*log (log Y))
  rw [neg_mul]
  calc
    _ ≤ 2 * R * exp (-v) + (2 / log R) * (log 4 * R *
        (log R * exp (-v) * exp ((2-q)*Mertens.mertens2NatConst))) := by gcongr
    _ = _ := by dsimp [v]; field_simp

end OMA.HT448
namespace OMA.HT448
open Real

def q2 (D : Finset ℕ) := ∏ p ∈ D, p

noncomputable def q17 (y : ℝ) (Y : ℕ) (D A : Finset ℕ) : Finset ℕ :=
  (𝒜            Y).filter fun p => y < p ∧ p * q2 A < 2 * q2 (D \ A)
    ∧ q2 (D \ A) < 2 * (p * q2 A)

private theorem q44 {D P : Finset ℕ} (h : D ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < q2 D := 𝔃               (fun p hi => (hp p (h hi)).pos)

theorem q58 {y : ℝ} (hy : 1 < y) {Y : ℕ} {D A : Finset ℕ}
    (hD : D ⊆ 𝒜            Y) (hA : A ⊆ D) :
    ∑ p ∈ q17 y Y D A, (1:ℝ)/p ≤ 4 * log 4 / log y := by
  let a : ℝ := q2 A
  let b : ℝ := q2 (D \ A)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast q44 (hA.trans hD) (fun _ h => (𝒪.mp                h).2)
  apply q77 _ hy (le_max_left y (b/(2*a)))
  intro p hp
  obtain ⟨hpr,h1,h2,h3⟩ := 𝒞.mp                 hp
  have hl : b < 2*((p:ℝ)*a) := by dsimp [b,a]; exact_mod_cast h3
  have hu : (p:ℝ)*a < 2*b := by dsimp [b,a]; exact_mod_cast h2
  have lo : b/(2*a) ≤ p := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨(𝒪.mp                hpr).2,max_le h1.le lo,?_⟩
  calc
    (p:ℝ) ≤ 4*(b/(2*a)) := by
      field_simp
      linarith
    _ ≤ _ := by gcongr; exact le_max_right .. 

/-- The support of the reduced pair is a set of primes, one of which is distinguished.
Every subset A of the other primes specifies one orientation. -/
noncomputable def q7 (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A,
    if p * q2 D ∣ n then (1/2:ℝ)^D.card else 0

theorem q87 (X Y : ℕ) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ 𝒥            X, q7 y Y (i+1)) ≤
      X * (4 * log 4 / log y) *
        ∏ p ∈ 𝒜            Y, (1 + (1:ℝ)/p) := by
  classical
  let c := 4 * log 4 / log y
  let P := 𝒜            Y
  unfold q7
  rw [𝒵              , ← q41 P (fun p => (1:ℝ)/p), 𝒬             ]
  apply 𝒢                
  intro D hD
  rw [𝒵              , 𝒬             ]
  apply 𝒢                
  intro A hA
  rw [𝒵              ]
  let w := (1/2:ℝ)^D.card
  let u : ℝ := q2 D
  have hu : 0 ≤ u := 𝒯               _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have term (p : ℕ) : (∑ i ∈ 𝒥            X,
      if p * q2 D ∣ i+1 then w else 0) ≤ ((X:ℝ)*w/u)*(1/p) := by
    rw [← 𝒽                , 𝒿               , nsmul_eq_mul, 𝓢                 ]
    calc
      _ ≤ ((X:ℝ)/(p * q2 D : ℕ))*w :=
        mul_le_mul_of_nonneg_right 𝓈               hw
      _ = _ := by dsimp [u]; push_cast; ring
  have prodrec : (∏ p ∈ D, (1:ℝ)/p) = 1/u := by
    simp [u, q2]
  calc
    _ ≤ ∑ p ∈ q17 y Y D A, ((X:ℝ)*w/u)*(1/p) := 𝒢                 (fun p _ => term p)
    _ = ((X:ℝ)*w/u) * ∑ p ∈ q17 y Y D A, (1:ℝ)/p := (𝒬              ..).symm
    _ ≤ ((X:ℝ)*w/u)*c := mul_le_mul_of_nonneg_left
      (q58 hy (𝒴.mp                   hD) (𝒴.mp                   hA)) (by positivity)
    _ = _ := by rw [prodrec]; dsimp [w,c]; ring

theorem q70 (X Y : ℕ) {y : ℝ} (hy : 1 < y) (hY : 2 ≤ Y)
    (hlog : log Y ≤ 2*log y) :
    (∑ i ∈ 𝒥            X, q7 y Y (i+1)) ≤
      X * (8 * log 4 * exp (Mertens.mertens2NatConst + 6 * exp 2)) := by
  apply (q87 X Y hy).trans
  have hp := q50 hY (show 0 ≤ (0:ℝ) by rfl) (by simp)
  simp only [rpow_zero] at hp
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hy' := log_pos hy
  calc
    _ ≤ X * (4 * log 4 / log y) *
        (exp (Mertens.mertens2NatConst + 6 * exp 2) * (2 * log y)) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hlog (exp_nonneg _))
    _ = _ := by field_simp; ring

end OMA.HT448
namespace OMA.HT448
open Real

def q3 (z : ℕ × ℕ) := (z.1*z.2).primeFactors.sup id

private theorem q36 {z : ℕ × ℕ} (h : 0 < q3 z) :
    q3 z ∈ (z.1*z.2).primeFactors := by
  have hne : (z.1*z.2).primeFactors.Nonempty := by
    by_contra! he
    simp only [q3, he, 𝔘               , Nat.bot_eq_zero, lt_self_iff_false] at h
  simpa only [Set.image_id, 𝔈             , q3] using
    (𝔗                          (f := id) hne)

private theorem q93 {s : ℕ} (hs : Squarefree s) :
    s.divisors.card = 2^s.primeFactors.card := by
  rw [𝔅                 hs.ne_zero, ← 𝓠                ]
  exact 𝓑                 rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hs (𝒩                             hp)
      (𝒲                           hp)])

private abbrev Label := Sigma (fun _ : Finset ℕ => Sigma (fun _ : Finset ℕ => ℕ))

private def label (z : ℕ × ℕ) : Label :=
  ⟨(z.1*z.2).primeFactors.erase (q3 z),z.1.primeFactors.erase (q3 z),q3 z⟩

private def q114 (e : Label) : ℕ × ℕ :=
  (e.2.2 * q2 e.2.1, q2 (e.1 \ e.2.1))

private theorem q81 {n : ℕ} (hs : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ q9 n) (hpos : 0 < q3 z) (hleft : q3 z ∣ z.1) :
    q114 (label z) = z ∧ q3 z * q2 (label z).1 = z.1*z.2 ∧
      (z.1*z.2).divisors.card = 2^((label z).1.card+1) := by
  have hs' := hs.squarefree_of_dvd (𝒞.mp                 hz).2.2.1
  have hc := (𝒞.mp                 hz).2.1
  obtain ⟨ha,hb⟩ := (𝓏                  hc).mp hs'
  let p := q3 z
  have hp : p ∈ (z.1*z.2).primeFactors := q36 hpos
  have hpa : p ∈ z.1.primeFactors := 𝓛.mpr                   
    ⟨𝒩                             hp,hleft,ha.ne_zero⟩
  have hdiff : (label z).1 \ (label z).2.1 = z.2.primeFactors := by
    change ((z.1*z.2).primeFactors.erase p) \ (z.1.primeFactors.erase p) = _
    rw [𝓼                    ha.ne_zero hb.ne_zero]
    have hdis := 𝔷.mp                    hc.disjoint_primeFactors
    ext x
    simp only [𝓅               , 𝓣               , 𝔰               ]
    grind
  have prodErase {v : ℕ} (hv : Squarefree v) (hpv : p ∈ v.primeFactors) :
      p * q2 (v.primeFactors.erase p) = v :=
    (𝔯                     _ (fun i : ℕ => i) hpv).trans (𝒰                                   hv)
  refine ⟨Prod.ext (prodErase ha hpa) ?_,prodErase hs' hp,?_⟩
  · change q2 ((label z).1 \ (label z).2.1) = _
    rw [hdiff]
    exact 𝒰                                   hb
  · rw [q93 hs']
    congr 1
    exact (𝕂                         hp).symm

noncomputable def q38 (n Y : ℕ) (y : ℝ) :=
  (q9 n).filter fun z => y < q3 z ∧ q3 z ≤ Y ∧ q3 z ∣ z.1

theorem q94 {n Y : ℕ} {y : ℝ} (hy : 1 < y) (hs : Squarefree n) :
    (∑ z ∈ q38 n Y y, (2:ℝ)/(z.1*z.2).divisors.card) ≤ q7 y Y n := by
  classical
  let S := q38 n Y y
  let T : Finset Label := (𝒜            Y).powerset.sigma fun D =>
    D.powerset.sigma fun A => q17 y Y D A
  let w (e : Label) : ℝ := if e.2.2 * q2 e.1 ∣ n then (1/2:ℝ)^e.1.card else 0
  have data {z : ℕ × ℕ} (hz : z ∈ S) := (𝒞.mp                 hz)
  have pos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < q3 z := by
    have h := (data hz).2.1
    exact_mod_cast (show (0:ℝ) < q3 z by linarith)
  have key {z : ℕ × ℕ} (hz : z ∈ S) := q81 hs (data hz).1 (pos hz) (data hz).2.2.2
  have sub : S.image label ⊆ T := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := 𝓁.mp                he
    have h := data hz
    have hr := (𝒞.mp                 h.1).2
    have hp := q36 (pos hz)
    have hdec := (key hz).1
    have h1 := congrArg Prod.fst hdec
    have h2 := congrArg Prod.snd hdec
    change (label z).2.2 * q2 (label z).2.1 = z.1 at h1
    change q2 ((label z).1 \ (label z).2.1) = z.2 at h2
    apply 𝓒.mpr               
    constructor
    · apply 𝒴.mpr                  
      intro p hmem
      have hi := 𝔲                       hmem
      exact 𝒪.mpr                ⟨(𝔊             (f := id) hi).trans h.2.2.1,
        𝒩                             hi⟩
    · apply 𝓒.mpr               
      constructor
      · apply 𝒴.mpr                  
        intro p hmem
        obtain ⟨hne,ha⟩ := 𝓣.mp                hmem
        exact 𝓣.mpr                ⟨hne,𝓸                     (dvd_mul_right ..)
          (hs.squarefree_of_dvd hr.2.1).ne_zero ha⟩
      · apply 𝒞.mpr                
        refine ⟨𝒪.mpr                ⟨h.2.2.1,𝒩                             hp⟩,h.2.1,?_,?_⟩
        · simpa only [h1,h2] using hr.2.2.1
        · simpa only [h1,h2] using hr.2.2.2
  have inj : 𝓧         label S := fun a ha b hb hab =>
    (key ha).1.symm.trans ((congrArg q114 hab).trans (key hb).1)
  calc
    _ = ∑ e ∈ S.image label, w e := by
      rw [𝓉                inj]
      apply 𝒱                rfl
      intro z hz
      have h := key hz
      have hd : (label z).2.2 * q2 (label z).1 ∣ n :=
        h.2.1 ▸ (𝒞.mp                 (data hz).1).2.2.1
      dsimp only [w]
      rw [if_pos hd, h.2.2, pow_succ, 𝓷           , 𝔎           ]
      norm_num only [𝓙             , div_pow, one_pow]
      field_simp
    _ ≤ ∑ e ∈ T, w e := 𝒦                                     sub (fun _ _ _ => by
      dsimp [w]; split <;> positivity)
    _ = _ := by simp [T, w, 𝓿               , q7]

end OMA.HT448
namespace OMA.HT448
open Real

noncomputable def q8 (j : ℕ) : ℝ := exp (2^j)
noncomputable def q26 (j : ℕ) : ℕ := ⌊q8 (j+1)⌋₊

theorem q31 (j : ℕ) : 1 < q8 j := one_lt_exp_iff.mpr (by positivity)

private theorem q95 {p M : ℕ} (hp : 3 ≤ p) (hm : (p:ℝ) ≤ q8 M) :
    ∃ j ∈ 𝒥            M, q8 j < p ∧ p ≤ q26 j := by
  induction M with
  | zero =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    simp only [q8, pow_zero] at hm
    linarith [exp_one_lt_three]
  | succ M ih =>
    by_cases h : (p:ℝ) ≤ q8 M
    · obtain ⟨j,hj,hl,hr⟩ := ih h
      exact ⟨j,𝔥                 (by omega) hj,hl,hr⟩
    · exact ⟨M,𝓀.mpr                (by omega),lt_of_not_ge h,𝓵            hm⟩

private noncomputable def q18 (z : ℕ × ℕ) := (1:ℝ)/((z.1*z.2).divisors.card:ℝ)

private theorem q107 {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ q9 n) :
    z.swap ∈ q9 n := by
  obtain ⟨hab,hcop,hd,h1,h2⟩ := 𝒞.mp                 hz
  obtain ⟨ha,hb⟩ := 𝒻.mp                  hab
  exact 𝒞.mpr                 ⟨𝒻.mpr                  ⟨hb,ha⟩,
    hcop.symm,by simpa [𝓇           ] using hd,h2,h1⟩

private theorem q99 {n : ℕ} (hn : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ q9 n) (ht : q3 z ≤ 2) : z = (1,1) := by
  let s := z.1*z.2
  have hd := (𝒞.mp                 hz).2
  have hs : Squarefree s := hn.squarefree_of_dvd hd.2.1
  have sub : s.primeFactors ⊆ {2} := by
    intro p hp
    have h : p ≤ 2 := (𝔊             (f := id) hp).trans ht
    have := (𝒩                             hp).two_le
    simp [show p = 2 by omega]
  have hv : s ∣ 2 := by
    have := 𝓥                              s.primeFactors {2} (fun i : ℕ => i) sub
    simpa [𝒰                                   hs] using this
  have hdv := 𝓋             (by decide : 0 < 2) hv
  have hz1 : 0 < z.1 := 𝓌                       (𝒻.mp                  (𝒞.mp                 hz).1).1
  have hz2 : 0 < z.2 := 𝓌                       (𝒻.mp                  (𝒞.mp                 hz).1).2
  have ha : z.1 ≤ 2 := (𝓰                       _ hz2).trans hdv
  have hb : z.2 ≤ 2 := (Nat.le_mul_of_pos_left _ hz1).trans hdv
  have h1 := hd.2.2.1
  have h2 := hd.2.2.2
  change z.1 * z.2 ≤ 2 at hdv
  apply Prod.ext <;> simp only <;> grind

private theorem q82 {n Y : ℕ} {y : ℝ} (hs : Squarefree n) (hy : 1 < y) :
    (∑ z ∈ (q9 n).filter (fun z => y < q3 z ∧ q3 z ≤ Y),
      q18 z) ≤ q7 y Y n := by
  classical
  let T := q38 n Y y
  let S := (q9 n).filter (fun z => y < q3 z ∧ q3 z ≤ Y)
  have sub : S ⊆ T ∪ T.image Prod.swap := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := 𝒞.mp                 hz
    have hpos : 0 < q3 z := by exact_mod_cast (show (0:ℝ) < q3 z by linarith)
    have hm := q36 hpos
    have hp := 𝒩                             hm
    rcases hp.dvd_mul.mp (𝒲                           hm) with h | h
    · exact 𝓯                     _ (𝒞.mpr                 ⟨hr,hl,hu,h⟩)
    · have he : q3 z.swap = q3 z := by simp [q3,𝓇           ]
      apply 𝓭                     
      exact 𝓁.mpr                ⟨z.swap,𝒞.mpr                
        ⟨q107 hr,he ▸ hl, he ▸ hu, he ▸ h⟩,z.swap_swap⟩
  have hw (z : ℕ × ℕ) : 0 ≤ q18 z := by dsimp [q18]; positivity
  calc
    _ ≤ ∑ z ∈ T ∪ T.image Prod.swap, q18 z :=
      𝒦                                     sub (fun z _ _ => hw z)
    _ ≤ (∑ z ∈ T, q18 z) + ∑ z ∈ T.image Prod.swap, q18 z := by
      have h := 𝔙                      (s₁ := T) (s₂ := T.image Prod.swap) (f := q18)
      linarith [𝒶                 (s := T ∩ T.image Prod.swap) (fun z _ => hw z)]
    _ = ∑ z ∈ T, (2:ℝ)/(z.1*z.2).divisors.card := by
      rw [𝓉                (fun _ _ _ _ e => Prod.swap_injective e), ← 𝒳                     ]
      apply 𝒱                rfl
      intro z _
      simp only [q18, Prod.fst_swap, Prod.snd_swap, 𝓇            z.2 z.1]
      ring
    _ ≤ _ := q94 hy hs

theorem q74 {n M : ℕ} (hs : Squarefree n) (hM : (n:ℝ) ≤ q8 M) :
    q54 n ≤ 1 + ∑ j ∈ 𝒥            M, q7 (q8 j) (q26 j) n := by
  classical
  let R := q9 n
  let f (j : ℕ) (z : ℕ × ℕ) := if q8 j < q3 z ∧ q3 z ≤ q26 j
    then q18 z else 0
  have hpos (j z) : 0 ≤ f j z := by dsimp [f,q18]; split <;> positivity
  have main (z : ℕ × ℕ) (hz : z ∈ R) : q18 z ≤ (if z = (1,1) then 1 else 0) +
      ∑ j ∈ 𝒥            M, f j z := by
    by_cases ht : q3 z ≤ 2
    · obtain rfl := q99 hs hz ht
      simp [q18,𝒶                 (fun j _ => hpos j (1,1))]
    · have hp := q36 (show 0 < q3 z by omega)
      have hpn := (𝒲                           hp).trans (𝒞.mp                 hz).2.2.1
      have h := 𝓋             (𝒹                  hs.ne_zero) hpn
      obtain ⟨j,hj,hl,hu⟩ := q95 (show 3 ≤ q3 z by omega)
        ((show (q3 z:ℝ) ≤ n by exact_mod_cast h).trans hM)
      have hsingle := 𝓱                    (fun j _ => hpos j z) hj
      rw [show f j z = q18 z from if_pos ⟨hl,hu⟩] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left (by split <;> norm_num))
  have hdiag : (∑ z ∈ R, (if z = (1,1) then (1:ℝ) else 0)) ≤ 1 := by
    simp only [𝔟                 ]
    split <;> norm_num
  apply (𝒢                 main).trans
  rw [𝒳                     , 𝒵               (s := R)]
  refine add_le_add hdiag (𝒢                 fun j _ => ?_)
  simpa only [f, 𝒽                ] using q82 (Y := q26 j) hs (q31 j)

end OMA.HT448
namespace OMA.HT448
open Real

/-- Summing a local estimate over the largest prime, the two disjoint factors,
and the prime support gives a single Euler product. -/
theorem q51 {Y : ℕ} {y C : ℝ} (hy : 1 < y) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (K : Finset ℕ → Finset ℕ → ℕ → ℝ)
    (hk : ∀ D ⊆ 𝒜            Y, ∀ A ⊆ D, ∀ p ∈ q17 y Y D A,
      K D A p ≤ (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p)) :
    (∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A, K D A p) ≤
      (C * (4 * log 4 / log y)) * ∏ l ∈ 𝒜            Y, (1 + a l / l) := by
  rw [← q41, 𝒬             ]
  apply 𝒢                
  intro D hD
  rw [𝒬             ]
  apply 𝒢                
  intro A hA
  have h := 𝒢                 (hk D (𝒴.mp                   hD) A (𝒴.mp                   hA))
  rw [← 𝒬             ] at h
  apply h.trans
  rw [mul_right_comm C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (q58 hy (𝒴.mp                   hD) (𝒴.mp                   hA)) hC)
  exact mul_nonneg (by positivity) (𝒸                  (fun p _ => div_nonneg (ha p) (𝒯               _)))

noncomputable def q32 (X : ℕ) (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A,
    if X < (p * q2 D)^2 ∧ p * q2 D ∣ n then (1/2:ℝ)^D.card else 0

theorem q83 {X Y : ℕ} {y h : ℝ} (hX : 0 < X) (hY : 2 ≤ Y) (hy : 1 < y)
    (hh : 0 ≤ h) (ht : h * log Y ≤ 2) (hlog : log Y ≤ 2 * log y) :
    (∑ i ∈ 𝒥            X, q32 X y Y (i+1)) ≤
      X * exp (-(h * log X / 2)) *
        (8 * exp 2 * log 4 * exp (Mertens.mertens2NatConst + 6 * exp 2)) := by
  classical
  let B := exp (-(h * log X / 2))
  let C := (X:ℝ)*B*exp 2
  let K (D : Finset ℕ) (_ : Finset ℕ) (p : ℕ) := ∑ i ∈ 𝒥            X,
    if X < (p * q2 D)^2 ∧ p * q2 D ∣ i+1 then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ 𝒜            Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ q17 y Y D A) : K D A p ≤
      (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, (l:ℝ)^h / l)) * (1/p) := by
    let u := q2 D
    let s := p*u
    have hu0 : 0 < u := q44 hD (fun _ h => (𝒪.mp                h).2)
    have hpY := 𝒪.mp                (𝒞.mp                 hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpY.2.pos
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast 𝓻           hpY.2.pos hu0
    have hB := exp_pos (-(h * log X / 2))
    have hu : (∏ l ∈ D, (l:ℝ)^h / l) = (u:ℝ)^h/u := by
      rw [𝓆                      , finsetProd_rpow _ (fun l : ℕ => (l:ℝ)) (fun _ _ => 𝒯               _) h]
      simp only [u,q2,𝓓            ]
    rw [hu]
    have htilt : (p:ℝ)^h ≤ exp 2 := by
      rw [rpow_def_of_pos hp0]
      apply exp_le_exp.mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (log_le_log hp0 (by exact_mod_cast hpY.1)) hh).trans ht
    by_cases he : X < s^2
    · have hxs : (X:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast he.le
      have hxx := log_le_log (by exact_mod_cast hX) hxs
      rw [log_pow, 𝓙             ] at hxx
      have hfactor : 1 ≤ B * (s:ℝ)^h := by
        rw [rpow_def_of_pos hs0]
        dsimp [B]
        rw [← exp_add]
        apply one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left hxx hh]
      have hfactor' : 1 ≤ B * exp 2 * (u:ℝ)^h := by
        apply hfactor.trans
        dsimp [s]
        rw [𝓷           ,mul_rpow hp0.le (𝒯               _)]
        calc
          _ ≤ B * (exp 2 * (u:ℝ)^h) := by gcongr
          _ = _ := by ring
      have hk' : K D A p = ((X/s:ℕ):ℝ) * (1/2:ℝ)^D.card := by
        dsimp only [K]
        change (∑ i ∈ 𝒥            X, if X < s^2 ∧ s ∣ i+1 then _ else _) = _
        simp only [he,true_and, ← 𝒽                , 𝒿               , nsmul_eq_mul, 𝓢                 ]
      rw [hk']
      calc
        _ ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card := mul_le_mul_of_nonneg_right 𝓈               (by positivity)
        _ ≤ (((X:ℝ)/s) * (1/2:ℝ)^D.card) * (B * exp 2 * (u:ℝ)^h) := by
          simpa using mul_le_mul_of_nonneg_left hfactor' (show 0 ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card by positivity)
        _ = _ := by dsimp [s,C]; push_cast; ring
    · have ht0 : K D A p = 0 := by simp [K,show ¬X < (p*q2 D)^2 from he]
      rw [ht0]
      dsimp [C,B]
      positivity
  have ha := q51 hy (show 0 ≤ C by dsimp [C,B]; positivity) _ (fun p => rpow_nonneg (𝒯               p) _) K hk
  have eq : (∑ i ∈ 𝒥            X, q32 X y Y (i+1)) =
      ∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A, K D A p := by
    unfold q32 K
    rw [𝒵              ]
    apply 𝒱                rfl
    intro D _
    rw [𝒵              ]
    exact 𝒱                rfl (fun _ _ => 𝒵              )
  rw [eq]
  apply ha.trans
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hy0 := log_pos hy
  have hc : 0 ≤ C := by dsimp [C,B]; positivity
  calc
    _ ≤ (C * (4 * log 4 / log y)) *
      (exp (Mertens.mertens2NatConst + 6 * exp 2) * (2 * log y)) :=
      mul_le_mul_of_nonneg_left ((q50 hY hh ht).trans
        (mul_le_mul_of_nonneg_left hlog (exp_nonneg _))) (by positivity)
    _ = _ := by dsimp [C,B]; field_simp; ring

end OMA.HT448
namespace OMA.HT448
open Real

noncomputable def q13 (j : ℕ) := ⌊q8 j⌋₊
private theorem q10 (j : ℕ) : 2 ≤ q13 j := by
  apply 𝓵           
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  exact exp_one_gt_two.le.trans (exp_le_exp.mpr h)

private theorem q47 (j : ℕ) : log (q8 j) = 2^j := log_exp _

private theorem q34 (j : ℕ) :
    log (q26 j) ≤ 2 * log (q8 j) ∧
    j * log 2 - log 2 ≤ log (log (q13 j)) := by
  let y := q8 j
  let Y := q13 j
  have hy := q31 j
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast q10 j
  have hYl : 0 < log Y := log_pos (by linarith)
  constructor
  · have h2 : 2 ≤ q26 j := q10 (j+1)
    calc
      _ ≤ log (q8 (j+1)) := log_le_log (by exact_mod_cast (show 0 < q26 j by omega))
        (𝓶            (exp_nonneg _))
      _ = _ := by rw [q47,q47,pow_succ]; ring
  · have hbound : y ≤ (Y:ℝ)^2 := by
      have := Nat.lt_floor_add_one y
      change y < (Y:ℝ)+1 at this
      nlinarith
    have hl := log_le_log (show 0 < y from (exp_pos _)) hbound
    rw [log_pow] at hl
    have h := log_le_log (log_pos hy) hl
    rw [log_mul (by norm_num) hYl.ne',q47,log_pow] at h
    norm_num only [𝓙             ] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

private theorem q66 (j : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    exp (-d * log (log (q13 j))) ≤
      exp (d*log 2) * exp (-(d*log 2))^j := by
  rw [← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (q34 j).2 hd]

theorem q100 (X : ℕ) :
    ∃ M : ℕ, (X:ℝ) ≤ q8 M ∧ (∀ m, M = m+1 → (2:ℝ)^m ≤ log X) := by
  have h : ∃ M : ℕ, (X:ℝ) ≤ q8 M := by
    refine ⟨X,?_⟩
    have hX : X ≤ 2^X := by
      induction X with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have h := 𝔁                  (n := k); omega
    have hR : (X:ℝ) ≤ 2^X := by exact_mod_cast hX
    exact hR.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨𝔓        h,Nat.find_spec h,?_⟩
  intro m hm
  have hn := Nat.find_min h (show m < 𝔓        h by omega)
  apply (le_log_iff_exp_le (by
    have := lt_of_not_ge hn
    exact (exp_pos _).trans this)).mpr
  exact (lt_of_not_ge hn).le

private noncomputable def delta : ℝ := (5/4)*log (5/4) - 1/4
private noncomputable def eta : ℝ := (1/2)+(5/4)*log (3/4)

noncomputable def q16 (X j : ℕ) := (𝒥            X).filter fun i =>
  (5/4:ℝ)*log (log (q13 j)) < q22 (q13 j) (i+1)

theorem q59 (X j : ℕ) :
    ((q16 X j).card:ℝ) ≤
      X * (exp ((1/4)*Mertens.mertens2NatConst) * exp (delta*log 2)) *
        exp (-(delta*log 2))^j := by
  have h := q73 X (q13 j) (q10 j)
    (z := (5/4:ℝ)) (by norm_num) (5/4)
  apply h.trans
  have he : (5/4:ℝ)-1-(5/4)*log (5/4) = -delta := by dsimp [delta]; ring
  rw [he,show (5/4:ℝ)-1=1/4 by norm_num,exp_add]
  have := q66 j (d := delta) q30.1.le
  calc
    _ ≤ X * (exp ((1/4)*Mertens.mertens2NatConst) *
      (exp (delta*log 2) * exp (-(delta*log 2))^j)) := by gcongr
    _ = _ := by ring

end OMA.HT448
namespace OMA.HT448
open Real

private theorem q108 {n Y : ℕ} (hn : Squarefree n) (q : ℝ) :
    q0 (fun p => if p ≤ Y then q else 1) n = q^(q22 Y n) := by
  classical
  have sets : n.primeFactors.filter (· ≤ Y) = (𝒜            Y).filter (· ∣ n) := by
    ext p
    simp only [𝒞                ,Nat.mem_primeFactors_of_ne_zero hn.ne_zero,𝒪               ]
    tauto
  rw [q0, if_pos hn, q22, ← sets, ← 𝓠                , 𝓺                 ]

private theorem q67 {n Y : ℕ} {q b : ℝ} (hn : Squarefree n)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : (q22 Y n:ℝ) ≤ b*log (log Y)) :
    1 ≤ exp (-(b*log (log Y)*log q)) *
      q0 (fun p => if p ≤ Y then q else 1) n := by
  rw [q108 hn, ← rpow_natCast, rpow_def_of_pos hq, ← exp_add]
  apply one_le_exp_iff.mpr
  nlinarith [mul_le_mul_of_nonpos_right ho (log_nonpos hq.le hq1)]

/-- Count ordinary squarefree multiples of one fixed small support. All prime weights
on the support are retained and the residual factor is counted at the integer cutoff. -/
theorem q71 {X Y s : ℕ} {q b : ℝ} (hY : 2 ≤ Y) (hR : Y ≤ X/s)
    (_hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) :
    (((𝒥            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
      (q22 Y (i+1):ℝ) ≤ b * log (log Y))).card:ℝ) ≤
      ((exp (-(b*log (log Y)*log q)) *
       (2 + 2 * log 4 * exp ((2-q)*Mertens.mertens2NatConst))) *
        exp (-(1-q)*log (log Y))) *
      ((X:ℝ)/s * q0 (fun p => if p ≤ Y then q else 1) s) := by
  classical
  let a (p : ℕ) := if p ≤ Y then q else 1
  let L := exp (-(b*log (log Y)*log q))
  let S := (𝒥            X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
    (q22 Y (i+1):ℝ) ≤ b * log (log Y))
  let r (i : ℕ) := (i+1)/s
  have fac {i} (hi : i ∈ S) : s*r i = i+1 := 𝓊                   (𝒞.mp                 hi).2.1
  have nonneg (v : ℕ) : 0 ≤ q0 a v := by
    unfold q0
    split
    · apply 𝒸                 
      intro p _
      dsimp [a]
      split <;> positivity
    · rfl
  have range : S.image r ⊆ 𝒾          1 (X/s) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := 𝓁.mp                hu
    apply 𝒷.mpr             
    constructor
    · by_contra! h
      have h0 : r i = 0 := by omega
      have := fac hi
      simp [h0] at this
    · exact Nat.div_le_div_right (𝓀.mp                (𝒞.mp                 hi).1)
  have inj : 𝓧         r S := by
    intro i hi j hj e
    have h := (fac hi).symm.trans ((congrArg (s*·) e).trans (fac hj))
    omega
  have per {i} (hi : i ∈ S) : 1 ≤ (L*q0 a s)*q0 a (r i) := by
    obtain ⟨_,_,hf,ho⟩ := 𝒞.mp                 hi
    have h := q67 hf hq hq1 ho
    have hsf : Squarefree (s*r i) := (fac hi).symm ▸ hf
    change 1 ≤ L*q0 a (i+1) at h
    rw [← fac hi, q43 hsf, ← mul_assoc] at h
    exact h
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hL : 0 ≤ L := exp_nonneg _
  let C := 2 + 2 * log 4 * exp ((2-q)*Mertens.mertens2NatConst)
  let V := exp (-(1-q)*log (log Y))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := exp_nonneg _
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, (L*q0 a s)*q0 a (r i) :=
      𝒢                 (fun _ hi => per hi)
    _ = (L*q0 a s) * ∑ m ∈ S.image r, q0 a m := by
      rw [𝓉                inj, 𝒬             ]
    _ ≤ (L*q0 a s) * (C * ((X/s:ℕ):ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (nonneg _))
      exact (𝒦                                     range (fun m _ _ => nonneg m)).trans
        (q57 hY hR hq.le hq1)
    _ ≤ (L*q0 a s) * (C * ((X:ℝ)/s) * V) := by
      gcongr
      · exact mul_nonneg hL (nonneg _)
      · exact 𝓈              
    _ = _ := by dsimp [C,L,V,a]; ring

end OMA.HT448
namespace OMA.HT448
open Real

private noncomputable def q23 (Y : ℕ) (b q : ℝ) :=
  (exp (-(b*log (log Y)*log q)) *
    (2+2*log 4*exp ((2-q)*Mertens.mertens2NatConst))) *
      exp (-(1-q)*log (log Y))

noncomputable def q29 (X Y₀ : ℕ) (y : ℝ) (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A,
    if (p*q2 D)^2 ≤ X ∧ p*q2 D ∣ n ∧ Squarefree n ∧
      (q22 Y₀ n:ℝ) ≤ b * log (log Y₀) then (1/2:ℝ)^D.card else 0

theorem q88 (X Y₀ Y : ℕ) (y b q : ℝ) (hy : 1 < y) (hY : 2 ≤ Y₀)
    (hlow : (Y₀:ℝ) ≤ y) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ 𝒥            X, q29 X Y₀ y Y b (i+1)) ≤
      ((X * q23 Y₀ b q) * (4 * log 4 / log y)) *
        ∏ l ∈ 𝒜            Y, (1 + (if l ≤ Y₀ then q else 1) / l) := by
  classical
  let a (p : ℕ) := if p ≤ Y₀ then q else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  let C := q23 Y₀ b q
  have hC : 0 ≤ C := by
    have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
    dsimp [C,q23]
    positivity
  let K (D A : Finset ℕ) (p : ℕ) := ∑ i ∈ 𝒥            X, if
    (p*q2 D)^2 ≤ X ∧ p*q2 D ∣ i+1 ∧ Squarefree (i+1) ∧
      (q22 Y₀ (i+1):ℝ) ≤ b * log (log Y₀) then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ 𝒜            Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ q17 y Y D A) :
      K D A p ≤ (X * C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p) := by
    let u := q2 D
    let s := p*u
    have hDP (l : ℕ) (hl : l ∈ D) : l.Prime := (𝒪.mp                (hD hl)).2
    have hu : 0 < u := 𝔃               (fun l hl => (hDP l hl).pos)
    have hpr := (𝒪.mp                (𝒞.mp                 hp).1).2
    have hs : 0 < s := 𝓻           hpr.pos hu
    have hpY : Y₀ < p := by exact_mod_cast hlow.trans_lt (𝒞.mp                 hp).2.1
    have hprod : 0 ≤ ∏ l ∈ D, a l / l :=
      𝒸                  (fun l _ => div_nonneg (ha l) (𝒯               _))
    by_cases hsize : s^2 ≤ X
    · have hR := q92 hs (show s*s ≤ X by simpa [sq] using hsize)
          (dvd_mul_right p u) hpY.le
      have hmass := q71 (X := X) (s := s) (b := b) hY hR hs hq hq1
      have hfit : q0 a s ≤ ∏ l ∈ D, a l := by
        by_cases hf : Squarefree s
        · have hc := 𝓎                             hf
          have hsf := (𝓏                  hc).mp hf
          rw [show s = p*u by rfl, q43 hf, q0, if_pos hsf.1,
            q0, if_pos hsf.2, hpr.primeFactors, 𝔩                    ,
            show u.primeFactors = D from Nat.primeFactors_prod hDP]
          simp [a, hpY.not_ge]
        · simpa only [q0,if_neg hf] using 𝒸                  (s := D) (fun l _ => ha l)
      dsimp only [K]
      change (∑ i ∈ 𝒥            X, if s^2 ≤ X ∧ _ then _ else _) ≤ _
      simp only [hsize,true_and,← 𝒽                ,𝒿               ,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1/2:ℝ)^D.card by positivity)).trans
      change (C * ((X:ℝ)/s * q0 a s)) * _ ≤ _
      calc
        _ ≤ (C*((X:ℝ)/s * (∏ l ∈ D, a l)))*(1/2:ℝ)^D.card := by gcongr
        _ = _ := by
          rw [𝓆                      ]
          dsimp [s,u,q2]
          push_cast
          ring
    · have h0 : K D A p = 0 := by simp [K,show ¬(p*q2 D)^2 ≤ X from hsize]
      rw [h0]
      positivity
  have eq : (∑ i ∈ 𝒥            X, q29 X Y₀ y Y b (i+1)) =
      ∑ D ∈ (𝒜            Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ q17 y Y D A, K D A p := by
    unfold q29 K
    rw [𝒵              ]
    apply 𝒱                rfl
    intro D _
    rw [𝒵              ]
    exact 𝒱                rfl (fun _ _ => 𝒵              )
  rw [eq]
  exact q51 hy (mul_nonneg (𝒯               X) hC) a ha K hk

end OMA.HT448
namespace OMA.HT448
open Real

/-- Choice of the first scale with exceptional proportion at most t. -/
theorem q101 {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2) (hd : 0 < d) :
    ∃ J : ℕ, exp (-d)^J ≤ t ∧ (J:ℝ) ≤ log (1/t)/d + 1 := by
  let v := log (1/t)/d
  refine ⟨⌈v⌉₊,?_,?_⟩
  · rw [← exp_nat_mul, ← exp_log ht]
    apply exp_le_exp.mpr
    have h := (div_le_iff₀ hd).mp (Nat.le_ceil v)
    rw [one_div,log_inv] at h
    linarith
  · apply (Nat.ceil_lt_add_one _).le
    exact div_nonneg (log_nonneg (by rw [le_div_iff₀ ht]; linarith)) hd.le

private theorem q48 {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ 𝒥            m, r^j ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)

theorem q84 {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J M : ℕ) :
    ∑ j ∈ 𝓔          J M, r^j ≤ r^J * (1-r)⁻¹ := by
  rw [𝔣                          ]
  simp_rw [pow_add, ← 𝒬             ]
  exact mul_le_mul_of_nonneg_left (q48 hr hr1 _) (pow_nonneg hr _)

/-- All active Rankin remainders together cost a bounded constant.
The last index m satisfies 2^m ≤ log X. -/
theorem q75 {X : ℕ} {m : ℕ} (hm : (2:ℝ)^m ≤ log X) :
    (∑ j ∈ 𝒥            (m+1), exp (-(log X / (2 * 2^j)))) ≤
      (1 - exp (-(1/2:ℝ)))⁻¹ := by
  let r := exp (-(1/2:ℝ))
  calc
    _ ≤ ∑ j ∈ 𝒥            (m+1), r^(m+1-1-j) := by
      apply 𝒢                
      intro j hj
      have hjm : j ≤ m := by simpa using 𝓀.mp                hj
      rw [Nat.add_sub_cancel, ← exp_nat_mul]
      apply exp_le_exp.mpr
      have h : (m-j:ℕ) ≤ (2:ℕ)^(m-j) := by
        induction (m-j) with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; have := 𝔁                  (n := k); omega
      have h' : ((m-j:ℕ):ℝ) ≤ (2:ℝ)^(m-j) := by exact_mod_cast h
      have hh : ((m-j:ℕ):ℝ) * (2:ℝ)^j ≤ log X := by
        calc
          _ ≤ (2:ℝ)^(m-j)*2^j := by gcongr
          _ = 2^m := by rw [← pow_add,𝔀                  hjm]
          _ ≤ _ := hm
      have : ((m-j:ℕ):ℝ)/2 ≤ log X / (2*2^j) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    _ = ∑ j ∈ 𝒥            (m+1), r^j := 𝔛                        _ _
    _ ≤ _ := q48 (exp_nonneg _) (exp_lt_one_iff.mpr (by norm_num)) _

/-- Finite Markov with a late-scale exceptional set. The exceptional terms are
counted once for each scale where they occur. -/
theorem q102 {α : Type*} [DecidableEq α] (U B : Finset α)
    (sub : B ⊆ U) (E : ℕ → α → ℝ) (A : ℕ → Finset α) (J M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ j x, 0 ≤ E j x)
    (hb : ∀ x ∈ B, 1 ≤ t * (1 + ∑ j ∈ 𝒥            M, E j x)) :
    (B.card:ℝ) ≤ (∑ j ∈ 𝓔          J M, ((A j).card:ℝ)) +
      t * (U.card + (∑ j ∈ 𝒥            (min J M), ∑ x ∈ U, E j x) +
        ∑ j ∈ 𝓔          J M, ∑ x ∈ U \ A j, E j x) := by
  classical
  let I := 𝓔          J M
  let V := B \ I.biUnion A
  have cover : B ⊆ I.biUnion A ∪ V := by
    intro x hx
    by_cases h : x ∈ I.biUnion A
    · exact 𝓯                     _ h
    · exact 𝓭                      _ (𝓅.mpr                ⟨hx,h⟩)
  have hc : B.card ≤ (∑ j ∈ I, (A j).card) + V.card :=
    (𝓃                   cover).trans
      ((𝔸                    _ _).trans (Nat.add_le_add_right 𝓖                      _))
  have hV : V ⊆ U := fun x hx => sub (𝓅.mp                hx).1
  have hI : 𝓔          (min J M) M = I := by
    by_cases h : J ≤ M
    · simp [I,min_eq_left h]
    · simp [I,min_eq_right (le_of_not_ge h),𝕆                         (le_of_not_ge h)]
  have hv : (V.card:ℝ) ≤ t * (U.card + (∑ j ∈ 𝒥            (min J M), ∑ x ∈ U, E j x) +
      ∑ j ∈ I, ∑ x ∈ U \ A j, E j x) := by
    calc
      _ = ∑ _ ∈ V, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ V, t * (1 + ∑ j ∈ 𝒥            M, E j x) :=
        𝒢                 (fun x hx => hb x (𝓅.mp                hx).1)
      _ = t * (V.card + (∑ j ∈ 𝒥            (min J M), ∑ x ∈ V, E j x) +
          ∑ j ∈ I, ∑ x ∈ V, E j x) := by
        rw [← 𝒬             , 𝒳                     , 𝒵               (s := V),
          ← 𝔜                            _ (min_le_right J M), hI]
        simp [add_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ht
        refine add_le_add (add_le_add (by exact_mod_cast 𝓃                   hV) ?_) ?_
        · exact 𝒢                 (fun j _ => 𝒦                                     hV (fun x _ _ => hn j x))
        · apply 𝒢                
          intro j hj
          apply 𝒦                                     _ (fun x _ _ => hn j x)
          intro x hx
          exact 𝓅.mpr                ⟨hV hx, fun h =>
            (𝓅.mp                hx).2 (𝓜.mpr                  ⟨j,hj,h⟩)⟩
  exact (show (B.card:ℝ) ≤ (∑ j ∈ I, ((A j).card:ℝ)) + V.card by exact_mod_cast hc).trans
    (add_le_add_right hv _)

end OMA.HT448
namespace OMA.HT448
open Real

private noncomputable def q28 :=
  8 * log 4 * exp (Mertens.mertens2NatConst + 6 * exp 2)
private noncomputable def q19 :=
  8 * exp 2 * log 4 * exp (Mertens.mertens2NatConst + 6 * exp 2)
private noncomputable def q20 :=
  8 * log 4 * (2+2*log 4*exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst)) *
    exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst) * exp (eta*log 2)
private noncomputable def q39 :=
  exp ((1/4)*Mertens.mertens2NatConst) * exp (delta*log 2)

theorem q76 (X j : ℕ) :
    (∑ i ∈ 𝒥            X, q29 X (q13 j) (q8 j) (q26 j) (5/4) (i+1)) ≤
      X * q20 * exp (-(eta*log 2))^j := by
  let Y := q13 j
  let Z := q26 j
  let q := (3/4:ℝ)
  let b := (5/4:ℝ)
  let L := log (log Y)
  let H := (2-q)*Mertens.mertens2NatConst
  let R := 2+2*log 4*exp H
  let G := log (q8 j)
  have hG : 0 < G := log_pos (q31 j)
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hY := q10 j
  have hZ : 2 ≤ Z := q10 (j+1)
  have hlogZ : 0 < log Z := log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hYZ : Y ≤ Z := Nat.floor_le_floor (exp_le_exp.mpr (by
    rw [pow_succ]; have h := pow_pos (by norm_num : (0:ℝ) < 2) j; linarith))
  apply (q88 X Y Z (q8 j) b q (q31 j) hY
    (𝓶            (exp_nonneg _)) (by norm_num [q]) (by norm_num [q])).trans
  have prodB := q49 hY hYZ (q := q) (by norm_num [q]) (by norm_num [q])
  have hp' : (∏ l ∈ 𝒜            Z, (1 + (if l ≤ Y then q else 1)/l)) ≤
      (2 * G) * exp (-(1-q)*L) * exp H := by
    have he : exp (log (log Z) - (1-q)*log (log Y) + H) =
        log Z * exp (-(1-q)*L) * exp H := by
      rw [sub_eq_add_neg,exp_add,exp_add,exp_log hlogZ,neg_mul]
    apply prodB.trans
    rw [he]
    gcongr
    exact (q34 j).1
  have hcoeff : 0 ≤ q23 Y b q := by dsimp [q23]; positivity
  have hident : (exp (-(b*L*log q)) * exp (-(1-q)*L)) *
      exp (-(1-q)*L) = exp (-eta*L) := by
    rw [← exp_add,← exp_add]
    congr 1
    dsimp [eta,q,b]
    ring
  calc
    _ ≤ (((X:ℝ) * q23 Y b q) * (4*log 4/G)) *
        ((2*G) * exp (-(1-q)*L) * exp H) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = (X * (8*log 4*R*exp H)) * exp (-eta*L) := by
      rw [← hident]
      change (((X:ℝ) * ((exp (-(b*L*log q)) * R) * exp (-(1-q)*L))) * _) * _ = _
      field_simp
      ring
    _ ≤ (X * (8*log 4*R*exp H)) * (exp (eta*log 2) * exp (-(eta*log 2))^j) :=
      mul_le_mul_of_nonneg_left (q66 j (by have h := q30.2; change 0 ≤ (1/2:ℝ)+5/4*log (3/4); linarith)) (by positivity)
    _ = _ := by dsimp [q20,R,H,q]; ring

private noncomputable def q11 (j n : ℕ) : ℝ :=
  if Squarefree n then q7 (q8 j) (q26 j) n else 0

private theorem q37 (y : ℝ) (Y n : ℕ) : 0 ≤ q7 y Y n := by
  unfold q7
  exact 𝒶                 (fun _ _ => 𝒶                 (fun _ _ =>
    𝒶                 (fun _ _ => by split <;> positivity)))

private theorem q103 (j n : ℕ) : 0 ≤ q11 j n := by
  unfold q11
  split
  · exact q37 .. 
  · rfl

private theorem q110 (X j : ℕ) :
    (∑ i ∈ 𝒥            X, q11 j (i+1)) ≤ X * q28 := by
  apply le_trans _ (q70 X _ (q31 j) (q10 (j+1)) (q34 j).1)
  exact 𝒢                 (fun i _ => by unfold q11; split <;> first | rfl | exact q37 ..)

private theorem q104 (X j : ℕ) (hX : 0 < X) :
    (∑ i ∈ 𝒥            X \ q16 X j, q11 j (i+1)) ≤
      X * q20 * exp (-(eta*log 2))^j +
      X * exp (-(log X / (2*2^j))) * q19 := by
  let y := q8 j
  let Y := q26 j
  let Y₀ := q13 j
  let S (i : ℕ) := q29 X Y₀ y Y (5/4) (i+1)
  let T (i : ℕ) := q32 X y Y (i+1)
  have hST (i : ℕ) : 0 ≤ S i + T i := by
    dsimp [S,T,q29,q32]
    apply add_nonneg <;> exact 𝒶                 (fun _ _ => 𝒶                 (fun _ _ =>
      𝒶                 (fun _ _ => by split <;> positivity)))
  have hin (i : ℕ) (hi : i ∈ 𝒥            X \ q16 X j) :
      q11 j (i+1) ≤ S i + T i := by
    by_cases hs : Squarefree (i+1)
    · obtain ⟨hiX,hno⟩ := 𝓅.mp                hi
      have ho : (q22 Y₀ (i+1):ℝ) ≤ (5/4:ℝ)*log (log Y₀) :=
        le_of_not_gt (fun he => hno (𝒞.mpr                 ⟨hiX,he⟩))
      simp only [q11,if_pos hs,q7,S,T,q29,q32,← 𝒳                     ]
      apply 𝒢                
      intro D _
      apply 𝒢                
      intro A _
      apply 𝒢                
      intro p _
      simp only [hs, ho, and_self, and_true]
      by_cases h : (p*q2 D)^2 ≤ X <;> simp [h,not_lt.mpr,lt_of_not_ge]
    · simpa only [q11,if_neg hs] using hST i
  have hsum := (𝒢                 hin).trans (𝒦                                    
    𝔤                   (fun i _ _ => hST i))
  rw [𝒳                     ] at hsum
  apply hsum.trans
  apply add_le_add (q76 X j)
  let h : ℝ := (2^j)⁻¹
  have hp : 0 < (2:ℝ)^j := by positivity
  have ht : h * log Y ≤ 2 := by
    have hlog := (q34 j).1
    rw [q47] at hlog
    dsimp [h]
    rw [inv_mul_eq_div,div_le_iff₀ hp]
    exact hlog
  have hbig := q83 hX (q10 (j+1)) (q31 j)
    (show 0 ≤ h by dsimp [h]; positivity) ht (q34 j).1
  have eq : log X / (2*2^j) = h*log X/2 := by dsimp [h]; ring
  rw [eq]
  exact hbig

end OMA.HT448
namespace OMA.HT448
open Real

private theorem q113 {n : ℕ} {t : ℝ} (hb : n ∈ q15 t) {M : ℕ}
    (hM : (n:ℝ) ≤ q8 M) :
    1 ≤ t * (1 + ∑ j ∈ 𝒥            M, q11 j n) := by
  obtain ⟨hs,ht⟩ := hb
  change (Erdos448.tauPlus n:ℝ) < t*n.divisors.card at ht
  have hT : 0 < (n.divisors.card:ℝ) := by
    exact_mod_cast 𝓦.mpr               ⟨1,𝓚.mpr                    hs.ne_zero⟩
  have hcol : (n.divisors.card:ℝ)^2 ≤ Erdos448.tauPlus n * (q52 n:ℝ) := by
    exact_mod_cast q105 n
  have he := (q55 hs).trans (q74 hs hM)
  simp only [q11, if_pos hs]
  have ht0 : 0 < t := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hT.le,𝒯               (α := ℝ) (Erdos448.tauPlus n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he ht0.le)
  rw [← mul_div_assoc,le_div_iff₀ hT,one_mul]
  apply (mul_le_mul_iff_left₀ hT).mp
  have h := mul_le_mul_of_nonneg_right ht.le (𝒯               (α := ℝ) (q52 n))
  nlinarith only [hcol,h]

open scoped Classical in
private theorem q72 (t : ℝ) (X : ℕ) :
    (q6 (q15 t) X).card =
      ((𝒥            X).filter (fun i => i+1 ∈ q15 t)).card := by
  classical
  let S := (𝒥            X).filter (fun i => i+1 ∈ q15 t)
  have e : q6 (q15 t) X = S.image (·+1) := by
    ext n
    simp only [q6,𝒞                ,𝒷             ,𝓁               ,S,𝓀               ]
    constructor
    · rintro ⟨⟨hn,hX⟩,h⟩
      refine ⟨n-1,⟨by omega,?_⟩,by omega⟩
      simpa [𝔀                  hn] using h
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,h⟩
  rw [e,𝕀                              _ (fun _ _ h => Nat.add_right_cancel h)]

theorem squarefree_finite : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((q6 (q15 t) X).card:ℝ) ≤ X * (C * (t * log (2/t))) := by
  classical
  let d := delta * log 2
  let a := exp (-d)
  let b := exp (-(eta * log 2))
  let r := exp (-(1/2:ℝ))
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < d := mul_pos q30.1 h2
  have heta : 0 < eta := by change 0 < (1/2:ℝ)+5/4*log (3/4); linarith [q30.2]
  have ha : a < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hb : b < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos heta h2))
  have hr : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have ha0 : 0 ≤ a := exp_nonneg _
  have hb0 : 0 ≤ b := exp_nonneg _
  have h4 := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have hu : 0 ≤ q28 := by dsimp [q28]; positivity
  have hv : 0 ≤ q20 := by dsimp [q20]; positivity
  have hw : 0 ≤ q19 := by dsimp [q19]; positivity
  have hx : 0 ≤ q39 := by dsimp [q39]; positivity
  have ha' : 0 < 1-a := sub_pos.mpr ha
  have hb' : 0 < 1-b := sub_pos.mpr hb
  have hr' : 0 < 1-r := sub_pos.mpr hr
  let F := q39 * (1-a)⁻¹ + 1 + q28 + q20 * (1-b)⁻¹ + q19 * (1-r)⁻¹
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨2*F+q28/d,by positivity,?_⟩
  intro t ht ht1 X
  rw [q72]
  by_cases hX : X = 0
  · subst X; simp
  have hX0 : 0 < X := 𝒹                  hX
  obtain ⟨M,hM,hactive⟩ := q100 X
  obtain ⟨J,hJ,hJ'⟩ := q101 ht ht1 hd
  let I := 𝓔          J M
  let E (j i : ℕ) := q11 j (i+1)
  let B := (𝒥            X).filter (fun i => i+1 ∈ q15 t)
  have point (i : ℕ) (hi : i ∈ B) : 1 ≤ t * (1 + ∑ j ∈ 𝒥            M, E j i) :=
    q113 (𝒞.mp                 hi).2 ((show ((i+1:ℕ):ℝ) ≤ X by exact_mod_cast
      (𝓀.mp                (𝒞.mp                 hi).1)).trans hM)
  have hmark := q102 (𝒥            X) B (𝓲                    ..) E
    (q16 X) J M ht.le (fun j i => q103 j (i+1)) point
  have hexc : (∑ j ∈ I, ((q16 X j).card:ℝ)) ≤
      X * q39 * (t * (1-a)⁻¹) := by
    apply (𝒢                 (fun j (_ : j ∈ I) => q59 X j)).trans
    change (∑ j ∈ I, ((X:ℝ)*q39)*a^j) ≤ _
    rw [← 𝒬             ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (q84 ha0 ha J M).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  have hearly : (∑ j ∈ 𝒥            (min J M), ∑ i ∈ 𝒥            X, E j i) ≤ J*(X*q28) := by
    apply (𝒢                 (fun j (_ : j ∈ 𝒥            (min J M)) => q110 X j)).trans
    simp only [𝒿               ,𝓾                ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left J M) (by positivity)
  let err (j : ℕ) := exp (-(log X / (2*2^j)))
  have herr : (∑ j ∈ I, err j) ≤ (1-r)⁻¹ := by
    apply (𝒦                                     (show I ⊆ 𝒥            M from fun j hj =>
      𝓀.mpr                (𝔉.mp              hj).2) (fun j _ _ => exp_nonneg _)).trans
    cases M with
    | zero => simpa using (inv_nonneg.mpr hr'.le)
    | succ m => exact q75 (hactive m rfl)
  have hlate : (∑ j ∈ I, ∑ i ∈ 𝒥            X \ q16 X j, E j i) ≤
      X*q20*(1-b)⁻¹ + (X*q19)*(1-r)⁻¹ := by
    apply (𝒢                 (fun j (_ : j ∈ I) => q104 X j hX0)).trans
    change (∑ j ∈ I, (X*q20*b^j + X*err j*q19)) ≤ _
    simp_rw [mul_right_comm (X:ℝ) (err _) q19]
    rw [𝒳                     ,← 𝒬             ,← 𝒬             ]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left herr (by positivity))
    exact (𝒦                                     (show I ⊆ 𝒥            M from
      fun _ h => 𝓀.mpr                (𝔉.mp              h).2) (fun j _ _ => pow_nonneg hb0 j)).trans (q48 hb0 hb M)
  rw [𝓾                ] at hmark
  apply hmark.trans
  apply (add_le_add hexc (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hearly (X:ℝ)) hlate) ht.le)).trans
  have hlog := log_div (by norm_num : (2:ℝ) ≠ 0) ht.ne'
  have hL : 1/2 ≤ log (2/t) := by
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    linarith [log_two_gt_d9]
  have hL' : log (1/t) ≤ log (2/t) := by rw [one_div,log_inv,hlog]; linarith
  calc
    _ ≤ X*t*(F + q28/d*log (1/t)) := by
      apply le_trans (b := X*q39*(t*(1-a)⁻¹) + t*
        (X+(log (1/t)/d+1)*(X*q28)+(X*q20*(1-b)⁻¹+(X*q19)*(1-r)⁻¹))) _ ?_
      · gcongr
      · apply le_of_eq
        dsimp [F]
        ring
    _ ≤ X*t*((2*F+q28/d)*log (2/t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hL hF, mul_le_mul_of_nonneg_left hL' (div_nonneg hu hd.le)]
    _ = _ := by ring

end OMA.HT448

theorem OMA.solution : type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound :=
  OMA.HT448.of_squarefree_finite OMA.HT448.squarefree_finite
