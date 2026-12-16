import OMAReductions.R_arxiv_2501_07319_R1

-- Reduction arxiv-2501.07319.R1.H2.R2 of step arxiv-2501.07319.R1.H2
-- Credit: @Falcury

/-! # Persistence by projected corners of the homological degrees

For any monomial ideal, its quotient's associated primes correspond exactly
to minimal hitting sets of the supports obtained by independently thresholding
the generators in each coordinate (prime_terms, corner_iff, thresholds).
For powers of edge ideals, the signed cone contraction bounds the relevant
Betti degrees coordinatewise by the power. Hence finite_test and transfer_iff
work with finite boxes, without assuming strong persistence.
-/

namespace OMA.R_arxiv_2501_07319_R1_H2_R2

open OMA.S_arxiv_2501_07319 MvPolynomial Finset
open scoped Classical Pointwise

variable {n : ℕ} {K : Type} [Field K]

variable {J P : Ideal (MvPolynomial (Fin n) K)} {D : Set (Exponent n)}

-- Quotient calculation adapted from @pmaster and the R1.H1 solution.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/proofs/arxiv-2501.07319.R1.H1.lean#L633-L686 (via LTS Wiki)
theorem assoc_iff :
    P ∈ associatedToQuotient J ↔ P.IsPrime ∧
      ∃ f : MvPolynomial (Fin n) K, ∀ g, g ∈ P ↔ g * f ∈ J := by
  change IsAssociatedPrime P (MvPolynomial (Fin n) K ⧸ J) ↔ _
  rw [isAssociatedPrime_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨f,fun g => ?_⟩
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl
  · rintro ⟨f,hf⟩
    refine ⟨Ideal.Quotient.mk J f,?_⟩
    ext g
    rw [hf, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    rfl

theorem least_support (Q : MvPolynomial (Fin n) K → Prop) (ex : ∃ f, Q f) :
    ∃ f, Q f ∧ ∀ g, Q g → f.support.card ≤ g.support.card := by
  have E : ∃ k : ℕ, ∃ f, Q f ∧ f.support.card = k :=
    ex.elim fun f h => ⟨_,f,h,rfl⟩
  obtain ⟨f,h,e⟩ := Nat.find_spec E
  exact ⟨f,h,fun g hg => e.le.trans (Nat.find_min' E ⟨g,hg,rfl⟩)⟩

theorem erase_term (f : MvPolynomial (Fin n) K) (a : Exponent n) (ha : a ∈ f.support) :
    (f - monomial a (coeff a f)).support.card < f.support.card := by
  apply card_lt_card
  have drop : ∀ b ∈ (f - monomial a (coeff a f)).support, b ≠ a ∧ b ∈ f.support := by
    intro b hb
    rw [mem_support_iff,coeff_sub,coeff_monomial] at hb
    by_cases h : a = b
    · subst b; simp at hb
    · exact ⟨Ne.symm h,mem_support_iff.mpr (by simpa [h] using hb)⟩
  exact ⟨fun _ h => (drop _ h).2,fun h => (drop _ (h ha)).1 rfl⟩

theorem shifted_support (f : MvPolynomial (Fin n) K) (a : Exponent n) :
    (f * monomial a 1).support = f.support.image (fun b => b + a) := by
  apply Subset.antisymm
  · intro b hb
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (support_mul _ _ hb)
    have e : v = a := mem_singleton.mp (support_monomial_subset hv)
    subst v
    exact mem_image_of_mem _ hu
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    rw [mem_support_iff,coeff_mul_monomial,mul_one]
    exact mem_support_iff.mp hu

theorem scale_term {a : Exponent n} (h : monomial a 1 ∈ P) (c : K) :
    monomial a c ∈ P := by
  simpa only [C_mul_monomial,mul_one] using P.mul_mem_left (C c) h

theorem span_test (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (a : Exponent n) : monomial a 1 ∈ J ↔ ∃ d ∈ D, d ≤ a := by
  rw [hj,mem_ideal_span_monomial_image]
  simp [support_monomial]

theorem termwise (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (f : MvPolynomial (Fin n) K) : f ∈ J ↔ ∀ a ∈ f.support, monomial a 1 ∈ J := by
  simp_rw [span_test hj]
  rw [hj,mem_ideal_span_monomial_image]

/-- A witness of least support has the right annihilator on every term.
Indeed multiplying it by any monomial outside P gives another witness
with at most that support size, hence with no terms that can be removed. -/
theorem atomize (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (hP : P ∈ associatedToQuotient J) :
    ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ (∀ g, g ∈ P ↔ g * f ∈ J) ∧
      ∀ a ∈ f.support, ∀ b : Exponent n, monomial b 1 ∈ P ↔ monomial (a+b) 1 ∈ J := by
  obtain ⟨prime,ex⟩ := assoc_iff.mp hP
  let Q := fun f : MvPolynomial (Fin n) K => ∀ g, g ∈ P ↔ g * f ∈ J
  obtain ⟨f,hf,least⟩ := least_support Q ex
  have nz : f ≠ 0 := by
    intro e
    exact prime.one_notMem ((hf 1).mpr (by simp [e]))
  refine ⟨f,nz,hf,?_⟩
  intro a ha b
  let m := monomial b (1 : K)
  have sup : a+b ∈ (f*m).support := by
    rw [shifted_support]
    exact mem_image_of_mem _ ha
  constructor
  · intro hm
    exact (termwise hj _).mp ((mul_comm m f) ▸ (hf m).mp hm : f*m ∈ J) _ sup
  intro h
  by_contra hb
  have hm : Q (f*m) := by
    intro g
    rw [← mul_assoc, mul_right_comm g f m, ← hf, prime.mul_mem_iff_mem_or_mem]
    exact or_iff_left hb |>.symm
  let z := monomial (a+b) (coeff (a+b) (f*m))
  have hz : z ∈ J := scale_term h _
  have sub : Q (f*m-z) := by
    intro g
    rw [mul_sub, hm]
    exact ⟨fun h' => J.sub_mem h' (J.mul_mem_left g hz),
      fun h' => by simpa using J.add_mem h' (J.mul_mem_left g hz)⟩
  have small : (f*m).support.card ≤ f.support.card := by
    rw [shifted_support]
    exact card_image_le
  exact (not_lt_of_ge (least _ sub)) ((erase_term _ _ sup).trans_le small)

theorem prime_terms (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (hP : P ∈ associatedToQuotient J)
    (g : MvPolynomial (Fin n) K) : g ∈ P ↔ ∀ b ∈ g.support, monomial b 1 ∈ P := by
  constructor
  · intro hg
    by_contra bad
    let Q := fun u : MvPolynomial (Fin n) K =>
      u ∈ P ∧ ¬ ∀ b ∈ u.support, monomial b 1 ∈ P
    obtain ⟨u,⟨hu,hn⟩,minimal⟩ := least_support Q ⟨g,hg,bad⟩
    obtain ⟨f,nf,hf,atom⟩ := atomize hj hP
    have nu : u ≠ 0 := by intro e; exact hn (by simp [e])
    obtain ⟨c,hc⟩ := support_nonempty.mpr (mul_ne_zero nf nu)
    have hfu : f*u ∈ J := by rw [mul_comm]; exact (hf u).mp hu
    have hjc := (termwise hj _).mp hfu c hc
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (support_mul _ _ hc)
    have pb := (atom a ha b).mpr hjc
    apply (not_lt_of_ge (minimal (u - monomial b (coeff b u)) ?_)) (erase_term u b hb)
    refine ⟨P.sub_mem hu (scale_term pb _),fun h => hn ?_⟩
    intro x hx
    by_cases bx : b = x
    · exact bx ▸ pb
    exact h x (by simpa [mem_support_iff,coeff_sub,coeff_monomial,bx] using hx)
  · intro h
    rw [g.as_sum]
    exact Ideal.sum_mem _ (fun b hb => scale_term (h b hb) _)

/-- A single exponent suffices, even if the original annihilator witness
was a many-term polynomial. -/
theorem witness (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (hP : P ∈ associatedToQuotient J) :
    ∃ a : Exponent n, ∀ b : Exponent n, monomial b 1 ∈ P ↔ ∃ d ∈ D, d ≤ a+b := by
  obtain ⟨f,nf,_,atom⟩ := atomize hj hP
  obtain ⟨a,ha⟩ := support_nonempty.mpr nf
  exact ⟨a,fun b => (atom a ha b).trans (span_test hj _)⟩

/-- Membership of a monomial in a prime is detected by one variable. -/
theorem hits (prime : P.IsPrime) (b : Exponent n) :
    monomial b 1 ∈ P ↔ ∃ j : Fin n, X j ∈ P ∧ 0 < b j := by
  let _ : P.IsPrime := prime
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have pos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    exact ⟨j,(prime.pow_mem_iff_mem _ pos).mp h,pos⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j,Finsupp.mem_support_iff.mpr h.ne',(prime.pow_mem_iff_mem _ h).mpr hj⟩

/-- Missing monomial criterion in terms of strict coordinate maxima.
No finiteness of the set of generators D is needed. -/
theorem staircase (S : Set (Fin n)) :
    (∃ a : Exponent n, ∀ b : Exponent n,
      (∃ j ∈ S, 0 < b j) ↔ ∃ d ∈ D, d ≤ a+b) ↔
    ∃ w : Fin n → Exponent n,
      (∀ j ∈ S, w j ∈ D ∧ 0 < w j j ∧ ∀ t ∈ S, t ≠ j → w j t < w t t) ∧
      (∀ d ∈ D, ∃ t ∈ S, w t t ≤ d t) := by
  constructor
  · rintro ⟨a,ha⟩
    have miss (d) (hd : d ∈ D) : ∃ t ∈ S, a t < d t := by
      obtain ⟨t,ht,gt⟩ := (ha (d-a)).mpr ⟨d,hd,by
        intro j
        simp only [Finsupp.add_apply,Finsupp.tsub_apply]
        omega⟩
      exact ⟨t,ht,by simpa [Finsupp.tsub_apply] using gt⟩
    have get (j) : ∃ d : Exponent n, j ∈ S → d ∈ D ∧ d ≤ a + Finsupp.single j 1 := by
      by_cases hj : j ∈ S
      · obtain ⟨d,hd,le⟩ := (ha (Finsupp.single j 1)).mp ⟨j,hj,by simp⟩
        exact ⟨d,fun _ => ⟨hd,le⟩⟩
      · exact ⟨0,fun h => (hj h).elim⟩
    choose w hw using get
    have off {j t} (hj : j ∈ S) (ne : t ≠ j) : w j t ≤ a t := by
      simpa [Finsupp.single_apply,Ne.symm ne] using (hw j hj).2 t
    have diag (j) (hj : j ∈ S) : w j j = a j + 1 := by
      obtain ⟨t,_,gt⟩ := miss _ (hw j hj).1
      have eq : t = j := Classical.byContradiction fun ne => gt.not_ge (off hj ne)
      subst t
      have le : w j j ≤ a j + 1 := by simpa using (hw j hj).2 j
      omega
    refine ⟨w,fun j hj => ⟨(hw j hj).1,by rw [diag j hj]; omega,?_⟩,?_⟩
    · intro t ht ne
      rw [diag t ht]
      exact Nat.lt_succ_of_le (off hj ne)
    · intro d hd
      obtain ⟨t,ht,gt⟩ := miss _ hd
      exact ⟨t,ht,by rw [diag t ht]; exact gt⟩
  · rintro ⟨w,hw,cover⟩
    let a : Exponent n := Finsupp.equivFunOnFinite.symm
      (fun t => if t ∈ S then w t t - 1 else univ.sup (fun j => w j t))
    have onS (t) (ht : t ∈ S) : a t = w t t - 1 := if_pos ht
    refine ⟨a,fun b => ⟨?_,?_⟩⟩
    · rintro ⟨j,hj,pos⟩
      refine ⟨w j,(hw j hj).1,fun t => ?_⟩
      rw [Finsupp.add_apply]
      by_cases ht : t ∈ S
      · rw [onS _ ht]
        by_cases e : t = j
        · subst t; omega
        · have := (hw j hj).2.2 t ht e
          omega
      · have out : a t = univ.sup (fun u => w u t) := if_neg ht
        rw [out]
        exact (Finset.le_sup (s := univ) (f := fun u => w u t) (mem_univ j)).trans (Nat.le_add_right _ _)
    · rintro ⟨d,hd,le⟩
      obtain ⟨t,ht,hi⟩ := cover d hd
      have top := le t
      rw [Finsupp.add_apply,onS t ht] at top
      have := (hw t ht).2.1
      exact ⟨t,ht,by omega⟩

/-- Coordinate primes, including the empty support, by killing variables. -/
theorem coordinate_prime (S : Set (Fin n)) :
    (Ideal.span (X '' S : Set (MvPolynomial (Fin n) K))).IsPrime := by
  let f : (↥(Sᶜ : Set (Fin n))) → Fin n := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (↥(Sᶜ : Set (Fin n))) K := killCompl hf
  suffices Ideal.span (X '' S : Set (MvPolynomial (Fin n) K)) = RingHom.ker F by
    rw [this]
    exact RingHom.ker_isPrime F
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,hj,rfl⟩
    have nr : j ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      exact i.property hj
    rw [SetLike.mem_coe,RingHom.mem_ker]
    simp only [F,killCompl,aeval_X,dif_neg nr]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [mem_ideal_span_X_image]
    intro b hb
    by_contra! h
    have sub : (b.support : Set (Fin n)) ⊆ Set.range f := by
      intro j hj
      exact ⟨⟨j,fun e => Finsupp.mem_support_iff.mp hj (h j e)⟩,rfl⟩
    have he := congrArg (coeff (b.comapDomain f hf.injOn)) hp
    change coeff _ (killCompl hf p) = coeff _ (0 : MvPolynomial (↥(Sᶜ : Set (Fin n))) K) at he
    rw [coeff_killCompl, Finsupp.mapDomain_comapDomain _ hf b sub, coeff_zero] at he
    exact mem_support_iff.mp hb he

theorem coordinate_eq (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (hP : P ∈ associatedToQuotient J) :
    P = Ideal.span (X '' {j : Fin n | X j ∈ P}) := by
  ext g
  rw [prime_terms hj hP, mem_ideal_span_X_image]
  simp_rw [hits (assoc_iff.mp hP).1]
  simp [Nat.pos_iff_ne_zero]

/-- Exact characterization for the quotient, in both directions. -/
theorem corner_iff (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (S : Set (Fin n)) :
    Ideal.span (X '' S) ∈ associatedToQuotient J ↔
    ∃ w : Fin n → Exponent n,
      (∀ j ∈ S, w j ∈ D ∧ 0 < w j j ∧ ∀ t ∈ S, t ≠ j → w j t < w t t) ∧
      (∀ d ∈ D, ∃ t ∈ S, w t t ≤ d t) := by
  rw [← staircase]
  constructor
  · intro hp
    obtain ⟨a,ha⟩ := witness hj hp
    refine ⟨a,fun b => ?_⟩
    rw [← ha,mem_ideal_span_X_image]
    simp [support_monomial,Nat.pos_iff_ne_zero]
  · rintro ⟨a,ha⟩
    refine assoc_iff.mpr ⟨coordinate_prime S,monomial a 1,?_⟩
    intro g
    rw [mem_ideal_span_X_image,hj,mem_ideal_span_monomial_image,shifted_support]
    simp only [forall_mem_image]
    exact forall_congr' fun b => forall_congr' fun _ => by
      simpa only [add_comm b a,Nat.pos_iff_ne_zero] using ha b

-- Adapted from @mfmiami, now tracking each exponent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/reductions/arxiv-2501.07319.R1.lean#L53-L68 (via LTS Wiki)
private lemma edgeIdeal_eq_span_monomials {n : ℕ} (K : Type) [Field K]
    (G : SimpleGraph (Fin n)) :
    ∃ A : Set (Exponent n), (∀ a ∈ A, ∀ j, a j ≤ 1) ∧
      edgeIdeal K G = Ideal.span {f | ∃ a ∈ A, f = MvPolynomial.monomial a (1 : K)} := by
  refine ⟨{a | ∃ u v : Fin n, G.Adj u v ∧ a = Finsupp.single u 1 + Finsupp.single v 1}, ?_, ?_⟩
  · rintro a ⟨u,v,h,rfl⟩ j
    have := h.ne
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    split_ifs <;> grind
  unfold edgeIdeal
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨Finsupp.single u 1 + Finsupp.single v 1, ⟨u, v, huv, rfl⟩, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  · rintro ⟨a, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨u, v, huv, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9ea66814e910912854a4eb7ba365827eb16f596/reductions/arxiv-2501.07319.R1.lean#L70-L85 (via LTS Wiki)
private lemma span_monomials_mul {n : ℕ} {K : Type} [Field K]
    (A B : Set (Exponent n)) :
    Ideal.span {f | ∃ a ∈ A, f = MvPolynomial.monomial a (1 : K)} *
      Ideal.span {f | ∃ b ∈ B, f = MvPolynomial.monomial b (1 : K)} =
    Ideal.span {f | ∃ c ∈ {c | ∃ a ∈ A, ∃ b ∈ B, c = a + b},
      f = MvPolynomial.monomial c (1 : K)} := by
  rw [Ideal.span_mul_span']
  congr 1
  ext f
  simp only [Set.mem_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [MvPolynomial.monomial_mul, mul_one]⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨MvPolynomial.monomial a 1, ⟨a, ha, rfl⟩, MvPolynomial.monomial b 1, ⟨b, hb, rfl⟩,
      by rw [MvPolynomial.monomial_mul, mul_one]⟩

theorem bounded_generators (K : Type) [Field K] (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∃ D : Set (Exponent n), (∀ d ∈ D, ∀ j, d j ≤ k) ∧
      (edgeIdeal K G)^k = Ideal.span ((fun u => monomial u (1 : K)) '' D) := by
  suffices ∃ D : Set (Exponent n), (∀ d ∈ D, ∀ j, d j ≤ k) ∧
      (edgeIdeal K G)^k = Ideal.span {f | ∃ d ∈ D, f = monomial d (1 : K)} by
    obtain ⟨D,h,e⟩ := this
    refine ⟨D,h,e.trans ?_⟩
    congr 1
    ext f
    simp only [Set.mem_ofPred, Set.mem_image]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  induction k with
  | zero =>
    refine ⟨{0},by simp,?_⟩
    have e : {f | ∃ d ∈ ({0} : Set (Exponent n)), f = monomial d (1 : K)} =
        ({1} : Set (MvPolynomial (Fin n) K)) := by ext; simp
    rw [e,pow_zero,Ideal.span_singleton_one,Ideal.one_eq_top]
  | succ k ih =>
    obtain ⟨A,hA,eA⟩ := ih
    obtain ⟨B,hB,eB⟩ := edgeIdeal_eq_span_monomials K G
    rw [pow_succ,eA,eB,span_monomials_mul]
    refine ⟨_,?_,rfl⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩ j
    exact Nat.add_le_add (hA _ ha j) (hB _ hb j)

/-- If a multidegree exceeds the generator bound in one coordinate, the
Koszul complex in that multidegree is a cone. -/
theorem add_vertex (hj : J = Ideal.span ((fun u => monomial u (1 : K)) '' D))
    (a : Exponent n) (r : Fin n) (pos : 0 < a r) (gt : ∀ d ∈ D, d r < a r)
    (S : Support n) (nr : r ∉ S) (face : KoszulFace J a S) :
    KoszulFace J a (insert r S) := by
  refine ⟨fun j h => (mem_insert.mp h).elim (fun e => e.symm ▸ pos) (face.1 j),?_⟩
  obtain ⟨d,hd,le⟩ := (span_test hj _).mp face.2
  rw [span_test hj _,sum_insert nr]
  refine ⟨d,hd,fun j => ?_⟩
  rw [Finsupp.tsub_apply,Finsupp.add_apply]
  by_cases e : r = j
  · subst j
    have z : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) r = 0 := by
      rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; contradiction)
    rw [z,Finsupp.single_eq_same]
    have := gt d hd
    omega
  · specialize le j
    rw [Finsupp.tsub_apply] at le
    simpa [Finsupp.single_apply,e] using le

/-- The signed cone operator contracts every cycle, with no restriction
on the degree or the characteristic of the coefficient field. -/
theorem cone_boundary (r : Fin n) (z : Support n → K)
    (cycle : ∀ S, boundary z S = 0) :
    let w := fun S : Support n =>
      if r ∈ S then (-1 : K) ^ (S.filter fun v => v < r).card * z (S.erase r) else 0
    ∀ S, boundary w S = z S := by
  intro w
  let s (S : Support n) (j : Fin n) := (-1 : K) ^ (S.filter fun v => v < j).card
  have sq (S : Support n) (j : Fin n) : s S j * s S j = 1 := by
    unfold s
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  have self (S : Support n) (hr : r ∉ S) : w (insert r S) = s S r * z S := by
    simp [w,s,filter_insert,hr]
  have sign (S : Support n) (j t : Fin n) (ht : t ∉ S) :
      s (insert t S) j = if t < j then -s S j else s S j := by
    unfold s
    rw [filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (fun h => ht (mem_filter.mp h).1),pow_succ,mul_neg_one]
    · rfl
  intro U
  by_cases hu : r ∈ U
  · let S := U.erase r
    have hr : r ∉ S := notMem_erase _ _
    have eq : U = insert r S := (insert_erase hu).symm
    rw [eq]
    let L := univ.filter (fun j => j ∉ S)
    have mem : r ∈ L := mem_filter.mpr ⟨mem_univ _,hr⟩
    have cut : univ.filter (fun j => j ∉ insert r S) = L.erase r := by
      ext j
      simp [L]
    let f (j : Fin n) := s S j * z (insert j S)
    have zero : ∑ j ∈ L, f j = 0 := cycle S
    rw [← add_sum_erase _ f mem] at zero
    have rem : ∑ j ∈ L.erase r, f j = -f r := by
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans zero)
    unfold boundary
    rw [cut]
    change ∑ j ∈ L.erase r, s (insert r S) j * w (insert j (insert r S)) = z (insert r S)
    calc
      _ = ∑ j ∈ L.erase r, -s S r * f j := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨ne,hj⟩ := mem_erase.mp hj
        have nj := (mem_filter.mp hj).2
        rw [insert_comm j r,self _ (by simp [hr,ne.symm]), sign S j r hr,sign S r j nj]
        unfold f
        rcases lt_or_gt_of_ne ne with lt|lt
        · rw [if_neg lt.not_gt,if_pos lt]; ring
        · rw [if_pos lt,if_neg lt.not_gt]; ring
      _ = z (insert r S) := by
        rw [← mul_sum,rem,neg_mul_neg]
        unfold f
        rw [← mul_assoc,sq,one_mul]
  · unfold boundary
    rw [sum_eq_single_of_mem r (mem_filter.mpr ⟨mem_univ _,hu⟩)]
    · change s U r * w (insert r U) = z U
      rw [self U hu,← mul_assoc,sq,one_mul]
    · intro j _ ne
      simp [w,hu,Ne.symm ne]

theorem bounded_homology (G : SimpleGraph (Fin n)) (k i : ℕ) {a : Exponent n}
    (h : HasKoszulHomology ((edgeIdeal K G)^k) a i) (r : Fin n) : a r ≤ k := by
  by_contra! gt
  obtain ⟨D,hd,hj⟩ := bounded_generators K G k
  obtain ⟨z,chain,cycle,bad⟩ := h
  apply bad
  refine ⟨_,?_,cone_boundary r z cycle⟩
  intro S hs
  by_cases mem : r ∈ S
  · have nz : z (S.erase r) ≠ 0 := by intro e; simp [e] at hs
    obtain ⟨size,face⟩ := chain _ nz
    have v := add_vertex hj a r (by omega) (fun d he => (hd d he r).trans_lt gt)
      _ (notMem_erase _ _) face
    rw [insert_erase mem] at v
    exact ⟨by rw [← size,card_erase_add_one mem],v⟩
  · simp [mem] at hs

/-- A threshold vector gives sets of coordinates, one for each generator.
We need exactly a minimal hitting set of these sets. Maximizing the vector
without losing the hitting property recovers strict diagonal witnesses. -/
theorem thresholds (S : Set (Fin n)) (k : ℕ) (bd : ∀ d ∈ D, ∀ j, d j ≤ k) :
    (∃ w : Fin n → Exponent n,
      (∀ j ∈ S, w j ∈ D ∧ 0 < w j j ∧ ∀ t ∈ S, t ≠ j → w j t < w t t) ∧
      (∀ d ∈ D, ∃ t ∈ S, w t t ≤ d t)) ↔
    ∃ a : Fin n → Fin (k+1),
      (∀ d ∈ D, ∃ t ∈ S, (a t).val < d t) ∧
      (∀ j ∈ S, ∃ d ∈ D, ∀ t ∈ S, t ≠ j → d t ≤ (a t).val) := by
  constructor
  · rintro ⟨w,hw,cover⟩
    let a : Fin n → Fin (k+1) :=
      fun t => ⟨min k (w t t - 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
    have eq (t) (h : t ∈ S) : (a t).val = w t t - 1 :=
      min_eq_right ((Nat.sub_le _ _).trans (bd _ (hw t h).1 t))
    refine ⟨a,?_,?_⟩
    · intro d hd
      obtain ⟨t,ht,le⟩ := cover d hd
      have := (hw t ht).2.1
      exact ⟨t,ht,by rw [eq t ht]; omega⟩
    · intro j hj
      refine ⟨w j,(hw j hj).1,fun t ht ne => ?_⟩
      rw [eq t ht]
      have := (hw j hj).2.2 t ht ne
      omega
  · rintro ⟨a,hit,priv⟩
    let M := (univ : Finset (Fin n → Fin (k+1))).filter fun b =>
      a ≤ b ∧ ∀ d ∈ D, ∃ t ∈ S, (b t).val < d t
    obtain ⟨b,hb,maxb⟩ := exists_max_image M (fun b => ∑ j, (b j).val)
      ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl,hit⟩⟩
    obtain ⟨le,hits⟩ := (mem_filter.mp hb).2
    have step (j) (hj : j ∈ S) : (b j).val < k := by
      obtain ⟨d,hd,only⟩ := priv j hj
      obtain ⟨t,ht,gt⟩ := hits d hd
      by_cases e : t = j
      · subst t; exact gt.trans_le (bd _ hd j)
      · exact (gt.not_ge ((only t ht e).trans (le t))).elim
    have pick (j : Fin n) : ∃ d : Exponent n, j ∈ S →
        d ∈ D ∧ d j = (b j).val + 1 ∧ ∀ t ∈ S, t ≠ j → d t ≤ (b t).val := by
      by_cases hj : j ∈ S
      · let b' : Fin n → Fin (k+1) :=
          Function.update b j ⟨(b j).val+1,Nat.succ_lt_succ (step j hj)⟩
        have up : b ≤ b' := by
          intro t
          by_cases h : t = j
          · subst t; simp [b',Fin.le_def]
          · simp [b',h]
        have rise : (b j).val < (b' j).val := by simp [b']
        have fail : ¬ ∀ d ∈ D, ∃ t ∈ S, (b' t).val < d t := by
          intro h
          have bad := maxb b' (mem_filter.mpr ⟨mem_univ _,le.trans up,h⟩)
          exact (not_lt_of_ge bad) (sum_lt_sum (fun t _ => show (b t).val ≤ (b' t).val from up t)
            ⟨j,mem_univ _,rise⟩)
        push Not at fail
        obtain ⟨d,hd,cap⟩ := fail
        have rest (t) (ht : t ∈ S) (ne : t ≠ j) : d t ≤ (b t).val := by
          simpa [b',ne] using cap t ht
        obtain ⟨t,ht,gt⟩ := hits d hd
        have e : t = j := Classical.byContradiction fun h => gt.not_ge (rest t ht h)
        subst t
        have top : d j ≤ (b j).val + 1 := by simpa [b'] using cap j hj
        exact ⟨d,fun _ => ⟨hd,by omega,rest⟩⟩
      · exact ⟨0,fun h => (hj h).elim⟩
    choose w hw using pick
    refine ⟨w,fun j hj => ⟨(hw j hj).1,by rw [(hw j hj).2.1]; omega,?_⟩,?_⟩
    · intro t ht ne
      rw [(hw t ht).2.1]
      exact Nat.lt_succ_of_le ((hw j hj).2.2 t ht ne)
    · intro d hd
      obtain ⟨t,ht,gt⟩ := hits d hd
      exact ⟨t,ht,by rw [(hw t ht).2.1]; exact gt⟩

theorem shift_span (J : Ideal (MvPolynomial (Fin n) K)) (i : ℕ) :
    shiftIdeal J i =
      Ideal.span ((fun u => monomial u (1 : K)) '' {d | HasKoszulHomology J d i}) := by
  unfold shiftIdeal
  congr 1
  ext f
  simp only [Set.mem_ofPred,Set.mem_image]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem finite_test (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ)
    (S : Set (Fin n)) :
    Ideal.span (X '' S) ∈ associatedToQuotient (shiftIdeal ((edgeIdeal K G)^k) i) ↔
      let D := {d : Exponent n | (∀ j, d j ≤ k) ∧ HasKoszulHomology ((edgeIdeal K G)^k) d i}
      ∃ a : Fin n → Fin (k+1),
        (∀ d ∈ D, ∃ t ∈ S, (a t).val < d t) ∧
        (∀ j ∈ S, ∃ d ∈ D, ∀ t ∈ S, t ≠ j → d t ≤ (a t).val) := by
  let D := {d : Exponent n | HasKoszulHomology ((edgeIdeal K G)^k) d i}
  have bd : ∀ d ∈ D, ∀ j, d j ≤ k := fun _ h => bounded_homology G k i h
  have eq : {d : Exponent n | (∀ j, d j ≤ k) ∧ HasKoszulHomology ((edgeIdeal K G)^k) d i} = D :=
    Set.ext fun d => ⟨fun h => h.2,fun h => ⟨bd _ h,h⟩⟩
  rw [eq]
  exact (corner_iff (shift_span _ _) S).trans (thresholds S k bd)

/-- The single-step persistence problem is exactly persistence of
minimal hitting sets over the threshold boxes. -/
theorem transfer_iff (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ) :
    (associatedToQuotient (shiftIdeal ((edgeIdeal K G)^k) i) ⊆
      associatedToQuotient (shiftIdeal ((edgeIdeal K G)^(k+1)) i)) ↔
    let D := fun l => {d : Exponent n | (∀ j, d j ≤ l) ∧ HasKoszulHomology ((edgeIdeal K G)^l) d i}
    let hit := fun (l : ℕ) (S : Set (Fin n)) (a : Fin n → Fin (l+1)) =>
      (∀ d ∈ D l, ∃ t ∈ S, (a t).val < d t) ∧
      (∀ j ∈ S, ∃ d ∈ D l, ∀ t ∈ S, t ≠ j → d t ≤ (a t).val)
    ∀ S, (∃ a, hit k S a) → ∃ b, hit (k+1) S b := by
  constructor
  · intro h D hit S hs
    exact (finite_test K G i (k+1) S).mp (h ((finite_test K G i k S).mpr hs))
  · intro h P hp
    have e := coordinate_eq (shift_span _ _) hp
    rw [e] at hp ⊢
    exact (finite_test K G i (k+1) _).mpr (h _ ((finite_test K G i k _).mp hp))

/-- No homology in degree i should persist to the next power. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    (∀ d : Exponent n, (∀ j, d j ≤ k) → ¬ HasKoszulHomology ((edgeIdeal K G)^k) d i) →
    ∀ d : Exponent n, (∀ j, d j ≤ k+1) → ¬ HasKoszulHomology ((edgeIdeal K G)^(k+1)) d i

/-- Nonempty minimal hitting sets of the ordinary supports. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    let D := fun l => {d : Exponent n | (∀ j, d j ≤ l) ∧ HasKoszulHomology ((edgeIdeal K G)^l) d i}
    let hit := fun (l : ℕ) (S : Set (Fin n)) (a : Fin n → Fin (l+1)) =>
      (∀ d ∈ D l, ∃ t ∈ S, (a t).val < d t) ∧
      (∀ j ∈ S, ∃ d ∈ D l, ∀ t ∈ S, t ≠ j → d t ≤ (a t).val)
    ∀ S : Set (Fin n), S.Nonempty →
      hit k S 0 → ∃ b, hit (k+1) S b

/-- Embedded primes, which require a nonzero threshold. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    let D := fun l => {d : Exponent n | (∀ j, d j ≤ l) ∧ HasKoszulHomology ((edgeIdeal K G)^l) d i}
    let hit := fun (l : ℕ) (S : Set (Fin n)) (a : Fin n → Fin (l+1)) =>
      (∀ d ∈ D l, ∃ t ∈ S, (a t).val < d t) ∧
      (∀ j ∈ S, ∃ d ∈ D l, ∀ t ∈ S, t ≠ j → d t ≤ (a t).val)
    ∀ S : Set (Fin n), S.Nonempty →
      ¬ hit k S 0 → (∃ a, hit k S a) → ∃ b, hit (k+1) S b

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2501_07319_R1.H2 := by
  intro zero basic embedded n K _ G i k ng hi hk
  apply (transfer_iff K G i k).mpr
  intro D hit S hs
  by_cases ne : S.Nonempty
  · by_cases old : hit k S 0
    · exact basic n K G i k ng hi hk S ne old
    · exact embedded n K G i k ng hi hk S ne old hs
  · obtain ⟨a,ha,_⟩ := hs
    have vanish := zero n K G i k ng hi hk (by
      intro d bd hd
      obtain ⟨t,ht,_⟩ := ha d ⟨bd,hd⟩
      exact ne ⟨t,ht⟩)
    exact ⟨0,fun d h => (vanish d h.1 h.2).elim,fun j h => (ne ⟨j,h⟩).elim⟩

end OMA.R_arxiv_2501_07319_R1_H2_R2
