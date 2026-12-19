import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1

/-!
# Sieve all primes below a fixed power

The low-prime estimate counts a separate number of cofactor digits in each
prime-power band. Its loss is at most 6(k+1)(M+1)(2/3)^D times the prefix
length. The other hypothesis seeks candidates only for prime divisors above
the fixed-power cutoff. Choosing D absorbs the low-prime loss in the margin.
-/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R4
open Finset Function

/-- A uniform finite estimate for all primes p with p^(D+1) at most MT. -/
def H1 : Prop := ∀ k B M D T : ℕ, 2≤B → k+1<M → 0<T →
    (∀ p : ℕ, p.Prime → p∣M → p≤B) →
    ∃ S : Finset ℕ, S ⊆ range T ∧
      3^D*S.card ≤ 6*(k+1)*(M+1)*T*2^D ∧
      ∀ t<T, t∉S → ∀ p : ℕ, p.Prime → B<p → p^(D+1)≤M*T →
      ∀ i≤k, p∣M*(t+1)-1-i →
        ∃ j : ℕ, 1≤j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p%p^j)

/-- Candidates for the remaining large divisors, with a reserve of T/B
positions for the small-prime sieve. The cutoff exponent D is fixed before
the prefix length T is chosen. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2≤B ∧ k<B ∧ ∀ M : ℕ, k+1<M →
    (∀ p : ℕ, p.Prime → p∣M → p≤B) → ∀ D : ℕ,
    ∃ T : ℕ, 0<T ∧ ∃ V : Finset ℕ, V ⊆ range T ∧
      B*((k+1)*(T/B + Nat.sqrt (M*T) + 1))+T < B*V.card ∧
      ∀ t∈V, ∀ p : ℕ, p.Prime → B<p → M*T<p^(D+1) →
      ∀ i≤k, p∣M*(t+1)-1-i →
        (p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p%p^j))

theorem cancel_affine {L M C x y : ℕ} (hc : L.Coprime M) (hC : C≤M)
    (h : M*(x+1)-C ≡ M*(y+1)-C [MOD L]) : x ≡ y [MOD L] := by
  have hx : C ≤ M*(x+1) := by nlinarith [Nat.zero_le (M*x)]
  have hy : C ≤ M*(y+1) := by nlinarith [Nat.zero_le (M*y)]
  have h' := h.add_right C
  rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] at h'
  exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hc h')

theorem carry_of_high_digit (p q a : ℕ) (high : p≤2*(q/p^a%p)) :
    p^(a+1) ≤ 2*(q%p^(a+1)) := by
  rw [Nat.mod_pow_succ,pow_succ]
  calc
    p^a*p ≤ p^a*(2*(q/p^a%p)) := Nat.mul_le_mul_left _ high
    _ = 2*(p^a*(q/p^a%p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem sum_floor_large_primes (Q : ℕ) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≤Q ∧ Q<p^2) : ∑ p ∈ P, Q/p ≤ Q := by
  classical
  let A (p : ℕ) := (range (Q/p)).image fun j => p*(j+1)
  have cA (p : ℕ) (hp : p∈P) : (A p).card = Q/p := by
    have inj : Function.Injective (fun j : ℕ => p*(j+1)) := by
      intro x y h
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (hP p hp).1.pos h)
    simpa [A] using card_image_of_injective (range (Q/p)) inj
  have memA {p x : ℕ} (hx : x∈A p) : p∣x ∧ x≤Q := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' : j+1≤Q/p := mem_range.mp hj
    exact ⟨dvd_mul_right _ _, (Nat.mul_le_mul_left p hj').trans (Nat.mul_div_le _ _)⟩
  have dis : (↑P : Set ℕ).PairwiseDisjoint A := by
    intro p hp q hq hne
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    have hpos : 0 < x := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact Nat.mul_pos (hP p hp).1.pos (by omega)
    have ⟨pd,xQ⟩ := memA hx
    have ⟨qd,_⟩ := memA hy
    have prod := Nat.le_of_dvd hpos (((Nat.coprime_primes (hP p hp).1 (hP q hq).1).2 hne).mul_dvd_of_dvd_of_dvd pd qd)
    rcases le_total p q with pq|qp
    · have m := Nat.mul_le_mul_left p pq
      nlinarith [(hP p hp).2.2]
    · have m := Nat.mul_le_mul_right q qp
      nlinarith [(hP q hq).2.2]
  have sub : P.biUnion A ⊆ Icc 1 Q := by
    intro x hx
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp hx
    have xQ := (memA ha).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨Nat.mul_pos (hP p hp).1.pos (by omega),xQ⟩
  have cnt := card_le_card sub
  rw [card_biUnion dis] at cnt
  have hc : (∑ p ∈ P, (A p).card) = ∑ p ∈ P, Q/p := sum_congr rfl cA
  rw [hc] at cnt
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using cnt

theorem prime_reciprocals_band (Q : ℕ) (hQ : 0<Q) (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≤Q ∧ Q<p^2) :
    ∑ p ∈ P, (1:ℝ)/p ≤ 2 := by
  have bound := sum_floor_large_primes Q P hP
  have each (p : ℕ) (hp : p∈P) : (Q:ℝ)*(1/(p:ℝ)) ≤ 2*((Q/p : ℕ) : ℝ) := by
    obtain ⟨pr,pQ,_⟩ := hP p hp
    have one : 1≤Q/p := (Nat.le_div_iff_mul_le pr.pos).2 (by simpa)
    have pm : p≤p*(Q/p) := by simpa using Nat.mul_le_mul_left p one
    have h1 := Nat.mod_lt Q pr.pos
    have h2 := Nat.mod_add_div Q p
    have h3 : Q≤2*(p*(Q/p)) := by omega
    have pr' : 0<(p:ℝ) := by exact_mod_cast pr.pos
    rw [mul_one_div, div_le_iff₀ pr']
    have h4 : (Q:ℝ) ≤ 2*((p:ℝ)*((Q/p : ℕ):ℝ)) := by exact_mod_cast h3
    linarith only [h4]
  apply le_of_mul_le_mul_left (a := (Q:ℝ))
  · rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ P, 2*((Q/p : ℕ):ℝ) := sum_le_sum each
      _ = 2*((∑ p ∈ P,Q/p : ℕ):ℝ) := by push_cast; rw [mul_sum]
      _ ≤ _ := by have hb : ((∑ p ∈ P,Q/p : ℕ):ℝ)≤Q := by exact_mod_cast bound
                  linarith
  · exact_mod_cast hQ

theorem small_base (p d : ℕ) (hp : 3≤p) :
    ((p+1)/2 : ℕ)^d * 3^d ≤ p^d * 2^d := by
  rw [← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  omega

theorem weighted_cost (p d T M : ℕ) (hp : 3≤p) (active : p^(d+1)≤ M*T) :
    p*3^d*((T/p^(d+1)+1)*((p+1)/2)^d) ≤ (M+1)*T*2^d := by
  let L := p^(d+1)
  have blocks : L*(T/L+1)≤(M+1)*T := by
    have h := Nat.mul_div_le T L
    change L≤M*T at active
    nlinarith
  have frac := small_base p d hp
  calc
    _ = (T/L+1)*p*(((p+1)/2)^d*3^d) := by dsimp [L]; ring
    _ ≤ (T/L+1)*p*(p^d*2^d) := Nat.mul_le_mul_left _ frac
    _ = L*(T/L+1)*2^d := by dsimp [L]; rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ blocks

theorem real_cost (p d T M : ℕ) (hp : 3≤p) (active : p^(d+1)≤M*T) :
    (((T/p^(d+1)+1)*((p+1)/2)^d : ℕ) : ℝ) ≤
      ((M+1:ℕ):ℝ)*T*((2:ℝ)/3)^d*(1/(p:ℝ)) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have h : (p:ℝ)*3^d*((((T/p^(d+1)+1)*((p+1)/2)^d:ℕ):ℝ)) ≤ ((M+1:ℕ):ℝ)*T*2^d := by
    exact_mod_cast weighted_cost p d T M hp active
  rw [div_pow, mul_one_div, le_div_iff₀ pp, mul_div_assoc', le_div_iff₀ (by positivity : (0:ℝ)<3^d)]
  nlinarith only [h]

theorem geom_bound (J : ℕ) : ∑ j ∈ range J, ((2:ℝ)/3)^j ≤ 3 := by
  have eq : (∑ j ∈ range J, ((2:ℝ)/3)^j) = 3*(1-((2:ℝ)/3)^J) := by
    induction J with
    | zero => norm_num
    | succ J ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [eq]
  nlinarith [show (0:ℝ)≤(2/3:ℝ)^J by positivity]

set_option maxHeartbeats 4800000 in
theorem small_prime_estimate : H1 := by
  classical
  -- A cofactor fails all d tests exactly when its low digits stay in the lower half.
  let Low (p h d z : ℕ) : Prop := ∀ a < d, z / p^a % p < h

  have low_succ (p h d z : ℕ) :
      Low p h (d+1) z ↔ z%p<h ∧ Low p h d (z/p) := by
    constructor
    · intro hz
      refine ⟨by simpa using hz 0 (by omega), ?_⟩
      intro a ha
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hz (a+1) (by omega)
    · rintro ⟨h0,hr⟩ a ha
      cases a with
      | zero => simpa using h0
      | succ a =>
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hr a (by omega)

  -- Separate the units digit and use induction to count the allowed words.
  let digitSplit (p h d : ℕ) (hp : 0<p) (hh : h≤p) :
      {z : Fin (p^(d+1)) // Low p h (d+1) z.val} ≃
        Fin h × {q : Fin (p^d) // Low p h d q.val} := {
    toFun z := by
      have hd := (low_succ _ _ _ _).1 z.2
      refine ⟨⟨z.1.val%p,hd.1⟩, ⟨z.1.val/p, ?_⟩, hd.2⟩
      apply (Nat.div_lt_iff_lt_mul hp).2
      simpa only [pow_succ] using z.1.isLt
    invFun w := by
      let q := w.2.1.val
      let b := w.1.val
      have hb : b<p := lt_of_lt_of_le w.1.isLt hh
      have hdiv : (b+p*q)/p=q := by rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb]; simp
      have hmod : (b+p*q)%p=b := by simp [Nat.mod_eq_of_lt hb]
      refine ⟨⟨b+p*q, ?_⟩, (low_succ _ _ _ _).2 ?_⟩
      · have hq : q+1 ≤ p^d := w.2.1.isLt
        have hm := Nat.mul_le_mul_left p hq
        rw [pow_succ']
        rw [Nat.mul_add] at hm
        omega
      · rw [hdiv,hmod]
        exact ⟨w.1.isLt,w.2.2⟩
    left_inv z := by
      apply Subtype.ext
      apply Fin.ext
      exact Nat.mod_add_div _ _
    right_inv w := by
      rcases w with ⟨⟨b,hb⟩,⟨⟨q,hq⟩,hl⟩⟩
      have hb' := lt_of_lt_of_le hb hh
      apply Prod.ext
      · apply Fin.ext
        change (b+p*q)%p=b
        simp [Nat.mod_eq_of_lt hb']
      · apply Subtype.ext
        apply Fin.ext
        change (b+p*q)/p=q
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb']
        simp
  }

  have low_count (p h d : ℕ) (hp : 0<p) (hh : h≤p) :
      Nat.card {z : Fin (p^d) // Low p h d z.val} = h^d := by
    induction d with
    | zero =>
      classical
      simp [Low, Nat.card_eq_fintype_card]
    | succ d ih =>
      rw [Nat.card_congr (digitSplit p h d hp hh), Nat.card_prod, Nat.card_fin, ih, pow_succ']

  have low_mod (p h d z : ℕ) :
      Low p h d (z%p^d) ↔ Low p h d z := by
    induction d generalizing z with
    | zero => simp [Low]
    | succ d ih =>
      rw [low_succ, low_succ p h d z]
      have hm : (z%p^(d+1))%p = z%p := Nat.mod_mod_of_dvd z (dvd_pow_self _ (by omega))
      have hd : (z%p^(d+1))/p = (z/p)%p^d := by
        rw [pow_succ']; exact Nat.mod_mul_right_div_self _ _ _
      rw [hm,hd,ih]

  -- A divisible shifted term has one prescribed units digit in the larger period.
  let BadResidue (p h d : ℕ) :=
    {z : Fin (p^(d+1)) // p ∣ z.val ∧ Low p h d (z.val/p)}

  let badResEquiv (p h d : ℕ) (hp : 0<p) :
      BadResidue p h d ≃ {q : Fin (p^d) // Low p h d q.val} := {
    toFun z := ⟨⟨z.1.val / p, (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [pow_succ] using z.1.isLt)⟩, z.2.2⟩
    invFun q := by
      refine ⟨⟨p*q.1.val, ?_⟩, dvd_mul_right _ _, ?_⟩
      · rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left q.1.isLt hp
      · simpa only [Nat.mul_div_cancel_left _ hp] using q.2
    left_inv z := by
      apply Subtype.ext
      apply Fin.ext
      exact Nat.mul_div_cancel' z.2.1
    right_inv q := by
      apply Subtype.ext
      apply Fin.ext
      exact Nat.mul_div_cancel_left _ hp
  }

  have bad_residue_count (p h d : ℕ) (hp : 0<p) (hh : h≤p) :
      Nat.card (BadResidue p h d) = h^d := by
    rw [Nat.card_congr (badResEquiv p h d hp), low_count p h d hp hh]

  have bad_mod_iff (p h d z : ℕ) :
      (p ∣ z%p^(d+1) ∧ Low p h d ((z%p^(d+1))/p)) ↔
      (p ∣ z ∧ Low p h d (z/p)) := by
    have hm : (z%p^(d+1))%p=z%p := Nat.mod_mod_of_dvd z (dvd_pow_self _ (by omega))
    have hd : (z%p^(d+1))/p=(z/p)%p^d := by
      rw [pow_succ']; exact Nat.mod_mul_right_div_self _ _ _
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm, hd, low_mod]

  let badSet (T M C p h d : ℕ) : Finset ℕ := by
    classical exact (range T).filter (fun t => p ∣ M*(t+1)-C ∧ Low p h d ((M*(t+1)-C)/p))

  have mem_badSet {T M C p h d t : ℕ} :
      t ∈ badSet T M C p h d ↔ t < T ∧ p ∣ M*(t+1)-C ∧ Low p h d ((M*(t+1)-C)/p) := by
    classical
    simp [badSet]

  -- The period block and the affine residue determine the position uniquely.
  have prefix_bound (T M C p h d : ℕ) (hp : 0<p) (hh : h≤p) (hC : C≤M) (hc : p.Coprime M) :
      (badSet T M C p h d).card ≤ (T/p^(d+1)+1)*h^d := by
    classical
    let L := p^(d+1)
    have hL : 0<L := pow_pos hp _
    let f (z : ↥(badSet T M C p h d)) : Fin (T/L+1) × BadResidue p h d := by
      have hz := mem_badSet.mp z.2
      refine ⟨⟨z.1/L, Nat.lt_succ_of_le (Nat.div_le_div_right hz.1.le)⟩,
        ⟨(M*(z.1+1)-C)%L, Nat.mod_lt _ hL⟩, ?_⟩
      exact (bad_mod_iff p h d _).2 hz.2
    have fi : Function.Injective f := by
      intro a b eq
      have q : a.1/L=b.1/L := congrArg (fun z => z.1.val) eq
      have rem := congrArg (fun z : Fin (T/L+1) × BadResidue p h d => z.2.1.val) eq
      change (M*(a.1+1)-C)%L=(M*(b.1+1)-C)%L at rem
      have hmod := cancel_affine (hc.pow_left _) hC rem
      change a.1%L=b.1%L at hmod
      apply Subtype.ext
      calc
        a.1 = a.1%L + L*(a.1/L) := (Nat.mod_add_div _ _).symm
        _ = b.1%L + L*(b.1/L) := by rw [q,hmod]
        _ = b.1 := Nat.mod_add_div _ _
    have : Finite (BadResidue p h d) := inferInstanceAs (Finite {z : Fin (p^(d+1)) // _})
    have hh' := Nat.card_le_card_of_injective f fi
    rw [Nat.card_prod, Nat.card_fin, bad_residue_count p h d hp hh] at hh'
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hh'

  have low_of_no_carry (p q d : ℕ) (h : ¬ ∃ j : ℕ, 1≤j ∧ p^j≤2*(q%p^j)) :
      Low p ((p+1)/2) d q := by
    intro a ha
    by_contra! h₀
    exact h ⟨a+1, by omega, carry_of_high_digit p q a (by omega)⟩

  -- For a given depth, take the union over all shifts and primes in the band.
  let exception (T M k d : ℕ) (P : Finset ℕ) : Finset ℕ := by
    classical
    exact P.biUnion fun p => (range (k+1)).biUnion fun i =>
      badSet T M (i+1) p ((p+1)/2) d

  have exceptions_subset (T M k d : ℕ) (P : Finset ℕ) :
      exception T M k d P ⊆ range T := by
    classical
    intro t ht
    simp only [exception, mem_biUnion,mem_range] at ht ⊢
    obtain ⟨p,_,i,_,ht⟩ := ht
    exact (mem_badSet.mp ht).1

  have carries_outside (T M k d : ℕ) (P : Finset ℕ) {t : ℕ} (ht : t<T)
      (hout : t ∉ exception T M k d P) {p i : ℕ} (hp : p∈P) (hi : i≤k)
      (hdvd : p∣ M*(t+1)-1-i) :
      ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
    classical
    by_contra h
    have hn := low_of_no_carry p ((M*(t+1)-1-i)/p) d h
    have eq : M*(t+1)-(i+1)=M*(t+1)-1-i := by omega
    apply hout
    simp only [exception,mem_biUnion]
    refine ⟨p,hp,i,mem_range.mpr (by omega),mem_badSet.mpr ⟨ht,?_,?_⟩⟩
    · rwa [eq]
    · rwa [eq]

  have exceptions_card (T M k d : ℕ) (P : Finset ℕ) (hM : k+1<M)
      (hP : ∀ p∈P, 0<p ∧ p.Coprime M) :
      (exception T M k d P).card ≤ (k+1)*∑ p ∈ P, (T/p^(d+1)+1)*((p+1)/2)^d := by
    classical
    rw [mul_sum]
    unfold exception
    refine (card_biUnion_le (s := P) (t := fun p => (range (k+1)).biUnion fun i => badSet T M (i+1) p ((p+1)/2) d)).trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hpos,hcop⟩ := hP p hp
    refine (card_biUnion_le (s := range (k+1)) (t := fun i => badSet T M (i+1) p ((p+1)/2) d)).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (k+1), (T/p^(d+1)+1)*((p+1)/2)^d :=
        sum_le_sum fun i hi => prefix_bound T M (i+1) p ((p+1)/2) d hpos (by omega)
          (by have := mem_range.mp hi; omega) hcop
      _ = _ := by simp

  -- Choose the largest complete prime-power period allowed by MT for each prime.
  let layer (B X d : ℕ) : Finset ℕ :=
    (range (X+1)).filter fun p => p.Prime ∧ B<p ∧ p^(d+1)≤X ∧ X<p^(d+2)

  have mem_layer {p B X d : ℕ} : p∈layer B X d ↔
      p≤X ∧ p.Prime ∧ B<p ∧ p^(d+1)≤X ∧ X<p^(d+2) := by
    simp [layer]

  have layer_mass (B X d : ℕ) : ∑ p ∈ layer B X d, (1:ℝ)/p ≤ 2 := by
    let P := layer B X d
    by_cases ne : P.Nonempty
    · let Q := P.max' ne
      have hQ := mem_layer.mp (P.max'_mem ne)
      apply prime_reciprocals_band Q hQ.2.1.pos P
      intro p hp
      obtain ⟨_,pp,_,_,upper⟩ := mem_layer.mp hp
      refine ⟨pp,P.le_max' p hp,?_⟩
      by_contra! sq
      have lower : Q^(d+1) ≤ X := hQ.2.2.2.1
      have bigger : p^(d+2) ≤ Q^(d+1) := calc
        _ ≤ p^(2*(d+1)) := Nat.pow_le_pow_right pp.pos (by omega)
        _ = (p^2)^(d+1) := pow_mul _ _ _
        _ ≤ _ := Nat.pow_le_pow_left sq _
      omega
    · change ∑ p ∈ P,(1:ℝ)/p ≤ 2
      simp [not_nonempty_iff_eq_empty.mp ne]

  have layer_cost (B k M T d : ℕ) (hB : 2≤B) (hM : k+1<M)
      (smooth : ∀ p : ℕ, p.Prime → p∣M → p≤B) :
      ((exception T M k d (layer B (M*T) d)).card : ℝ) ≤
        2*(k+1:ℕ)*(M+1:ℕ)*T*((2:ℝ)/3)^d := by
    let P := layer B (M*T) d
    have hP (p : ℕ) (hp : p∈P) : 0<p ∧ p.Coprime M := by
      obtain ⟨_,pr,gt,_,_⟩ := mem_layer.mp hp
      exact ⟨pr.pos, pr.coprime_iff_not_dvd.mpr (fun dvd => (Nat.not_le_of_gt gt) (smooth p pr dvd))⟩
    have hn := exceptions_card T M k d P hM hP
    have hr : ((exception T M k d P).card : ℝ) ≤
        (k+1:ℕ)*∑ p ∈ P, (((T/p^(d+1)+1)*((p+1)/2)^d : ℕ):ℝ) := by exact_mod_cast hn
    let F : ℝ := (M+1:ℕ)*T*((2:ℝ)/3)^d
    have hF : 0≤F := by dsimp [F]; positivity
    have each (p : ℕ) (hp : p∈P) : (((T/p^(d+1)+1)*((p+1)/2)^d : ℕ):ℝ) ≤ F*(1/(p:ℝ)) := by
      obtain ⟨_,_,gt,powle,_⟩ := mem_layer.mp hp
      exact real_cost p d T M (by omega) powle
    calc
      _ ≤ _ := hr
      _ ≤ (k+1:ℕ)*(∑ p ∈ P,F*(1/(p:ℝ))) := mul_le_mul_of_nonneg_left (sum_le_sum each) (by positivity)
      _ = (k+1:ℕ)*(F*∑ p ∈ P,1/(p:ℝ)) := by congr 1; rw [mul_sum]
      _ ≤ (k+1:ℕ)*(F*2) := by gcongr; exact layer_mass _ _ _
      _ = _ := by dsimp [F]; push_cast; ring

  -- Summing the band bounds gives a geometric tail uniformly in the prefix length.
  let smallExceptions (B k M T D : ℕ) : Finset ℕ :=
    (range (M*T+1)).biUnion fun j => exception T M k (D+j) (layer B (M*T) (D+j))

  have small_subset (B k M T D : ℕ) : smallExceptions B k M T D ⊆ range T := by
    intro t ht
    obtain ⟨j,_,h⟩ := mem_biUnion.mp ht
    exact exceptions_subset _ _ _ _ _ h

  have small_carries (B k M T D : ℕ) (hT : 0<T) (hM : k+1<M) {t : ℕ} (ht : t<T)
      (hout : t∉smallExceptions B k M T D) {p i : ℕ} (pp : p.Prime) (gt : B<p)
      (active : p^(D+1)≤M*T) (hi : i≤k) (dvd : p∣M*(t+1)-1-i) :
      ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
    let X := M*T
    have hx : 0<X := Nat.mul_pos (by omega) hT
    let l := Nat.log p X
    have hl : D+1≤l := (Nat.le_log_iff_pow_le pp.one_lt hx.ne').2 active
    let idx := l-(D+1)
    have e : D+idx+1=l := by dsimp [idx]; omega
    have il : idx<X+1 := by
      have ll : l≤X := Nat.log_le_self _ _
      dsimp [idx]; omega
    have pl : p≤X := (Nat.le_pow (by omega : 0<D+1)).trans active
    have pin : p∈layer B X (D+idx) := by
      apply mem_layer.mpr
      refine ⟨pl,pp,gt,?_,?_⟩
      · rw [e]; exact Nat.pow_log_le_self _ hx.ne'
      · rw [show D+idx+2=l+1 by omega]
        exact Nat.lt_pow_succ_log_self pp.one_lt X
    have hnot : t ∉ exception T M k (D+idx) (layer B X (D+idx)) := by
      intro bad
      exact hout (mem_biUnion.mpr ⟨idx,mem_range.mpr il,bad⟩)
    exact carries_outside _ _ _ _ _ ht hnot pin hi dvd

  have small_cost (B k M T D : ℕ) (hB : 2≤B) (hM : k+1<M)
      (smooth : ∀ p : ℕ, p.Prime → p∣M → p≤B) :
      3^D*(smallExceptions B k M T D).card ≤ 6*(k+1)*(M+1)*T*2^D := by
    let J := M*T+1
    let rate : ℝ := 2/3
    let K : ℝ := 2*(k+1:ℕ)*(M+1:ℕ)*T
    have hK : 0≤K := by dsimp [K]; positivity
    have hr : 0≤rate^D := by dsimp [rate]; positivity
    have card := card_biUnion_le (s := range J)
      (t := fun j => exception T M k (D+j) (layer B (M*T) (D+j)))
    have bound : ((smallExceptions B k M T D).card : ℝ) ≤ K*rate^D*3 := by
      calc
        _ ≤ ∑ j ∈ range J, ((exception T M k (D+j) (layer B (M*T) (D+j))).card:ℝ) := by
          exact_mod_cast card
        _ ≤ ∑ j ∈ range J, K*rate^(D+j) := sum_le_sum fun j _ => layer_cost B k M T (D+j) hB hM smooth
        _ = (K*rate^D)*(∑ j ∈ range J,rate^j) := by rw [mul_sum]; simp only [pow_add,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (geom_bound J) (mul_nonneg hK hr)
    have scaled := mul_le_mul_of_nonneg_right bound (show 0≤(3:ℝ)^D by positivity)
    dsimp only [K,rate] at scaled
    rw [div_pow] at scaled
    have h3p : (3:ℝ)^D ≠ 0 := by positivity
    field_simp [h3p] at scaled
    have ss : (3:ℝ)^D*((smallExceptions B k M T D).card:ℝ) ≤
        6*((k+1:ℕ):ℝ)*((M+1:ℕ):ℝ)*T*(2:ℝ)^D := by nlinarith only [scaled]
    exact_mod_cast ss

  intro k B M D T hB hM hT hsmooth
  refine ⟨smallExceptions B k M T D, small_subset _ _ _ _ _, small_cost _ _ _ _ _ hB hM hsmooth, ?_⟩
  intro t ht hout p pp pB active i ik hdvd
  exact small_carries B k M T D hT hM ht hout pp pB active ik hdvd

theorem absorb (A : ℕ) : ∃ D : ℕ, A*2^D ≤ 3^D := by
  have rate (d : ℕ) : (d+2)*2^d ≤ 2*3^d := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [pow_succ,pow_succ]
      have h := Nat.mul_le_mul_right (2^d) (show (d+1+2)*2 ≤ 3*(d+2) by omega)
      nlinarith only [ih,h]
  have lower := Nat.mul_le_mul_right (2^(2*A)) (show 2*A≤2*A+2 by omega)
  have combined := lower.trans (rate (2*A))
  rw [Nat.mul_assoc] at combined
  exact ⟨2*A, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro low high k
  obtain ⟨B,hB,hk,hbig⟩ := high k
  refine ⟨B,hB,hk,?_⟩
  intro M hM smooth
  obtain ⟨D,hD⟩ := absorb (6*B*(k+1)*(M+1))
  obtain ⟨T,hT,V,hV,gap,pass⟩ := hbig M hM smooth D
  obtain ⟨S,_,budget,small⟩ := low k B M D T hB hM hT smooth
  have pay : B*S.card ≤ T := by
    have scaled : 3^D*(B*S.card) ≤ 3^D*T := calc
      _ = B*(3^D*S.card) := by ring
      _ ≤ B*(6*(k+1)*(M+1)*T*2^D) := Nat.mul_le_mul_left _ budget
      _ = (6*B*(k+1)*(M+1)*2^D)*T := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hD
    exact le_of_mul_le_mul_left scaled (by positivity : 0<(3:ℕ)^D)
  let G := V \ S
  have sub : G ⊆ range T := sdiff_subset.trans hV
  have keep : (k+1)*(T/B + Nat.sqrt (M*T) + 1) < G.card := by
    have hv : V.card ≤ G.card+S.card := card_le_card_sdiff_add_card
    have weighted := Nat.mul_le_mul_left B hv
    rw [Nat.mul_add] at weighted
    by_contra! few
    have contra := Nat.mul_le_mul_left B few
    omega
  refine ⟨T,range T \ G,sdiff_subset,?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card sub
    rw [card_range] at eq
    omega
  · intro t ht he p pp pB i ik dvd
    have good : t∈G := by
      by_contra ng
      exact he (mem_sdiff.mpr ⟨mem_range.mpr ht,ng⟩)
    have g := mem_sdiff.mp good
    have carry : p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
      by_cases act : p^(D+1)≤M*T
      · exact Or.inr (small t ht g.2 p pp pB act i ik dvd)
      · exact pass t g.1 p pp pB (by omega) i ik dvd
    rcases carry with smallp|⟨j,hj,hcarry⟩
    · exact Or.inl smallp
    · refine Or.inr ⟨j,hj,?_⟩
      rw [pow_succ']
      nlinarith only [Nat.mul_le_mul_left p hcarry]

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R4
