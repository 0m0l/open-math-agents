import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R2.H1.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R2.H1
-- Credit: @SeokhunEom

/-!
Count states in two height ranges. Neither estimate requires an exceptional
curve or a power saving. Lower the level to gain a power, group the high
chains into dyadic boxes and propagate the count backwards through divisor
lists. This even gives the conclusion with the constant polynomial one.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2_H1_R1

open Finset Filter
open scoped Classical

/-- Near the cubic lower edge, six transitions have fewer than N distinct
states at index four, uniformly in the level. -/
def H1 : Prop :=
  ∃ e T : ℕ, 0 < e ∧ ∀ N ≥ T, ∀ S : Finset ℕ,
    (∀ x ∈ S, ∃ a q : ℕ → ℕ,
      (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i) ∧
      (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      (a 0 * q 0^2)^e ≤ N^(3*e+1) ∧ a 4 * q 4^2 = x) →
    S.card < N

/-- Above any fixed exponent greater than three, take one multiplicative
box of ratio two per prime coordinate. Fewer than N different terminal
states occur in a single choice of boxes. The small allowance above
quintic height permits lowering the level. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e → ∃ L d T : ℕ, 6 ≤ L ∧ 0 < d ∧ ∀ N ≥ T,
    ∀ u v : ℕ → ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, ∃ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i) ∧
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧
      N^(3*e+1) < (a 0 * q 0^2)^e ∧ a L * q L^2 = x ∧
      (∀ i ≤ L, (a i * q i^2)^d ≤ N^(5*d+1) ∧
        u i ≤ a i ∧ a i < 2*u i ∧ v i ≤ q i ∧ q i < 2*v i)) →
    S.card < N

variable {N L e d T k j m i : ℕ} {a q c r : ℕ → ℕ}

namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting


lemma divisors (k h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ v : ℕ,v≤ N^k → v.divisors.card^h≤ N := by
  obtain ⟨C,_,d⟩ := FactorCounting.exists_card_divisors_pow_le (k:=h*(k+1)) (by
    exact Nat.mul_pos p (Nat.succ_pos _))
  filter_upwards [eventually_ge_atTop C] with N e
  intro v w
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
  rw [←pow_mul,pow_succ' N]
  exact (d _).trans (Nat.mul_le_mul e w)


/-- Lower the level just enough to extract a saving from a strict bound. -/
lemma level (p : 0 < d) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, T ≤ m ∧ m ≤ N ∧
      (∀ X : ℕ, X ≤ N^5 → X^d ≤ m^(5*d+1)) ∧
      (∀ t : ℕ, t < m → t^(5*d+1) ≤ N^(5*d)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (T^(5*d+1))] with N h w
  have f : ∃ m : ℕ, N^(5*d) < m^(5*d+1) :=
    ⟨N,Nat.pow_lt_pow_right h (by omega)⟩
  let m := Nat.find f
  have z : N^(5*d) < m^(5*d+1) := Nat.find_spec f
  have g : T < m := by
    apply lt_of_not_ge
    intro i
    exact z.not_ge ((Nat.pow_le_pow_left i _).trans
      (w.trans (Nat.le_self_pow (by positivity) _)))
  refine ⟨m,g.le,Nat.find_min' f (Nat.pow_lt_pow_right h (by omega)),?_,
    fun t lt => le_of_not_gt (Nat.find_min f lt)⟩
  intro x hx
  apply (Nat.pow_le_pow_left hx d).trans
  rw [←pow_mul]
  exact z.le

lemma bin {x : ℕ} (p : 0 < x) (g : x ≤ N^5) :
    2^Nat.log 2 x ∈ (2^Nat.log 2 (N^5)).divisors ∧
    2^Nat.log 2 x ≤ x ∧ x < 2*2^Nat.log 2 x := by
  refine ⟨Nat.mem_divisors.mpr ⟨pow_dvd_pow _ (Nat.log_monotone g),by positivity⟩,
    Nat.pow_log_le_self _ p.ne',?_⟩
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x

lemma small_boxes (L k : ℕ) (p : 0 < k) :
    ∀ᶠ N : ℕ in atTop,
      let V := (2^Nat.log 2 (N^5)).divisors
      let P := Fintype.piFinset (fun _ : Fin (L+1) => V ×ˢ V)
      (P.card+1)^k ≤ N := by
  filter_upwards [divisors 5 (2*((L+1)*(2*k))) (by positivity),
    eventually_ge_atTop (2^(2*k)),eventually_ge_atTop 1] with N b h g
  let V := (2^Nat.log 2 (N^5)).divisors
  have z := b _ (Nat.pow_log_le_self 2 (by positivity : N^5 ≠ 0))
  dsimp only
  rw [Fintype.card_piFinset]
  simp only [Finset.card_product,prod_const,card_univ,Fintype.card_fin,←sq]
  change ((V.card^2)^(L+1)+1)^k ≤ N
  let v := (V.card^2)^(L+1)
  have l : v^(2*k) ≤ N := by
    unfold v
    rw [←pow_mul,←pow_mul]
    exact z
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm k]
  apply (Nat.pow_le_pow_left (show v+1 ≤ 2*max v 1 by omega) _).trans
  rw [mul_pow,sq N]
  apply Nat.mul_le_mul h
  rcases le_total 1 v with a|a
  · rwa [max_eq_left a]
  · rw [max_eq_right a,one_pow]
    exact g

lemma product_bound {u v : ℕ} (s : u^(d+1) ≤ N^d) (z : v^(2*(d+1)) ≤ N) :
    (u*v)^(2*d+1+1) ≤ N^(2*d+1) := by
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  have k : u^(2*(d+1)) ≤ N^(2*d) := by
    rw [mul_comm 2 (d+1),mul_comm 2 d,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left s _
  rw [pow_succ N]
  exact Nat.mul_le_mul k z

lemma gather {α β : Type} [DecidableEq α] {U : Finset α} {V : Finset β} (f : β → Finset α)
    (m : U ⊆ V.biUnion f)
    (b : ∀ y ∈ V, (V.card*(f y).card)^(2*d+1+1) ≤ N^(2*d+1)) :
    U.card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases V.eq_empty_or_nonempty with e|l
  · simp [e] at m
    simp [m]
  obtain ⟨w,u,h⟩ := exists_mem_eq_sup V l (fun z => (f z).card)
  have r : U.card ≤ V.card*(f w).card := by
    apply (card_le_card m).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ V, (f w).card := by
        apply sum_le_sum
        intro z t
        exact (le_sup (f:=fun z => (f z).card) t).trans h.le
      _ = _ := by simp
  exact (Nat.pow_le_pow_left r _).trans (b w u)


lemma propagate (p : ∀ i ≤ L, (a i).Prime ∧ (q i).Prime)
    (w : ∀ i ≤ L, (r i).Prime)
    (s : ∀ i < L, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
    (t : ∀ i < L, c (i+1)*r (i+1)^2+1 = (c i+1)*(r i^2+r i+1))
    (h : i ≤ j) (b : j ≤ L) (f : c i*r i^2=a i*q i^2) :
    c j*r j^2=a j*q j^2 := by
  induction j,h using Nat.le_induction with
  | base => exact f
  | succ j _ ih =>
    obtain ⟨x,y⟩ := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2.unique_pair
      (p j (by omega)).2 (p j (by omega)).1 (w j (by omega)) (ih (by omega))
    apply Nat.add_right_cancel (m:=1)
    rw [s _ b,t _ b,x,y]


lemma endpoints (low : H1) (high : H2) :
    ∃ L k : ℕ, 6 ≤ L ∧ 0 < k ∧ ∀ᶠ N : ℕ in atTop, ∀ U : Finset ℕ,
    (∀ x ∈ U, ∃ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i*q i^2 ≤ N^5) ∧
      (∀ i < L, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧ a L*q L^2 = x) →
    U.card^(k+1) ≤ N^k := by
  obtain ⟨e,T,pe,u⟩ := low
  obtain ⟨L,d,R,g,p,v⟩ := high e pe
  refine ⟨L,2*(5*d)+1,g,by omega,?_⟩
  filter_upwards [level p (max T R),small_boxes L (2*(5*d+1)) (by omega)]
    with N z boxes
  obtain ⟨m,t,b,size,small⟩ := z
  intro U H
  choose! A Q h j y using H
  have rows (x : ℕ) (a : x ∈ U) (i : ℕ) (hi : i ≤ L) := h x a i hi
  have valid (x : ℕ) (a : x ∈ U) (i : ℕ) (hi : i ≤ L) :
      (A x i).Prime ∧ (Q x i).Prime ∧ A x i ≠ Q x i ∧
      A x i % 12 = 1 ∧ Q x i % 3 = 2 ∧ m < A x i ∧ m < Q x i := by
    obtain ⟨p₁,p₂,t₁,t₂,t₃,t₄,t₅,_⟩ := rows x a i hi
    exact ⟨p₁,p₂,t₁,t₂,t₃,b.trans_lt t₄,b.trans_lt t₅⟩
  let B := U.filter fun x => (A x 0 * Q x 0^2)^e ≤ m^(3*e+1)
  have base : B.card < m := by
    let w (x : ℕ) := A x 4 * Q x 4^2
    have inj : Set.InjOn w ↑B := by
      intro x ax r ar eq
      have a := (mem_filter.mp ax).1
      have c := (mem_filter.mp ar).1
      rw [←y x a,←y r c]
      exact propagate (fun i hi => ⟨(rows r c i hi).1,(rows r c i hi).2.1⟩)
        (fun i hi => (rows x a i hi).2.1) (j r c) (j x a) (by omega : 4 ≤ L) le_rfl eq
    rw [←card_image_iff.mpr inj]
    apply u m ((le_max_left ..).trans t)
    intro z hz
    obtain ⟨x,a,rfl⟩ := mem_image.mp hz
    obtain ⟨f,l⟩ := mem_filter.mp a
    exact ⟨A x,Q x,fun i h' => valid _ f _ (h'.trans g),
      fun i h' => j _ f _ (h'.trans_le g),l,rfl⟩
  let V := (2^Nat.log 2 (N^5)).divisors
  let W := Fintype.piFinset (fun _ : Fin (L+1) => V ×ˢ V)
  let I := insert none (W.image some)
  let atIndex (w : Fin (L+1) → ℕ × ℕ) (i : ℕ) :=
    if h : i ≤ L then w ⟨i,Nat.lt_succ_of_le h⟩ else (0,0)
  let G (w : Fin (L+1) → ℕ × ℕ) := U.filter fun x =>
    m^(3*e+1) < (A x 0 * Q x 0^2)^e ∧
    ∀ i ≤ L, (atIndex w i).1 ≤ A x i ∧ A x i < 2*(atIndex w i).1 ∧
      (atIndex w i).2 ≤ Q x i ∧ Q x i < 2*(atIndex w i).2
  let f (o : Option (Fin (L+1) → ℕ × ℕ)) := o.elim B G
  have few : I.card^(2*(5*d+1)) ≤ N := by
    have r : I.card ≤ W.card+1 :=
      (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    exact (Nat.pow_le_pow_left r _).trans boxes
  have covered : U ⊆ I.biUnion f := by
    intro x hx
    by_cases l : (A x 0 * Q x 0^2)^e ≤ m^(3*e+1)
    · exact mem_biUnion.mpr ⟨none,mem_insert_self ..,mem_filter.mpr ⟨hx,l⟩⟩
    let w (i : Fin (L+1)) := (2^Nat.log 2 (A x i),2^Nat.log 2 (Q x i))
    have s (i : ℕ) (hi : i ≤ L) := by
      obtain ⟨o,r,_,_,_,_,_,sz⟩ := rows x hx i hi
      have b₁ : A x i ≤ N^5 := (Nat.le_mul_of_pos_right _ (pow_pos r.pos 2)).trans sz
      have b₂ : Q x i ≤ N^5 := (Nat.le_self_pow (by decide : 2≠0) _).trans
        ((Nat.le_mul_of_pos_left _ o.pos).trans sz)
      exact And.intro (bin o.pos b₁) (bin r.pos b₂)
    have w' : w ∈ W := by
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_product.mpr ⟨(s _ (Nat.le_of_lt_succ i.isLt)).1.1,(s _ (Nat.le_of_lt_succ i.isLt)).2.1⟩
    refine mem_biUnion.mpr ⟨some w,mem_insert_of_mem (mem_image.mpr ⟨_,w',rfl⟩),?_⟩
    change x ∈ G w
    refine mem_filter.mpr ⟨hx,lt_of_not_ge l,?_⟩
    intro i hi
    simp only [atIndex,dif_pos hi,w]
    exact ⟨(s i hi).1.2.1,(s i hi).1.2.2,(s i hi).2.2⟩
  refine gather f covered ?_
  intro o _
  rw [mul_comm]
  apply product_bound _ few
  apply small
  cases o with
  | none => exact base
  | some w =>
    change (G w).card < m
    apply v m ((le_max_right ..).trans t)
      (fun i => (atIndex w i).1) (fun i => (atIndex w i).2)
    intro x a
    obtain ⟨hx,bx,cx⟩ := mem_filter.mp a
    refine ⟨A x,Q x,valid x hx,j _ hx,bx,y _ hx,?_⟩
    intro i hi
    exact ⟨size _ (rows x hx i hi).2.2.2.2.2.2.2,cx i hi⟩


lemma backward (C : ℕ → ℕ → Finset (ℕ × ℕ))
    (step : ∀ N i, i < L → ∀ z ∈ C N i, ∃ y ∈ C N (i+1),
      y.2*y.1^2+1 = (z.2+1)*(z.1^2+z.1+1))
    (cap : ∀ N i, i ≤ L → ∀ y ∈ C N i, y.2*y.1^2 ≤ N^5)
    (h : j ≤ L)
    (p : ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop, (C N j).card^(k+1) ≤ N^k) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop, (C N 0).card^(k+1) ≤ N^k := by
  induction j with
  | zero => exact p
  | succ j ih =>
    obtain ⟨k,g,b⟩ := p
    apply ih (by omega)
    refine ⟨2*k+1,by omega,?_⟩
    filter_upwards [b,divisors 6 (2*(k+1)) (by positivity),eventually_ge_atTop 2]
      with N a v l
    let val (y : ℕ × ℕ) := y.2*y.1^2+1
    let pred (y : ℕ × ℕ) := (val y).divisors.image fun d =>
      (Nat.sqrt (val y/d-1),d-1)
    have covered : C N j ⊆ (C N (j+1)).biUnion pred := by
      intro z hz
      obtain ⟨y,u,e⟩ := step N j h z hz
      refine mem_biUnion.mpr ⟨_,u,mem_image.mpr ⟨z.2+1,
        Nat.mem_divisors.mpr ⟨⟨_,e⟩,by unfold val; omega⟩,?_⟩⟩
      unfold val
      rw [e,Nat.mul_div_cancel_left _ (Nat.succ_pos z.2),Nat.add_sub_cancel,
        Nat.add_sub_cancel,Nat.sqrt_add_eq' _ (show z.1 ≤ z.1+z.1 by omega)]
    refine gather pred covered ?_
    intro y hy
    apply product_bound a
    have sz : val y ≤ N^6 := (cap N (j+1) h y hy).trans_lt
      (Nat.pow_lt_pow_right l (by decide : 5<6))
    exact (Nat.pow_le_pow_left card_image_le _).trans (v _ sz)


theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2.H1 := by
  intro low high
  obtain ⟨L,k,g,p,u⟩ := endpoints low high
  let C (N i : ℕ) := ((Iic (N^5)) ×ˢ (Iic (N^5))).filter fun z =>
    ∃ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i*q i^2 ≤ N^5) ∧
      (∀ i < L, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) ∧ (q i,a i) = z
  have member {N i : ℕ} (h : i ≤ L) {a q : ℕ → ℕ}
      (w : ∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i*q i^2 ≤ N^5)
      (s : ∀ i < L, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) :
      (q i,a i) ∈ C N i := by
    obtain ⟨v,b,_,_,_,_,_,sz⟩ := w i h
    have b₁ : a i ≤ N^5 := (Nat.le_mul_of_pos_right _ (pow_pos b.pos 2)).trans sz
    have b₂ : q i ≤ N^5 := (Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ v.pos).trans sz)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Iic.mpr b₂,mem_Iic.mpr b₁⟩,a,q,w,s,rfl⟩
  have step : ∀ N i, i < L → ∀ z ∈ C N i, ∃ y ∈ C N (i+1),
      y.2*y.1^2+1 = (z.2+1)*(z.1^2+z.1+1) := by
    intro N i h z hz
    obtain ⟨a,q,w,s,rfl⟩ := (mem_filter.mp hz).2
    exact ⟨_,member h w s,s i h⟩
  have cap : ∀ N i, i ≤ L → ∀ y ∈ C N i, y.2*y.1^2 ≤ N^5 := by
    intro N i h y hy
    obtain ⟨a,q,w,s,rfl⟩ := (mem_filter.mp hy).2
    exact (w i h).2.2.2.2.2.2.2
  have last : ∀ᶠ N : ℕ in atTop, (C N L).card^(k+1) ≤ N^k := by
    filter_upwards [u] with N z
    let f (v : ℕ × ℕ) := v.2*v.1^2
    have inj : Set.InjOn f ↑(C N L) := by
      intro x hx y hy eq
      obtain ⟨a,q,w,_,rfl⟩ := (mem_filter.mp hx).2
      obtain ⟨b,r,t,_,rfl⟩ := (mem_filter.mp hy).2
      obtain ⟨m,n⟩ := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2.unique_pair
        (t _ le_rfl).2.1 (t _ le_rfl).1 (w _ le_rfl).2.1 eq
      exact Prod.ext m n
    rw [←card_image_iff.mpr inj]
    apply z
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,q,w,s,rfl⟩ := (mem_filter.mp hv).2
    exact ⟨a,q,w,s,rfl⟩
  obtain ⟨d,r,s⟩ := backward C step cap le_rfl ⟨k,p,last⟩
  obtain ⟨T,t⟩ := eventually_atTop.mp s
  exact ⟨1,one_ne_zero,L,d,T,by omega,r,fun N h =>
    ⟨C N 0,t N h,fun a q w v => Or.inr (member (Nat.zero_le L) w v)⟩⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R2_H1_R1
