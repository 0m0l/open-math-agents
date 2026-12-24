import OMAStatements.S_oeis_a369713

-- Reduction oeis-a369713.R3. Credit: @i-qedaudit
-- Prime signature observation: https://oeis.org/A369713

/- The OEIS entry observes that the total absolute Moebius value depends on
the prime signature. A permutation of the primes acts on the entire
factorization poset and transports every solution of its recurrence.

Whenever a larger prime has a larger exponent, swapping it with the
smaller prime strictly decreases the integer. Repeating this argument
gives one representative per unordered exponent pattern. Its exponents
are nonincreasing along the primes, so its support begins at 2. -/

namespace A369713CanonicalPrimes
open OMA.S_oeis_a369713

lemma factor_ge_two {n : ℕ} {s : Multiset ℕ} (h : s ∈ factorizations n) :
    ∀ a ∈ s, 2 ≤ a := by
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
  intro a ha
  exact (Finset.mem_Icc.mp ((Finset.mem_sym_iff.mp hz) a ha)).1

lemma mem_factors {l : Multiset ℕ} {n : ℕ} (hp : l.prod = n) (hb : ∀ a ∈ l, 2 ≤ a) :
    l ∈ factorizations n := by
  have hsize : ∀ t : Multiset ℕ, (∀ a ∈ t, 2 ≤ a) → 0 < t.prod ∧ t.card ≤ t.prod := by
    intro t
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨ht,hc⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      simp only [Multiset.prod_cons, Multiset.card_cons]
      constructor <;> nlinarith
  obtain ⟨hpos,hcard⟩ := hsize l hb
  simp only [factorizations, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_sym_iff]
  refine ⟨⟨l.card, by omega, ⟨l,rfl⟩, ?_, rfl⟩,hp⟩
  intro a ha
  have hmem : a ∈ l := ha
  exact Finset.mem_Icc.mpr ⟨hb _ hmem, hp ▸ Nat.le_of_dvd hpos (Multiset.dvd_prod hmem)⟩



lemma undo (e : ℕ ≃* ℕ) (x : Multiset ℕ) : (x.map e).map e.symm = x := by
  induction x using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

lemma redo (e : ℕ ≃* ℕ) (x : Multiset ℕ) : (x.map e.symm).map e = x := undo e.symm x

lemma map_refines (e : ℕ ≃* ℕ) {x y : Multiset ℕ} (h : Refines x y) :
    Refines (x.map e) (y.map e) := by
  obtain ⟨bs,rfl,rfl⟩ := h
  refine ⟨bs.map (Multiset.map (⇑e)),?_,?_⟩
  · induction bs using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [Multiset.map_add,ih]
  · induction bs using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [← map_multiset_prod,ih]

lemma preserves_two (e : ℕ ≃* ℕ) (hz : e 0 = 0) {a : ℕ} (h : 2 ≤ a) : 2 ≤ e a := by
  by_contra hn
  rcases (show e a = 0 ∨ e a = 1 by omega) with he | he
  · have := e.injective (he.trans hz.symm); omega
  · have := e.injective (he.trans (map_one e).symm); omega

lemma map_mem (e : ℕ ≃* ℕ) (hz : e 0 = 0) {n : ℕ} {x : Multiset ℕ}
    (h : x ∈ factorizations n) : x.map e ∈ factorizations (e n) := by
  have hp : x.prod = n := (Finset.mem_filter.mp h).2
  refine mem_factors ((map_multiset_prod e x).symm.trans (congrArg e hp)) ?_
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  exact preserves_two e hz (factor_ge_two h b hb)

lemma transport (e : ℕ ≃* ℕ) (hz : e 0 = 0) {n : ℕ} (hn : n ≠ 1)
    {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (e n) mu) :
    FollowsMoebius n (fun x => mu (x.map e)) := by
  classical
  have he : e n ≠ 1 := fun h => hn (e.injective (h.trans (map_one e).symm))
  have hzi : e.symm 0 = 0 := (congrArg e.symm hz.symm).trans (e.symm_apply_apply _)
  have inj := Multiset.map_injective e.injective
  constructor
  · simpa [hn,he] using hm.1
  · intro x hx hne
    rw [if_neg hn] at hne
    have htop : x.map e ≠ (if e n = 1 then 0 else {e n}) := by
      rw [if_neg he]
      exact fun h => hne (inj (by simpa using h))
    have hrec := hm.2 _ (map_mem e hz hx) htop
    have hs : (factorizations (e n)).filter (fun y => x.map e ≠ y ∧ Refines (x.map e) y) =
        ((factorizations n).filter (fun y => x ≠ y ∧ Refines x y)).image (Multiset.map (⇑e)) := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨hy,hnxy,hr⟩
        refine ⟨y.map e.symm,⟨?_,?_,?_⟩,redo e y⟩
        · simpa using map_mem e.symm hzi hy
        · exact fun h => hnxy ((congrArg (Multiset.map (⇑e)) h).trans (redo e y))
        · simpa only [undo] using map_refines e.symm hr
      · rintro ⟨u,⟨hu,hne,hr⟩,rfl⟩
        exact ⟨map_mem e hz hu,fun h => hne (inj h),map_refines e hr⟩
    change mu (x.map e) = _
    rw [hrec,hs,Finset.sum_image]
    exact fun _ _ _ _ heq => inj heq

lemma sum_transport (e : ℕ ≃* ℕ) (hz : e 0 = 0) (n : ℕ) (f : Multiset ℕ → ℝ) :
    ∑ y ∈ factorizations (e n), f y = ∑ x ∈ factorizations n, f (x.map e) := by
  have hzi : e.symm 0 = 0 := (congrArg e.symm hz.symm).trans (e.symm_apply_apply _)
  have him : factorizations (e n) = (factorizations n).image (Multiset.map (⇑e)) := by
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      exact ⟨y.map e.symm,by simpa using map_mem e.symm hzi hy,redo e y⟩
    · rintro ⟨x,hx,rfl⟩
      exact map_mem e hz hx
  rw [him,Finset.sum_image]
  exact fun _ _ _ _ heq => Multiset.map_injective e.injective heq

end A369713CanonicalPrimes

namespace A369713CanonicalPrimes
open OMA.S_oeis_a369713

lemma prime_equivalence (σ : ℕ ≃ ℕ) (hs : ∀ p, (σ p).Prime ↔ p.Prime) :
    ∃ e : ℕ ≃* ℕ, e 0 = 0 ∧ ∀ n : ℕ, n ≠ 0 → e n = (n.primeFactorsList.map σ).prod := by
  let f (τ : ℕ ≃ ℕ) (n : ℕ) := if n=0 then 0 else (n.primeFactorsList.map τ).prod
  have mul (a b : ℕ) : f σ (a*b) = f σ a * f σ b := by
    by_cases ha : a=0
    · simp [ha,f]
    by_cases hb : b=0
    · simp [hb,f]
    have hp := ((Nat.perm_primeFactorsList_mul ha hb).map σ).prod_eq
    simpa [f,ha,hb] using hp
  have inverse (τ : ℕ ≃ ℕ) (ht : ∀ p, (τ p).Prime ↔ p.Prime) (n : ℕ) :
      f τ.symm (f τ n) = n := by
    by_cases hn : n=0
    · simp [hn,f]
    let l := n.primeFactorsList.map τ
    have allp : ∀ p ∈ l, Nat.Prime p := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (ht q).mpr (Nat.prime_of_mem_primeFactorsList hq)
    have hprod : l.prod = f τ n := (if_neg hn).symm
    have nz : f τ n ≠ 0 := hprod ▸ List.prod_ne_zero (fun hz => (allp 0 hz).ne_zero rfl)
    have pe := ((Nat.primeFactorsList_unique hprod allp).map τ.symm).prod_eq
    calc f τ.symm (f τ n) = ((f τ n).primeFactorsList.map τ.symm).prod := if_neg nz
         _ = (l.map τ.symm).prod := pe.symm
         _ = n := by simpa [l,List.map_map] using Nat.prod_primeFactorsList hn
  let e : ℕ ≃* ℕ :=
    { toFun := f σ, invFun := f σ.symm, left_inv := inverse σ hs,
      right_inv := inverse σ.symm (fun p => by simpa using (hs (σ.symm p)).symm), map_mul' := mul }
  exact ⟨e,rfl,fun _ hn => if_neg hn⟩

lemma swap_prime (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (x : ℕ) :
    ((Equiv.swap a b) x).Prime ↔ x.Prime := by
  by_cases hx : x=a
  · simp [hx,ha,hb]
  by_cases hy : x=b
  · simp [hy,ha,hb]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]


lemma exchanged_product (p q : ℕ) (hpq : p ≠ q) :
    ∀ l : List ℕ, (∀ a ∈ l, 0 < a) →
    ∃ c : ℕ, 0 < c ∧ l.prod = c * p^(l.count p) * q^(l.count q) ∧
      (l.map (Equiv.swap p q)).prod = c * q^(l.count p) * p^(l.count q) := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨1,by decide,by simp,by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨c,hc,hl,hs⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    by_cases hap : a=p
    · subst a
      refine ⟨c,hc,?_,?_⟩ <;>
        simp [hpq,pow_succ,hl,hs] <;> ring
    by_cases haq : a=q
    · subst a
      refine ⟨c,hc,?_,?_⟩ <;>
        simp [Ne.symm hpq,pow_succ,hl,hs] <;> ring
    · refine ⟨a*c,Nat.mul_pos (h a List.mem_cons_self) hc,?_,?_⟩ <;>
        simp [hap,haq,hl,hs,
          Equiv.swap_apply_of_ne_of_ne hap haq] <;> ring

lemma exchange_decreases {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hcnt : n.factorization p < n.factorization q) :
    ∃ e : ℕ ≃* ℕ, e 0 = 0 ∧ e n < n := by
  let σ := Equiv.swap p q
  obtain ⟨e,hzero,hform⟩ := prime_equivalence σ (swap_prime p q hp hq)
  have he := hform n hn
  obtain ⟨c,hc,h₁,h₂⟩ := exchanged_product p q hpq.ne n.primeFactorsList
    (fun a ha => (Nat.prime_of_mem_primeFactorsList ha).pos)
  rw [Nat.prod_primeFactorsList hn,Nat.primeFactorsList_count_eq,Nat.primeFactorsList_count_eq] at h₁
  rw [Nat.primeFactorsList_count_eq,Nat.primeFactorsList_count_eq] at h₂
  have hk : n.factorization q = n.factorization p + (n.factorization q - n.factorization p) := by omega
  have hpw : p^(n.factorization q - n.factorization p) < q^(n.factorization q - n.factorization p) :=
    Nat.pow_lt_pow_left hpq (by omega)
  have hpos : 0 < c * p ^ n.factorization p * q ^ n.factorization p := Nat.mul_pos (Nat.mul_pos hc (pow_pos hp.pos _)) (pow_pos hq.pos _)
  refine ⟨e,hzero,?_⟩
  calc e n = c*q^(n.factorization p)*p^(n.factorization q) := he.trans h₂
       _ = (c*p^(n.factorization p)*q^(n.factorization p))*p^(n.factorization q-n.factorization p) := by
         conv_lhs => rw [hk,pow_add]
         ring
       _ < (c*p^(n.factorization p)*q^(n.factorization p))*q^(n.factorization q-n.factorization p) :=
         Nat.mul_lt_mul_of_pos_left hpw hpos
       _ = c*p^(n.factorization p)*q^(n.factorization q) := by
         conv_rhs => rw [hk,pow_add]
         ring
       _ = n := h₁.symm

lemma ordered_representative (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) ∧
      ∃ e : ℕ ≃* ℕ, e 0 = 0 ∧ e n = m := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : ∀ p q : ℕ, p.Prime → q.Prime → p < q → n.factorization q ≤ n.factorization p
    · exact ⟨n,hn,le_rfl,h,MulEquiv.refl ℕ,rfl,rfl⟩
    push Not at h
    obtain ⟨p,q,hp,hq,hpq,hc⟩ := h
    obtain ⟨e,hz,he⟩ := exchange_decreases hn.ne' hp hq hpq hc
    have hepos : 0 < e n := Nat.pos_of_ne_zero (fun ht => hn.ne' (e.injective (ht.trans hz.symm)))
    obtain ⟨m,hm,hmn,hs,f,hf,hfm⟩ := ih (e n) he hepos
    exact ⟨m,hm,hmn.trans he.le,hs,e.trans f,(congrArg f hz).trans hf,hfm⟩

end A369713CanonicalPrimes

namespace A369713CanonicalPrimes
open OMA.S_oeis_a369713

lemma power_two {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m)
    (hs : ∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) :
    ∃ k : ℕ, m = 2^k := by
  have hzero := Nat.factorization_eq_zero_of_not_dvd h3
  have hall : ∀ p ∈ m.primeFactorsList, p = 2 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hd := (Nat.mem_primeFactorsList_iff_dvd hm.ne' hprime).mp hp
    have hpos := hprime.factorization_pos_of_dvd hm.ne' hd
    have htwo := hprime.two_le
    by_contra hne
    by_cases heq : p=3
    · subst p; exact h3 hd
    · have hle := hs 3 p Nat.prime_three hprime (by omega)
      omega
  refine ⟨m.primeFactorsList.length,?_⟩
  calc m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList hm.ne').symm
       _ = (List.replicate m.primeFactorsList.length 2).prod := congrArg List.prod (List.eq_replicate_of_mem hall)
       _ = 2^m.primeFactorsList.length := List.prod_replicate _ _

lemma bound_from_sorted (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, 0 < m →
      (∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) →
      ∃ mu : Multiset ℕ → ℤ, FollowsMoebius m mu ∧
        (∑ x ∈ factorizations m, ((mu x).natAbs : ℝ)) ≤ Real.rpow (m : ℝ) c) :
    type_of% @OMA.S_oeis_a369713.main := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,?_⟩
  intro n hn
  by_cases hone : n=1
  · subst n
    exact h 1 hn (by simp)
  obtain ⟨m,hm,hmn,sorted,e,hz,hem⟩ := ordered_representative n hn
  obtain ⟨mu,hmu,hbound⟩ := h m hm sorted
  have hf : FollowsMoebius (e n) mu := hem.symm ▸ hmu
  refine ⟨fun x => mu (x.map e),transport e hz hone hf,?_⟩
  have heq := sum_transport e hz n (fun x => ((mu x).natAbs : ℝ))
  rw [hem] at heq
  exact (heq ▸ hbound).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmn) hc)

end A369713CanonicalPrimes

namespace OMA.R_oeis_a369713_R3
open OMA.S_oeis_a369713 A369713CanonicalPrimes

/-- The polynomial bound on the powers of 2, representing every prime-power pattern. -/
def H1 : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, ∃ mu : Multiset ℕ → ℤ,
  FollowsMoebius (2^k) mu ∧
  (∑ x ∈ factorizations (2^k), ((mu x).natAbs : ℝ)) ≤ Real.rpow ((2^k : ℕ) : ℝ) c

/-- The polynomial bound at the least integer for each pattern with two or more distinct primes. -/
def H2 : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, 0 < m → 3 ∣ m →
  (∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) →
  ∃ mu : Multiset ℕ → ℤ, FollowsMoebius m mu ∧
    (∑ x ∈ factorizations m, ((mu x).natAbs : ℝ)) ≤ Real.rpow (m : ℝ) c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369713.main := by
  rintro ⟨c₁,hc₁,h₁⟩ ⟨c₂,_,h₂⟩
  apply bound_from_sorted
  refine ⟨max c₁ c₂,hc₁.trans (le_max_left _ _),?_⟩
  intro m hm hs
  have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases h3 : 3 ∣ m
  · obtain ⟨mu,hmu,hbound⟩ := h₂ m hm h3 hs
    exact ⟨mu,hmu,hbound.trans (Real.rpow_le_rpow_of_exponent_le h1m (le_max_right _ _))⟩
  · obtain ⟨k,rfl⟩ := power_two hm h3 hs
    obtain ⟨mu,hmu,hbound⟩ := h₁ k
    exact ⟨mu,hmu,hbound.trans (Real.rpow_le_rpow_of_exponent_le h1m (le_max_left _ _))⟩

end OMA.R_oeis_a369713_R3
