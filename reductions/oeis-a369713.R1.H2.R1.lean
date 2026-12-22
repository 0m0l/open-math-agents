import OMAReductions.R_oeis_a369713_R1

-- Credit: @i-qedaudit

/- For a factorization x into r factors, the sum of absolute Möbius
values over its coarsenings is at most r! (r-1)!. Every proper coarsening
factors through a merge of one unordered pair. At the prime factorization
this bounds the entire sum. If n is cube-free, its prime factors in increasing
order have product at least the factorial of their number, giving A(n) ≤ n².

More generally, if each value z occurs at most z^j times in x, the i-th
factor z in increasing order satisfies i ≤ z^(j+1). Thus r! ≤ n^(j+1).
At the prime factorization this gives A(n) ≤ n^(2(j+1)) whenever
the valuation of each prime p is at most p^j.

After these bounds and the equal-factor cancellation, both remaining cases
concern single Möbius values in nonconstant factorizations where each prime
is shared. The two steps distinguish a highly repeated prime power and a
highly repeated factor divisible by distinct primes. Each step may choose
one fixed positive exponent. The sum then costs at most n² additional terms.
The pair-merge approach also occurs at https://mathoverflow.net/q/463087.
The equal-factor cancellation was observed in the parent problem's desk
note by @7fff-zip. -/

namespace A369713MultiplicityBounds
open Classical OMA.S_oeis_a369713 A369713RecurrenceExists

lemma refines_refl (x : Multiset ℕ) : Refines x x := by
  refine ⟨x.map (fun a => {a}), Multiset.sum_map_singleton _, ?_⟩
  induction x using Multiset.induction with
  | empty => simp
  | cons a s ih => simp

lemma member_of_sum {a : ℕ} {blocks : Multiset (Multiset ℕ)} :
    a ∈ blocks.sum → ∃ b ∈ blocks, a ∈ b := by
  induction blocks using Multiset.induction with
  | empty => simp
  | cons b bs ih =>
    intro h
    rw [Multiset.sum_cons, Multiset.mem_add] at h
    rcases h with hb | ht
    · exact ⟨b, Multiset.mem_cons_self _ _, hb⟩
    · obtain ⟨c, hc, ha⟩ := ih ht
      exact ⟨c, Multiset.mem_cons_of_mem hc, ha⟩

lemma pull_merge {x w y : Multiset ℕ} (h : (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t)) (r : Refines w y) : Refines x y := by
  obtain ⟨a,b,t,rfl,rfl⟩ := h
  obtain ⟨bs,hx,hy⟩ := r
  obtain ⟨d, hd, hab⟩ := member_of_sum (hx.symm ▸ Multiset.mem_cons_self (a*b) t)
  obtain ⟨cs, rfl⟩ := Multiset.exists_cons_of_mem hd
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hab
  simp only [Multiset.sum_cons, Multiset.cons_add, Multiset.cons_inj_right] at hx
  refine ⟨(a ::ₘ b ::ₘ u) ::ₘ cs, ?_, ?_⟩
  · simp [Multiset.cons_add, hx]
  · simpa [mul_assoc] using hy

lemma some_pair (bs : Multiset (Multiset ℕ)) (h : bs.card < bs.sum.card) :
    ∃ d ∈ bs, ∃ a b : ℕ, ∃ t : Multiset ℕ, d = a ::ₘ b ::ₘ t := by
  induction bs using Multiset.induction with
  | empty => simp at h
  | cons d ds ih =>
    by_cases hd : 1 < d.card
    · obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (s := d) (by
        intro hz; simp [hz] at hd)
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (s := t) (by
        intro hz; simp [hz] at hd)
      obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hb
      exact ⟨_, Multiset.mem_cons_self _ _, a, b, v, rfl⟩
    · simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.card_add] at h
      obtain ⟨c,hc,hh⟩ := ih (by omega)
      exact ⟨c,Multiset.mem_cons_of_mem hc,hh⟩

lemma split_merge {n : ℕ} {x y : Multiset ℕ} (hy : y ∈ factorizations n)
    (hxy : x ≠ y) (r : Refines x y) : ∃ w, (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t) ∧ Refines w y := by
  have hc := A369713RefinementRank.properCoarsening_card_lt (fun _ => A369713RecurrenceExists.factor_gt_one hy) hxy r
  obtain ⟨bs,rfl,rfl⟩ := r
  rw [Multiset.card_map] at hc
  obtain ⟨d,hd,a,b,t,rfl⟩ := some_pair bs hc
  obtain ⟨cs,rfl⟩ := Multiset.exists_cons_of_mem hd
  refine ⟨(a*b) ::ₘ (t + cs.sum), ⟨a,b,_,?_,rfl⟩, ?_⟩
  · simp [Multiset.cons_add]
  · exact ⟨((a*b) ::ₘ t) ::ₘ cs, by simp [Multiset.cons_add], by simp [mul_assoc]⟩

lemma merge_card {x w : Multiset ℕ} (m : (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t)) : w.card + 1 = x.card := by
  obtain ⟨a,b,t,rfl,rfl⟩ := m
  simp

lemma merge_valid {n : ℕ} (hn : 0 < n) {x w : Multiset ℕ} (hx : x ∈ factorizations n)
    (m : (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t)) : w ∈ factorizations n := by
  obtain ⟨a,b,t,rfl,rfl⟩ := m
  obtain ⟨hprod,hf⟩ := (mem_factorizations_iff hn).mp hx
  apply (mem_factorizations_iff hn).mpr
  have ha := hf a (by simp)
  have hb := hf b (by simp)
  refine ⟨by simpa [mul_assoc] using hprod,?_⟩
  intro c hc
  rcases Multiset.mem_cons.mp hc with rfl | hc
  · nlinarith
  · exact hf _ (by simp [hc])

lemma union_sum_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℕ) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ i ∈ s, ∑ y ∈ t i, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have U := Finset.sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f)
    omega

lemma mass_step {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) (hxt : x ≠ {n}) :
    let U (s : Multiset ℕ) := (factorizations n).filter (Refines s)
    let T (s : Multiset ℕ) := ∑ y ∈ U s, (mu y).natAbs
    let C := ((factorizations n).filter fun w => (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t))
    T x ≤ 2 * ∑ w ∈ C, T w := by
  intro U T C
  let u := U x
  let t := u.erase x
  have hxU : x ∈ u := Finset.mem_filter.mpr ⟨hx,refines_refl x⟩
  have eq : (factorizations n).filter (fun y => x ≠ y ∧ Refines x y) = t := by
    ext y
    simp [t,u,U,and_comm,and_assoc,ne_comm]
  have recurrence := hm.2 x hx (by simpa [Nat.ne_of_gt hn] using hxt)
  rw [eq] at recurrence
  have bound : (mu x).natAbs ≤ ∑ y ∈ t, (mu y).natAbs := by
    rw [recurrence,Int.natAbs_neg]
    exact Int.natAbs_sum_le t mu
  have cover : t ⊆ C.biUnion U := by
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,hw,hr⟩ := split_merge hy hne.symm hr
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨merge_valid (by omega) hx hw,hw⟩,Finset.mem_filter.mpr ⟨hy,hr⟩⟩
  have sumBound : (∑ y ∈ t, (mu y).natAbs) ≤ ∑ w ∈ C, T w :=
    (Finset.sum_le_sum_of_subset cover).trans (union_sum_le _ _ _)
  change (∑ y ∈ u, (mu y).natAbs) ≤ _
  have total := u.sum_erase_add (fun y => (mu y).natAbs) hxU
  change (∑ y ∈ t, (mu y).natAbs) + (mu x).natAbs = _ at total
  omega

lemma mass_top {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu) :
    (∑ y ∈ ((factorizations n).filter (Refines {n})), (mu y).natAbs) = 1 := by
  have htop : ({n} : Multiset ℕ) ∈ factorizations n := (mem_factorizations_iff (by omega)).mpr (by simp [hn])
  have eq : ((factorizations n).filter (Refines {n})) = {{n}} := by
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
      by_contra h
      have sz := A369713RefinementRank.properCoarsening_card_lt (fun _ => factor_gt_one hy) (Ne.symm h) hr
      rw [Multiset.card_singleton] at sz
      have he := Multiset.card_eq_zero.mp (show y.card=0 by omega)
      have prod := ((mem_factorizations_iff (by omega)).mp hy).1
      simp [he] at prod
      omega
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨htop,refines_refl _⟩
  have v : mu {n} = 1 := by simpa [Nat.ne_of_gt hn] using hm.1
  simp [eq,v]

lemma single_le_mass {n : ℕ} (mu : Multiset ℕ → ℤ) {x : Multiset ℕ}
    (hx : x ∈ factorizations n) : (mu x).natAbs ≤ (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) := by
  exact Finset.single_le_sum (f:=fun y => (mu y).natAbs) (fun _ _ => Nat.zero_le _) (show x ∈ ((factorizations n).filter (Refines x)) from Finset.mem_filter.mpr ⟨hx,refines_refl x⟩)

lemma factorizations_card_le_sq {n : ℕ} (hn : 0 < n) : (factorizations n).card ≤ n^2 := by
  let lists := (factorizations n).biUnion (fun s => s.toList.permutations.toFinset)
  have le : (factorizations n).card ≤ lists.card := by
    apply Finset.card_le_card_of_injOn Multiset.toList
    · intro x hx
      apply A369713OrderedFactors.mem_orderedFacts.mpr
      simpa using hx
    · intro x hx y hy eq
      simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) eq
  exact le.trans (A369713OrderedFactors.orderedFacts_card_le_sq hn)

lemma pow_card_le_prod (x : Multiset ℕ) (b : ℕ) (h : ∀ z ∈ x, b ≤ z) : b^x.card ≤ x.prod := by
  induction x using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons,Multiset.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun z hz => h _ (by simp [hz])))

lemma member_of_product {x : Multiset ℕ} {n : ℕ} (hp : x.prod = n) (hf : ∀ a ∈ x, 2 ≤ a) :
    x ∈ factorizations n := by
  have pos : 0<n := hp ▸ (pow_pos (by decide : 0<2) x.card).trans_le (pow_card_le_prod x 2 hf)
  exact (mem_factorizations_iff pos).mpr ⟨hp,hf⟩

lemma unique_merge_zero {n : ℕ} {x w : Multiset ℕ} {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius n mu) (hx : x ∈ factorizations n) (hw : w ∈ factorizations n)
    (hxt : x ≠ (if n = 1 then 0 else {n})) (hwt : w ≠ (if n = 1 then 0 else {n}))
    (merge : (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t)) (unique : ∀ z, (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ z = (a*b) ::ₘ t) → z = w) : mu x = 0 := by
  classical
  have hcard := merge_card merge
  have hxw : x ≠ w := by intro h; rw [h] at hcard; omega
  let upperW := (factorizations n).filter fun y => w ≠ y ∧ Refines w y
  have hwout : w ∉ upperW := by simp [upperW]
  have he : (factorizations n).filter (fun y => x ≠ y ∧ Refines x y) = insert w upperW := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, upperW]
    constructor
    · rintro ⟨hy,hne,hr⟩
      by_cases h : y=w
      · exact Or.inl h
      obtain ⟨z,hmz,hrz⟩ := split_merge hy hne hr
      exact Or.inr ⟨hy,Ne.symm h,unique z hmz ▸ hrz⟩
    · rintro (rfl | ⟨hy,hne,hr⟩)
      · exact ⟨hw,hxw,pull_merge merge (refines_refl _)⟩
      · have hlt := A369713RefinementRank.properCoarsening_card_lt (fun _ => factor_gt_one hy) hne hr
        exact ⟨hy,fun heq => by rw [heq] at hcard; omega,pull_merge merge hr⟩
  have rx := hm.2 x hx hxt
  have rw' : mu w = -∑ y ∈ upperW, mu y := hm.2 w hw hwt
  rw [he,Finset.sum_insert hwout,rw'] at rx
  simpa using rx

/-- At least three equal factors have a unique first coarsening. -/
theorem equal_factors_zero (a k : ℕ) (ha : 2 ≤ a) {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius (a^(k+3)) mu) : mu (Multiset.replicate (k+3) a) = 0 := by
  let t := Multiset.replicate (k+1) a
  let x := Multiset.replicate (k+3) a
  let w := (a*a) ::ₘ t
  have hshape : x = a ::ₘ a ::ₘ t := rfl
  have merge : (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t) := ⟨a,a,t,hshape,rfl⟩
  have unique : ∀ z, (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ z = (a*b) ::ₘ t) → z = w := by
    rintro z ⟨b,c,u,he,rfl⟩
    have hb : b ∈ x := he ▸ Multiset.mem_cons_self _ _
    have hc : c ∈ x := he ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    have hba := (Multiset.mem_replicate.mp hb).2
    have hca := (Multiset.mem_replicate.mp hc).2
    subst b; subst c
    have hrest : t = u := by
      rw [hshape] at he
      exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp he)
    rw [← hrest]
  have hn : a^(k+3) ≠ 1 := (one_lt_pow₀ (by omega : 1<a) (by omega : k+3≠0)).ne'
  have hx : x ∈ factorizations (a^(k+3)) := member_of_product (Multiset.prod_replicate _ _)
    (fun b hb => (Multiset.mem_replicate.mp hb).2 ▸ ha)
  have hw : w ∈ factorizations (a^(k+3)) := by
    apply member_of_product
    · simp only [w,t,Multiset.prod_cons,Multiset.prod_replicate]
      rw [pow_succ a (k+2),pow_succ a (k+1)]
      ac_rfl
    · intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · nlinarith
      · exact (Multiset.mem_replicate.mp hb).2 ▸ ha
  apply unique_merge_zero hm hx hw _ _ merge unique
  · rw [if_neg hn]
    intro he
    have h := congrArg Multiset.card he
    simp [x] at h
  · rw [if_neg hn]
    intro he
    have h := congrArg Multiset.card he
    simp [w,t] at h

lemma uniform_zero {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) {a : ℕ} (ha : a ∈ x) (many : 3 ≤ x.card)
    (same : ∀ z ∈ x, z = a) : mu x = 0 := by
  let k := x.card-3
  have hlen : x.card=k+3 := by dsimp [k]; omega
  have he : x=Multiset.replicate (k+3) a := Multiset.eq_replicate.mpr ⟨hlen,same⟩
  have prod := ((mem_factorizations_iff (by omega)).mp hx).1
  have hpow : a^(k+3) = n := by rw [he,Multiset.prod_replicate] at prod; exact prod
  have ha2 := factor_gt_one hx ha
  have hm' : FollowsMoebius (a^(k+3)) mu := hpow ▸ hm
  rw [he]
  exact equal_factors_zero a k ha2 hm'

lemma as_prime_power {n : ℕ} (hn : 1 < n) (hc : n.primeFactors.card ≤ 1) :
    ∃ p k : ℕ, p.Prime ∧ n = p^k := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hn)
  have hpos : n ≠ 0 := by omega
  refine ⟨p,n.primeFactorsList.length,hp,Nat.eq_prime_pow_of_unique_prime_dvd hpos ?_⟩
  intro a ha had
  exact Finset.card_le_one_iff.mp hc (Nat.mem_primeFactors.mpr ⟨ha,had,hpos⟩)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hpos⟩)

lemma pair_count (n : ℕ) (x : Multiset ℕ) :
    let C := ((factorizations n).filter fun w => (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t))
    C.card ≤ x.card.choose 2 := by
  intro C
  let mergePair (s : Multiset ℕ) := s.prod ::ₘ (x-s)
  have sub : C ⊆ (x.powersetCard 2).toFinset.image mergePair := by
    intro w hw
    obtain ⟨a,b,t,he,rfl⟩ := (Finset.mem_filter.mp hw).2
    let s := a ::ₘ b ::ₘ (0 : Multiset ℕ)
    have he' : x=s+t := by simp [he,s,Multiset.cons_add]
    have hle : s ≤ x := by rw [he']; exact le_self_add
    refine Finset.mem_image.mpr ⟨s,Multiset.mem_toFinset.mpr (Multiset.mem_powersetCard.mpr ⟨hle,by simp [s]⟩),?_⟩
    simp [mergePair,he',s]
  calc
    _ ≤ ((x.powersetCard 2).toFinset.image mergePair).card := Finset.card_le_card sub
    _ ≤ (x.powersetCard 2).toFinset.card := Finset.card_image_le
    _ ≤ (x.powersetCard 2).card := Multiset.toFinset_card_le _
    _ = _ := Multiset.card_powersetCard _ _

theorem sharp_mass {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    (k : ℕ) (x : Multiset ℕ) (hx : x ∈ factorizations n) (len : x.card = k+1) :
    (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ (k+1).factorial * k.factorial := by
  let T (s : Multiset ℕ) := (∑ y ∈ ((factorizations n).filter (Refines s)), (mu y).natAbs)
  let C (s : Multiset ℕ) := ((factorizations n).filter fun w => (∃ a b : ℕ, ∃ t : Multiset ℕ, s = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t))
  induction k generalizing x with
  | zero =>
    obtain ⟨a,h⟩ := Multiset.card_eq_one.mp len
    have prod := ((mem_factorizations_iff (by omega)).mp hx).1
    have e : a=n := by simpa [h] using prod
    simp [h,e,mass_top hn hm]
  | succ k ih =>
    have ht : x ≠ {n} := by
      intro h
      simp [h] at len
    have each (w : Multiset ℕ) (hw : w ∈ C x) :
        T w ≤ (k+1).factorial * k.factorial := by
      obtain ⟨hw,m⟩ := Finset.mem_filter.mp hw
      have size := merge_card m
      exact ih w hw (by omega)
    have count := pair_count n x
    rw [Nat.choose_two_right,len] at count
    change (C x).card ≤ (k+2)*(k+1)/2 at count
    have doubled : 2*(C x).card ≤ (k+2)*(k+1) := by
      have bound := Nat.mul_le_mul_left 2 count
      have cancel := Nat.div_mul_le_self ((k+2)*(k+1)) 2
      omega
    have sumBound := (C x).sum_le_card_nsmul T _ each
    simp only [nsmul_eq_mul] at sumBound
    calc
      T x ≤ 2*∑ w ∈ C x, T w := mass_step hn hm hx ht
      _ ≤ 2*((C x).card*((k+1).factorial*k.factorial)) := Nat.mul_le_mul_left _ sumBound
      _ = (2*(C x).card)*((k+1).factorial*k.factorial) := by ring
      _ ≤ ((k+2)*(k+1))*((k+1).factorial*k.factorial) := Nat.mul_le_mul_right _ doubled
      _ = (k+2).factorial*(k+1).factorial := by rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]; ring

theorem interval_le_factorial_sq {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius n mu) {x : Multiset ℕ} (hx : x ∈ factorizations n) :
    (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ x.card.factorial^2 := by
  have nonempty : 0<x.card := by
    by_contra! h
    have empty := Multiset.card_eq_zero.mp (show x.card=0 by omega)
    have prod := ((mem_factorizations_iff (by omega)).mp hx).1
    simp [empty] at prod
    omega
  have len : x.card=(x.card-1)+1 := by omega
  have sharp := sharp_mass hn hm (x.card-1) x hx len
  rw [←len] at sharp
  rw [pow_two]
  exact sharp.trans (Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))

lemma prime_blocks (s : Multiset ℕ) (h : ∀ a ∈ s, a ≠ 0) :
    (s.map (fun z : ℕ => (z.primeFactorsList : Multiset ℕ))).sum = (s.prod.primeFactorsList : Multiset ℕ) ∧ (s.map (fun z : ℕ => (z.primeFactorsList : Multiset ℕ))).map Multiset.prod = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have h₀ : ∀ b ∈ s, b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hmem => h₀ 0 hmem rfl)
    obtain ⟨h₁,h₂⟩ := ih h₀
    constructor
    · simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,h₁]
      exact (Quot.sound (Nat.perm_primeFactorsList_mul ha hp)).symm
    · simp only [Multiset.map_cons,h₂]
      exact congrArg (fun x => x ::ₘ s) (Nat.prod_primeFactorsList ha)

lemma upper_at_primes {n : ℕ} (hn : 0<n) : ((factorizations n).filter (Refines (n.primeFactorsList : Multiset ℕ))) = factorizations n := by
  apply Finset.filter_eq_self.mpr
  intro y hy
  obtain ⟨prod,hpos⟩ := (mem_factorizations_iff hn).mp hy
  obtain ⟨sum,mapped⟩ := prime_blocks y (fun a ha => by have := hpos a ha; omega)
  exact ⟨y.map (fun z : ℕ => (z.primeFactorsList : Multiset ℕ)),prod ▸ sum,mapped⟩

lemma prime_member {n : ℕ} (hn : 0<n) : (n.primeFactorsList : Multiset ℕ) ∈ factorizations n := by
  apply (mem_factorizations_iff hn).mpr
  exact ⟨Nat.prod_primeFactorsList hn.ne',fun _ h => (Nat.prime_of_mem_primeFactorsList h).one_lt⟩

theorem absolute_at_primes {n : ℕ} (hn : 0<n) (mu : Multiset ℕ → ℤ) :
    (∑ x ∈ factorizations n, (mu x).natAbs) = (∑ y ∈ ((factorizations n).filter (Refines (n.primeFactorsList : Multiset ℕ))), (mu y).natAbs) := by
  simp only [upper_at_primes hn]

theorem total_le_factorial_sq {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu) :
    (∑ x ∈ factorizations n, (mu x).natAbs) ≤ (n.primeFactorsList : Multiset ℕ).card.factorial^2 := by
  rw [absolute_at_primes (by omega)]
  exact interval_le_factorial_sq hn hm (prime_member (by omega))

lemma card_from_support {s : Multiset ℕ} {M : ℕ} (rep : ∀ p, s.count p ≤ M) :
    s.card ≤ M*s.toFinset.card := by
  rw [← s.toFinset_sum_count_eq]
  simpa [Nat.mul_comm] using s.toFinset.sum_le_card_nsmul s.count M (fun p _ => rep p)

lemma prime_half_count {a : ℕ} (ha : 9≤a) {s : Multiset ℕ}
    (pr : ∀ p∈s, p.Prime) (hmax : ∀ p∈s, p≤a) : s.toFinset.card ≤ a/2 := by
  let g (i : ℕ) := if i=3 then 2 else 2*i+3
  have covers : s.toFinset ⊆ (Finset.range (a/2)).image g := by
    intro p hp
    have hp' := Multiset.mem_toFinset.mp hp
    have P := pr p hp'
    have bound := hmax p hp'
    rcases P.eq_two_or_odd with e|odd
    · exact Finset.mem_image.mpr ⟨3,Finset.mem_range.mpr (by omega),by simp [g,e]⟩
    · have lower := P.two_le
      have nine : p≠9 := by intro e; subst p; norm_num at P
      have i : p/2-1 ≠ 3 := by omega
      exact Finset.mem_image.mpr ⟨p/2-1,Finset.mem_range.mpr (by omega),by simp only [g,if_neg i]; omega⟩
  exact (Finset.card_le_card covers).trans (Finset.card_image_le.trans (by simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma small_double (s : Multiset ℕ) (pr : ∀ p∈s, p.Prime)
    (hmax : ∀ p∈s, p<9) (rep : ∀ p, s.count p≤2) : s.card.factorial ≤ s.prod := by
  let u : Multiset ℕ := ([2,2,3,3,5,5,7,7] : List ℕ)
  have finite_check : ∀ t∈u.powerset, t.card.factorial ≤ t.prod := by decide +kernel
  apply finite_check s
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro p
  by_cases hs : p∈s
  · have hp := pr p hs
    have h := hmax p hs
    have cases : p=2∨p=3∨p=5∨p=7 := by interval_cases p <;> norm_num at *
    rcases cases with rfl|rfl|rfl|rfl <;> exact (rep _).trans (by decide)
  · simp [Multiset.count_eq_zero.mpr hs]

theorem factorial_double_primes (s : Multiset ℕ) (pr : ∀ p∈s, p.Prime)
    (rep : ∀ p, s.count p≤2) : s.card.factorial ≤ s.prod := by
  induction len : s.card generalizing s with
  | zero => simp [Multiset.card_eq_zero.mp len]
  | succ r ih =>
    have ne : s.toFinset.Nonempty := by
      obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<s.card by omega)
      exact ⟨p,Multiset.mem_toFinset.mpr hp⟩
    let a := s.toFinset.max' ne
    have ha : a ∈ s := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have hmax (p) (hp : p∈s) : p≤a := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hp)
    by_cases large : 9≤a
    · have half := prime_half_count large pr hmax
      have card := card_from_support rep
      have rank : r+1 ≤ a := by omega
      let t := s.erase a
      have he : a ::ₘ t = s := Multiset.cons_erase ha
      have less := Multiset.erase_le a s
      have lowerProd := ih t (fun p hp => pr p (Multiset.mem_of_le less hp))
        (fun p => (Multiset.le_iff_count.mp less p).trans (rep p)) (by simp [t,Multiset.card_erase_of_mem ha,len])
      rw [← he, Multiset.prod_cons,Nat.factorial_succ]
      exact Nat.mul_le_mul rank lowerProd
    · have result := small_double s pr (fun p hp => lt_of_le_of_lt (hmax p hp) (by omega)) rep
      simpa [len] using result

lemma cubefree_square {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    (free : ∀ p : ℕ, p.Prime → ¬p^3 ∣ n) :
    (∑ x ∈ factorizations n, (mu x).natAbs) ≤ n^2 := by
  have rep (p) : ((n.primeFactorsList : Multiset ℕ)).count p≤2 := by
    by_cases hp : p.Prime
    · have h := free p hp
      rw [hp.pow_dvd_iff_le_factorization (show n≠0 by omega)] at h
      simp only [Multiset.coe_count,Nat.primeFactorsList_count_eq]
      omega
    · have h : p∉(n.primeFactorsList : Multiset ℕ) := fun h => hp (Nat.prime_of_mem_primeFactorsList h)
      simp [Multiset.count_eq_zero.mpr h]
  have bound := factorial_double_primes ((n.primeFactorsList : Multiset ℕ)) (fun _ h => Nat.prime_of_mem_primeFactorsList h) rep
  have prod : ((n.primeFactorsList : Multiset ℕ)).prod=n := Nat.prod_primeFactorsList (by omega)
  rw [prod] at bound
  exact (total_le_factorial_sq hn hm).trans (Nat.pow_le_pow_left bound 2)

/-- Bound each rank by the product of the corresponding factor raised to d+1. -/
theorem factorial_of_power_counts (d : ℕ) (s : Multiset ℕ)
    (positive : ∀ a∈s, 0<a) (rep : ∀ a, s.count a ≤ a^d) :
    s.card.factorial ≤ s.prod^(d+1) := by
  induction len : s.card generalizing s with
  | zero => simp [Multiset.card_eq_zero.mp len]
  | succ r ih =>
    have ne : s.toFinset.Nonempty := by
      obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0<s.card by omega)
      exact ⟨p,Multiset.mem_toFinset.mpr hp⟩
    let a := s.toFinset.max' ne
    have ha : a ∈ s := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have hmax (p) (hp : p∈s) : p≤a := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hp)
    have incl : s.toFinset ⊆ Finset.Icc 1 a := fun p hp => Finset.mem_Icc.mpr
      ⟨positive p (Multiset.mem_toFinset.mp hp),hmax p (Multiset.mem_toFinset.mp hp)⟩
    have support : s.toFinset.card≤a := (Finset.card_le_card incl).trans (by simp)
    have counts (z) : s.count z≤a^d := by
      by_cases hz : z∈s
      · exact (rep z).trans (Nat.pow_le_pow_left (hmax z hz) d)
      · simp [Multiset.count_eq_zero.mpr hz]
    have rank : r+1 ≤ a^(d+1) := by
      simpa [←len,pow_succ] using (card_from_support counts).trans (Nat.mul_le_mul_left (a^d) support)
    let t := s.erase a
    have he : a ::ₘ t = s := Multiset.cons_erase ha
    have less := Multiset.erase_le a s
    have lowerProd := ih t (fun p hp => positive p (Multiset.mem_of_le less hp))
      (fun p => (Multiset.le_iff_count.mp less p).trans (rep p)) (by simp [t,Multiset.card_erase_of_mem ha,len])
    rw [← he,Multiset.prod_cons,Nat.factorial_succ,mul_pow]
    exact Nat.mul_le_mul rank lowerProd

theorem interval_of_power_counts {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius n mu) {x : Multiset ℕ} (hx : x ∈ factorizations n)
    (d : ℕ) (rep : ∀ a, x.count a ≤ a^d) : (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ n^(2*(d+1)) := by
  obtain ⟨prod,pos⟩ := (mem_factorizations_iff (by omega)).mp hx
  have bound := factorial_of_power_counts d x (fun a ha => lt_trans Nat.zero_lt_one (pos a ha)) rep
  rw [prod] at bound
  have both := (interval_le_factorial_sq hn hm hx).trans (Nat.pow_le_pow_left bound 2)
  simpa only [←pow_mul,Nat.mul_comm (d+1) 2] using both

theorem total_of_prime_power_counts {n : ℕ} (hn : 1<n) {mu : Multiset ℕ → ℤ}
    (hm : FollowsMoebius n mu) (d : ℕ) (cap : ∀ p : ℕ, p.Prime → n.factorization p≤p^d) :
    (∑ x ∈ factorizations n, (mu x).natAbs) ≤ n^(2*(d+1)) := by
  rw [absolute_at_primes (by omega)]
  apply interval_of_power_counts hn hm (prime_member (by omega)) d
  intro p
  by_cases hp : p.Prime
  · simpa only [Multiset.coe_count,Nat.primeFactorsList_count_eq] using cap p hp
  · have h : p∉(n.primeFactorsList : Multiset ℕ) := fun h => hp (Nat.prime_of_mem_primeFactorsList h)
    simp [Multiset.count_eq_zero.mpr h]

lemma square_of_shared {n : ℕ} (hn : 0<n) {x : Multiset ℕ} (hx : x ∈ factorizations n)
    (shared : ¬∃ q ∈ n.primeFactors, ∃ w s, x = w ::ₘ s ∧ q∣w ∧ ∀ a∈s, ¬q∣a) :
    ∀ q∈n.primeFactors, q^2 ∣ n := by
  intro q hq
  obtain ⟨prime,dvdn,_⟩ := Nat.mem_primeFactors.mp hq
  have prod := ((mem_factorizations_iff hn).mp hx).1
  have some : ∃ w∈x, q∣w := by
    by_contra! h
    exact A369713MarkedGrouping.prod_not_dvd prime h (prod.symm ▸ dvdn)
  obtain ⟨w,hw,hd⟩ := some
  obtain ⟨s,he⟩ := Multiset.exists_cons_of_mem hw
  have second : ∃ a∈s, q∣a := by
    by_contra! h
    exact shared ⟨q,hq,w,s,he,hd,h⟩
  obtain ⟨a,ha,haq⟩ := second
  rw [←prod,he,Multiset.prod_cons,pow_two]
  exact Nat.mul_dvd_mul hd (dvd_trans haq (Multiset.dvd_prod ha))

end A369713MultiplicityBounds

namespace OMA.R_oeis_a369713_R1_H2_R1
open Classical OMA.S_oeis_a369713 A369713MultiplicityBounds

/-- Individual values on mixed factorizations containing many identical powers of one prime. -/
def H1 : Prop := ∃ d : ℕ, 0<d ∧ ∀ n : ℕ, 1<n → 1<n.primeFactors.card →
  (∀ q∈n.primeFactors, q^2 ∣ n) → (∃ q : ℕ, q.Prime ∧ q^3 ∣ n) →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu → ∀ x ∈ factorizations n,
  (¬∃ q ∈ n.primeFactors, ∃ w s, x = w ::ₘ s ∧ q∣w ∧ ∀ a∈s, ¬q∣a) →
  (∃ a∈x, ∃ b∈x, a≠b) → n^(d+1)<x.card.factorial →
  (∃ p k : ℕ, p.Prime ∧ 0<k ∧ (p^k)^d < x.count (p^k)) → (mu x).natAbs ≤ n^d

/-- Individual values when a repeated factor itself has at least two prime divisors. -/
def H2 : Prop := ∃ d : ℕ, 0<d ∧ ∀ n : ℕ, 1<n → 1<n.primeFactors.card →
  (∀ q∈n.primeFactors, q^2 ∣ n) → (∃ q : ℕ, q.Prime ∧ q^3 ∣ n) →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu → ∀ x ∈ factorizations n,
  (¬∃ q ∈ n.primeFactors, ∃ w s, x = w ::ₘ s ∧ q∣w ∧ ∀ a∈s, ¬q∣a) →
  (∃ a∈x, ∃ b∈x, a≠b) → n^(d+1)<x.card.factorial →
  (∃ z : ℕ, 1<z.primeFactors.card ∧ z^d < x.count z) → (mu x).natAbs ≤ n^d

theorem main : H1 → H2 → OMA.R_oeis_a369713_R1.H2 := by
  rintro ⟨a,ha,first⟩ ⟨b,hb,second⟩
  let d := max a b
  let E := 2*(d+1)
  have da : a≤d := le_max_left ..
  have db : b≤d := le_max_right ..
  have dE : d≤E := by dsimp [E]; omega
  refine ⟨2+E,?_⟩
  intro n hn mixed mu hm
  have hn0 : 0<n := by omega
  let s := (factorizations n).filter (fun y =>
    ¬∃ q ∈ n.primeFactors, ∃ w t, y = w ::ₘ t ∧ q ∣ w ∧ ∀ z ∈ t, ¬q∣z)
  change (∑ x ∈ s, (mu x).natAbs) ≤ _
  by_cases free : ∀ q : ℕ, q.Prime → ¬q^3 ∣ n
  · have total := cubefree_square hn hm free
    exact (Finset.sum_le_sum_of_subset (show s ⊆ factorizations n from Finset.filter_subset ..)).trans
      (total.trans (Nat.pow_le_pow_right hn0 (by omega)))
  push Not at free
  have point (x : Multiset ℕ) (hx : x∈s) : (mu x).natAbs ≤ n^E := by
    obtain ⟨valid,shared⟩ := Finset.mem_filter.mp hx
    have powerful := square_of_shared hn0 valid shared
    have easy : (mu x).natAbs ≤ x.card.factorial^2 :=
      (single_le_mass mu valid).trans (interval_le_factorial_sq hn hm valid)
    by_cases small : x.card.factorial≤n^(d+1)
    · have e := easy.trans (Nat.pow_le_pow_left small 2)
      simpa only [E,←pow_mul,Nat.mul_comm (d+1) 2] using e
    have hard : ∃ z : ℕ, z^d < x.count z := by
      by_contra! h
      obtain ⟨prod,pos⟩ := (A369713RecurrenceExists.mem_factorizations_iff hn0).mp valid
      have result := factorial_of_power_counts d x (fun z hz => lt_trans Nat.zero_lt_one (pos z hz)) h
      exact small (prod ▸ result)
    obtain ⟨z,hz⟩ := hard
    have mem : z∈x := Multiset.count_pos.mp (Nat.zero_lt_of_lt hz)
    have large := A369713RecurrenceExists.factor_gt_one valid mem
    have zd : z≤z^d := by
      simpa using Nat.pow_le_pow_right (show 0<z by omega) (show 1≤d by omega)
    by_cases nonuniform : ∃ u∈x, ∃ v∈x, u≠v
    · by_cases pp : z.primeFactors.card≤1
      · obtain ⟨p,k,hp,eq⟩ := as_prime_power large pp
        have kp : 0<k := by
          by_contra! h
          have hk : k=0 := by omega
          simp [hk] at eq
          omega
        have heavy : z^a<x.count z := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) da) hz
        have result := first n hn mixed powerful free mu hm x valid shared nonuniform
          (lt_of_le_of_lt (Nat.pow_le_pow_right hn0 (show a+1≤d+1 by omega)) (lt_of_not_ge small))
          ⟨p,k,hp,kp,eq ▸ heavy⟩
        exact result.trans (Nat.pow_le_pow_right hn0 (da.trans dE))
      · have heavy : z^b<x.count z := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) db) hz
        have result := second n hn mixed powerful free mu hm x valid shared nonuniform
          (lt_of_le_of_lt (Nat.pow_le_pow_right hn0 (show b+1≤d+1 by omega)) (lt_of_not_ge small))
          ⟨z,by omega,heavy⟩
        exact result.trans (Nat.pow_le_pow_right hn0 (db.trans dE))
    · have all (u) (hu : u∈x) : u=z := by by_contra h; exact nonuniform ⟨u,hu,z,mem,h⟩
      have size := Multiset.count_le_card z x
      simp [uniform_zero hn hm valid mem (by omega) all]
  have sc : s.card ≤ n^2 := (Finset.card_filter_le ..).trans (factorizations_card_le_sq hn0)
  calc
    _ ≤ s.card * n^E := s.sum_le_card_nsmul _ _ point
    _ ≤ n^2 * n^E := Nat.mul_le_mul_right _ sc
    _ = n^(2+E) := (pow_add ..).symm

end OMA.R_oeis_a369713_R1_H2_R1
