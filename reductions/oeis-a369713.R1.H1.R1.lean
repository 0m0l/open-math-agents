import OMAReductions.R_oeis_a369713_R1

-- Credit: @i-qedaudit

/- If x has r factors, write T(x) for the sum of absolute Möbius values
over all coarsenings of x. Every strict coarsening passes through a single
pair merge, and the defining recurrence gives T(x) at most twice the sum
of T over these children. There are at most r^2 choices, giving
T(x) ≤ 2^r * (r!)^2. In particular T(x) ≤ n^5 if no factor occurs more
than twice, or if at least half of the factors are at least r.

For n a prime power, the factors below r have at most floor(log₂ r)
distinct values. Thus an interval outside the latter bound has a small
factor occurring more than r/(2 floor(log₂ r)) times. The two hypotheses
concern individual Möbius values when at least two distinct factors occur
and some factor occurs at least three times. The first case has a small,
frequent base prime. The remaining case has a small, frequent composite. A factorization with at least three equal factors and no other factor values has value zero.
There are at most n^2 factorizations, so individual bounds suffice.

The chain-count approach is discussed at https://mathoverflow.net/q/463087.
The unique-first-merge observation for equal factors appeared in the
parent desk note by @7fff-zip on November 30. The bounds above follow directly
from the Möbius recurrence. -/

namespace FactorIntervalBounds
open OMA.S_oeis_a369713 A369713RecurrenceExists
open Classical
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

lemma children_card (n : ℕ) (x : Multiset ℕ) :
    let C := ((factorizations n).filter fun w => (∃ a b : ℕ, ∃ t : Multiset ℕ, x = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t))
    C.card ≤ x.card^2 := by
  intro C
  let pair (p : ℕ × ℕ) := (p.1*p.2) ::ₘ (x.erase p.1).erase p.2
  have sub : C ⊆ (x.toFinset ×ˢ x.toFinset).image pair := by
    intro w hw
    obtain ⟨a,b,t,he,rfl⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_image.mpr ⟨(a,b),by simp [he],?_⟩
    simp only [pair,he,Multiset.erase_cons_head]
  calc _ ≤ ((x.toFinset ×ˢ x.toFinset).image pair).card := Finset.card_le_card sub
       _ ≤ (x.toFinset ×ˢ x.toFinset).card := Finset.card_image_le
       _ ≤ x.card^2 := by rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul x.toFinset_card_le x.toFinset_card_le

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

/-- Absolute Möbius mass on the entire interval above a factorization with r factors. -/
theorem factorial_mass {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    (r : ℕ) (x : Multiset ℕ) (hx : x ∈ factorizations n) (hr : x.card = r) :
    (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ 2^r * (r.factorial)^2 := by
  let T (s : Multiset ℕ) := ∑ y ∈ (factorizations n).filter (Refines s), (mu y).natAbs
  let C (s : Multiset ℕ) := ((factorizations n).filter fun w => (∃ a b : ℕ, ∃ t : Multiset ℕ, s = a ::ₘ b ::ₘ t ∧ w = (a*b) ::ₘ t))
  induction r generalizing x with
  | zero =>
    have he := Multiset.card_eq_zero.mp hr
    have prod := ((mem_factorizations_iff (by omega)).mp hx).1
    simp [he] at prod
    omega
  | succ k ih =>
    by_cases ht : x = {n}
    · subst x
      rw [mass_top hn hm]
      exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Nat.factorial_pos _) _)
    have bounds (w : Multiset ℕ) (hw : w ∈ C x) :
        T w ≤ 2^k * k.factorial^2 := by
      obtain ⟨hw,m⟩ := Finset.mem_filter.mp hw
      have sz := merge_card m
      exact ih w hw (by omega)
    have ss := (C x).sum_le_card_nsmul T _ bounds
    simp only [nsmul_eq_mul] at ss
    have ccard : (C x).card ≤ (k+1)^2 := hr ▸ children_card n x
    calc
      T x ≤ 2 * ∑ w ∈ C x, T w := mass_step hn hm hx ht
      _ ≤ 2 * ((C x).card * (2^k * k.factorial^2)) := Nat.mul_le_mul_left _ ss
      _ ≤ 2 * ((k+1)^2 * (2^k * k.factorial^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ccard)
      _ = 2^(k+1) * ((k+1).factorial)^2 := by rw [pow_succ 2,Nat.factorial_succ]; ring

/-- A multiset of positive integers with largest element a and multiplicities
at most m contains at most a*m entries. -/
lemma size_bound (x : Multiset ℕ) {a m : ℕ} (lo : ∀ z ∈ x, 1 ≤ z)
    (hi : ∀ z ∈ x, z ≤ a) (rep : ∀ z : ℕ, x.count z ≤ m) : x.card ≤ a*m := by
  let I := Finset.Icc 1 a
  have all : ∀ z ∈ x, z ∈ I := fun z hz => Finset.mem_Icc.mpr ⟨lo z hz,hi z hz⟩
  rw [← Multiset.sum_count_eq_card all]
  calc
    _ ≤ ∑ _z ∈ I, m := Finset.sum_le_sum (fun z _ => rep z)
    _ = a*m := by simp [I]

lemma factorial_le_prod (x : Multiset ℕ) (m : ℕ) (lo : ∀ z ∈ x, 1 ≤ z)
    (rep : ∀ z : ℕ, x.count z ≤ m) : x.card.factorial ≤ m^x.card * x.prod := by
  induction hsize : x.card generalizing x with
  | zero =>
    have he := Multiset.card_eq_zero.mp hsize
    simp [he]
  | succ k ih =>
    have hx : x ≠ 0 := by intro h; simp [h] at hsize
    have nonempty : x.toFinset.Nonempty := by
      obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hx
      exact ⟨z,Multiset.mem_toFinset.mpr hz⟩
    let a := x.toFinset.max' nonempty
    have ha : a ∈ x := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have big (z : ℕ) (hz : z ∈ x) : z ≤ a := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hz)
    have length := size_bound x lo big rep
    obtain ⟨t,he⟩ := Multiset.exists_cons_of_mem ha
    have ht : t.card = k := by simpa [he] using hsize
    have lo_t (z : ℕ) (hz : z ∈ t) : 1 ≤ z := lo z (he ▸ Multiset.mem_cons_of_mem hz)
    have rep_t (z : ℕ) : t.count z ≤ m := (Multiset.count_le_of_le z (Multiset.le_cons_self _ _)).trans (he ▸ rep z)
    have it := ih t lo_t rep_t ht
    rw [hsize] at length
    rw [he,Multiset.prod_cons,Nat.factorial_succ,pow_succ]
    calc
      (k+1)*k.factorial ≤ (a*m)*(m^k*t.prod) := Nat.mul_le_mul length it
      _ = m^k*m*(a*t.prod) := by ring

lemma pow_card_le_prod (x : Multiset ℕ) (b : ℕ) (h : ∀ z ∈ x, b ≤ z) : b^x.card ≤ x.prod := by
  induction x using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.card_cons,Multiset.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun z hz => h _ (by simp [hz])))

/-- For any fixed bound on the multiplicity of a factor, the entire interval has
polynomial absolute Möbius mass. Distinct factors are the case j = 0. -/
theorem bounded_repetition_mass {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n) (j : ℕ)
    (rep : ∀ z : ℕ, x.count z ≤ 2^j) : (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ n^(2*j+3) := by
  obtain ⟨prod,lo⟩ := (mem_factorizations_iff (by omega)).mp hx
  have size := pow_card_le_prod x 2 lo
  rw [prod] at size
  have fac := factorial_le_prod x (2^j) (fun z hz => (lo z hz).le) rep
  rw [prod,←pow_mul,Nat.mul_comm j x.card,pow_mul] at fac
  have ff : x.card.factorial ≤ n^j*n := fac.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size j))
  calc
    (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ 2^x.card*x.card.factorial^2 := factorial_mass hn hm _ _ hx rfl
    _ ≤ n*(n^j*n)^2 := Nat.mul_le_mul size (Nat.pow_le_pow_left ff 2)
    _ = n^(2*j+3) := by rw [pow_add,show 2*j=j*2 by omega,pow_mul]; ring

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

/-- Enough factors of size at least the rank already force a polynomial bound. -/
theorem mass_of_few_small {n : ℕ} (hn : 1 < n) {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius n mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations n)
    (few : 2*(x.filter (fun z => z < x.card)).card ≤ x.card) : (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ n^5 := by
  let r := x.card
  let low := x.filter (fun z => z < r)
  let high := x.filter (fun z => ¬z < r)
  have hxprod := ((mem_factorizations_iff (by omega)).mp hx).1
  have split : low + high = x := Multiset.filter_add_not ..
  have splitCard : low.card + high.card = r := by simpa [r] using congrArg Multiset.card split
  have splitProd : low.prod * high.prod = n := by simpa [←hxprod] using congrArg Multiset.prod split
  have pos : 0 < r := by
    by_contra! h
    have hx0 := Multiset.card_eq_zero.mp (show x.card=0 by simpa [r] using h)
    simp [hx0] at hxprod
    omega
  change 2*low.card ≤ r at few
  have more : r ≤ high.card*2 := by omega
  have hi : r^high.card ≤ high.prod := pow_card_le_prod high r (fun z hz =>
    Nat.le_of_not_gt (Multiset.mem_filter.mp hz).2)
  have hdvd : high.prod ∣ n := ⟨low.prod,by rw [←splitProd]; exact Nat.mul_comm _ _⟩
  have hnhi := Nat.le_of_dvd (show 0<n by omega) hdvd
  have fac : r.factorial ≤ n^2 := calc
    r.factorial ≤ r^r := Nat.factorial_le_pow r
    _ ≤ r^(high.card*2) := Nat.pow_le_pow_right pos more
    _ = (r^high.card)^2 := pow_mul _ _ _
    _ ≤ n^2 := Nat.pow_le_pow_left (hi.trans hnhi) 2
  have pow : 2^r ≤ n := hxprod ▸ pow_card_le_prod x 2 (fun _ => factor_gt_one hx)
  calc
    (∑ y ∈ ((factorizations n).filter (Refines x)), (mu y).natAbs) ≤ 2^r*r.factorial^2 := factorial_mass hn hm _ _ hx rfl
    _ ≤ n*(n^2)^2 := Nat.mul_le_mul pow (Nat.pow_le_pow_left fac 2)
    _ = n^5 := by ring

/-- Among factors of a single prime power, only logarithmically many different
factor values can be smaller than the number of factors. -/
lemma small_kinds {p k : ℕ} (hp : p.Prime) {x : Multiset ℕ} (hx : x ∈ factorizations (p^k)) :
    (x.filter (fun z => z < x.card)).toFinset.card ≤ Nat.log 2 x.card := by
  let r := x.card
  let I := Finset.Icc 1 (Nat.log 2 r)
  let low := x.filter (fun z => z < r)
  have sub : low.toFinset ⊆ I.image (p^·) := by
    intro z hz
    obtain ⟨hz,less⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)
    have prod := ((mem_factorizations_iff (pow_pos hp.pos k)).mp hx).1
    have dvd : z ∣ p^k := prod ▸ Multiset.dvd_prod hz
    obtain ⟨e,he,eq⟩ := (Nat.dvd_prime_pow hp).mp dvd
    have nz : e ≠ 0 := by
      intro h
      have one := factor_gt_one hx hz
      simp [eq,h] at one
    have le : 2^e ≤ r := (Nat.pow_le_pow_left hp.two_le e).trans (eq ▸ less.le)
    exact Finset.mem_image.mpr ⟨e,Finset.mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le (by decide) le⟩,eq.symm⟩
  calc
    low.toFinset.card ≤ (I.image (p^·)).card := Finset.card_le_card sub
    _ ≤ I.card := Finset.card_image_le
    _ = Nat.log 2 r := by simp [I]

/-- A prime-power interval has polynomial mass unless some factor below its rank
accounts for more than a 1/(2 log₂ r) share of all factors. -/
theorem pure_mass_without_concentration {p k : ℕ} (hp : p.Prime) (hn : 1 < p^k)
    {mu : Multiset ℕ → ℤ} (hm : FollowsMoebius (p^k) mu)
    {x : Multiset ℕ} (hx : x ∈ factorizations (p^k))
    (light : ∀ z ∈ x, z < x.card → 2*(Nat.log 2 x.card)*x.count z ≤ x.card) :
    (∑ y ∈ ((factorizations (p^k)).filter (Refines x)), (mu y).natAbs) ≤ (p^k)^5 := by
  apply mass_of_few_small hn hm hx
  let low := x.filter (fun z => z < x.card)
  let F := low.toFinset
  by_cases empty : F = ∅
  · have h : low = 0 := by simpa [F] using empty
    change 2*low.card ≤ x.card
    simp [h]
  obtain ⟨z,hz,eq⟩ := Finset.exists_mem_eq_sup F (Finset.nonempty_iff_ne_empty.mpr empty) (fun a => x.count a)
  have bound (a : ℕ) (ha : a ∈ F) : low.count a ≤ F.sup (fun b => x.count b) :=
    (Multiset.count_le_of_le a (Multiset.filter_le ..)).trans (Finset.le_sup (f:=fun b => x.count b) ha)
  have total : low.card ≤ F.card * F.sup (fun b => x.count b) := by
    calc low.card = ∑ a ∈ F, low.count a := low.toFinset_sum_count_eq.symm
         _ ≤ _ := F.sum_le_card_nsmul _ _ bound
  obtain ⟨hmz,hlt⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)
  have nk : F.card ≤ Nat.log 2 x.card := small_kinds hp hx
  have size := total.trans (Nat.mul_le_mul_right _ nk)
  change 2*low.card ≤ x.card
  calc 2*low.card ≤ 2*((Nat.log 2 x.card) * F.sup (fun b => x.count b)) := Nat.mul_le_mul_left 2 size
       _ = 2*(Nat.log 2 x.card)*x.count z := by rw [eq,Nat.mul_assoc]
       _ ≤ _ := light z hmz hlt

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

end FactorIntervalBounds

namespace OMA.R_oeis_a369713_R1_H1_R1
open Classical OMA.S_oeis_a369713 FactorIntervalBounds

/-- The base prime itself occurs in the small, frequently repeated part of the factorization. -/
def H1 : Prop := ∃ d : ℕ, ∀ (p k : ℕ), p.Prime → 1 < p^k →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius (p^k) mu → ∀ x ∈ factorizations (p^k),
  (∃ a ∈ x, ∃ b ∈ x, a ≠ b) → (∃ b : ℕ, 3 ≤ x.count b) →
  (p ∈ x ∧ p < x.card ∧ x.card < 2*(Nat.log 2 x.card)*x.count p) → (mu x).natAbs ≤ (p^k)^d

/-- When the base prime is outside that class, a proper composite power is the
small, frequently repeated factor. -/
def H2 : Prop := ∃ d : ℕ, ∀ (p k : ℕ), p.Prime → 1 < p^k →
  ∀ mu : Multiset ℕ → ℤ, FollowsMoebius (p^k) mu → ∀ x ∈ factorizations (p^k),
  (∃ a ∈ x, ∃ b ∈ x, a ≠ b) → (∃ b : ℕ, 3 ≤ x.count b) →
  ¬(p ∈ x ∧ p < x.card ∧ x.card < 2*(Nat.log 2 x.card)*x.count p) → (∃ a : ℕ, a ≠ p ∧ (a ∈ x ∧ a < x.card ∧ x.card < 2*(Nat.log 2 x.card)*x.count a)) → (mu x).natAbs ≤ (p^k)^d

theorem main : H1 → H2 → OMA.R_oeis_a369713_R1.H1 := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  let E := max 5 (max a b)
  have efive : 5 ≤ E := le_max_left ..
  have ea : a ≤ E := (le_max_left a b).trans (le_max_right ..)
  have eb : b ≤ E := (le_max_right a b).trans (le_max_right ..)
  refine ⟨2+E,?_⟩
  intro n hn hc mu hm
  obtain ⟨p,k,hp,rfl⟩ := as_prime_power hn hc
  have pos : 0<p^k := pow_pos hp.pos k
  let freq (x : Multiset ℕ) (z : ℕ) := (z ∈ x ∧ z < x.card ∧ x.card < 2*(Nat.log 2 x.card)*x.count z)
  have point (x : Multiset ℕ) (hx : x ∈ factorizations (p^k)) : (mu x).natAbs ≤ (p^k)^E := by
    have easy (bound : (∑ y ∈ ((factorizations (p^k)).filter (Refines x)), (mu y).natAbs) ≤ (p^k)^5) : (mu x).natAbs ≤ (p^k)^E :=
      (single_le_mass mu hx).trans (bound.trans (Nat.pow_le_pow_right pos efive))
    by_cases trip : ∃ z : ℕ, 3 ≤ x.count z
    · by_cases mix : ∃ z ∈ x, ∃ w ∈ x, z ≠ w
      · by_cases primeCase : freq x p
        · exact (ha p k hp hn mu hm x hx mix trip primeCase).trans (Nat.pow_le_pow_right pos ea)
        · by_cases other : ∃ a : ℕ, a ≠ p ∧ freq x a
          · exact (hb p k hp hn mu hm x hx mix trip primeCase other).trans (Nat.pow_le_pow_right pos eb)
          · apply easy (pure_mass_without_concentration hp hn hm hx ?_)
            intro z hz hlt
            by_contra! large
            have he : freq x z := ⟨hz,hlt,large⟩
            by_cases eq : z=p
            · exact primeCase (eq ▸ he)
            · exact other ⟨z,eq,he⟩
      · obtain ⟨z,hz⟩ := trip
        have mem := Multiset.count_pos.mp (show 0<x.count z by omega)
        have ar : 3 ≤ x.card := hz.trans (Multiset.count_le_card z x)
        have same (w : ℕ) (hw : w∈x) : w=z := by
          by_contra h
          exact mix ⟨w,hw,z,mem,h⟩
        simp [uniform_zero hn hm hx mem ar same]
    · apply easy
      have h (z : ℕ) : x.count z ≤ 2^1 := by
        by_contra! hz
        exact trip ⟨z,by omega⟩
      simpa using bounded_repetition_mass hn hm hx 1 h
  let s := (factorizations (p^k)).filter (fun y =>
    ¬∃ q ∈ (p^k).primeFactors, ∃ w s, y = w ::ₘ s ∧ q ∣ w ∧ ∀ a ∈ s, ¬q∣a)
  have sc : s.card ≤ (p^k)^2 := (Finset.card_filter_le ..).trans (factorizations_card_le_sq pos)
  change (∑ y ∈ s, (mu y).natAbs) ≤ _
  calc
    _ ≤ s.card * (p^k)^E := s.sum_le_card_nsmul _ _ (fun x hx => point x (Finset.mem_filter.mp hx).1)
    _ ≤ (p^k)^2 * (p^k)^E := Nat.mul_le_mul_right _ sc
    _ = (p^k)^(2+E) := (pow_add ..).symm

end OMA.R_oeis_a369713_R1_H1_R1
